import Layered.Session.InstallFrames
import Layered.Check.EnvInsert
import Layered.Check.InputShape

/-!
# The physical core across declaring a row

Inserting a declaration writes its row into the environment's declaration map, keeps the name tables, and clears the checking cache; the input's core holds with the row function updated at the new name.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Check

namespace Layered.Session

/-! ### Name tables -/

theorem nameGet_congr {ev ev' : env.Environment} (h : ev'.name_map = ev.name_map) (q : Str) :
    nameGet ev' q = nameGet ev q := by
  unfold nameGet; rw [h]

theorem internGet_congr {ev ev' : env.Environment} (h : ev'.name_intern = ev.name_intern) (k : env.NameKey) :
    internGet ev' k = internGet ev k := by
  unfold internGet; rw [h]

/-- The name keys and their tables read only the name fields of the environment. -/
theorem NameKeysOK.congr_names {ev ev' : env.Environment} (h : NameKeysOK ev) (hn : ev'.names = ev.names)
    (hm : ev'.name_map = ev.name_map) (hk : ev'.name_keys = ev.name_keys) (hi : ev'.name_intern = ev.name_intern) :
    NameKeysOK ev' := by
  obtain ⟨⟨hwN, hwK, hlen, hk0, hn0, hname, hintern, hkeys, hdisp⟩, hstr, hnum, hutf, hspell⟩ := h
  have hwN' : ArenaWF ev'.names := by rw [hn]; exact hwN
  have hdispEq : ∀ k, keyDisplay ev' k = keyDisplay ev k :=
    fun k => keyDisplay_agree hwN hwN' (by rw [hn]) k
  refine ⟨⟨hwN', by rw [hk]; exact hwK, by rw [hn, hk]; exact hlen, by rw [hk]; exact hk0, by rw [hn]; exact hn0,
    fun q n hq => ?_, fun k n hkk => ?_, fun i k hkk => ?_, fun i k hi0 hkk => ?_⟩,
    fun i p s hs => hstr i p s (by rw [← hk]; exact hs), fun i p s hs => hnum i p s (by rw [← hk]; exact hs),
    fun i p s hs => hutf i p s (by rw [← hk]; exact hs), fun sp hsp n q hd hq => ?_⟩
  · rw [nameGet_congr hm] at hq; rw [hn]; exact hname q n hq
  · rw [internGet_congr hi] at hkk; rw [hk]; exact hintern k n hkk
  · rw [hk] at hkk
    obtain ⟨n, hnv, hg⟩ := hkeys i k hkk
    exact ⟨n, hnv, by rw [internGet_congr hi]; exact hg⟩
  · rw [hk] at hkk
    obtain ⟨d, hd, hc⟩ := hdisp i k hi0 hkk
    exact ⟨d, by rw [hdispEq]; exact hd, by rw [hn]; exact hc⟩
  · rw [nameGet_congr hm]
    rw [hk] at hd
    rw [hn] at hq
    exact hspell sp hsp n q hd hq

/-! ### Writing a row -/

theorem env_put_decls_flat {ev0 ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev0 d = Result.ok ev') : ev'.decls.flat = ev0.decls.flat := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hm1, hdecls, -⟩ := decls_mut_back hdm m2
    rw [hdecls, map_insert_flat hins, hm1]
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, hins, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨hm1, hdecls, -⟩ := decls_mut_back hdm m2
    rw [hdecls, map_insert_flat hins, hm1]

private theorem env_put_compact {ev0 ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev0 d = Result.ok ev') :
    ev'.compact_name_intern = ev0.compact_name_intern := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back_fields hdm m2).2.2.2.1
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨m1, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨m2, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    exact (decls_mut_back_fields hdm m2).2.2.2.1

private theorem env_insert_flat_compact {ev ev' : env.Environment} {d : env.Decl}
    (h : env.Environment.insert ev d = Result.ok (.Ok (), ev')) :
    ev'.decls.flat = ev.decls.flat ∧ ev'.compact_name_intern = ev.compact_name_intern := by
  unfold env.Environment.insert env.Environment.insert_arc at h
  simp only [lift, alloc.sync.Arc.new, alloc.sync.Arc.deref, bind_ok] at h
  by_cases anon : d.name = 0#u32
  · simp only [anon, ↓reduceIte] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases (Prod.mk.inj (Result.ok_injective h)).1
  simp only [anon, ↓reduceIte] at h
  obtain ⟨held, _, h⟩ := bind_eq_ok h
  obtain ⟨step, choose, h⟩ := bind_eq_ok h
  have keep : match step with
      | .inl out => out = ev
      | .inr out => out.1 = .Ok () →
          out.2.decls.flat = ev.decls.flat ∧
          out.2.compact_name_intern = ev.compact_name_intern := by
    cases held with
    | true =>
      simp only [↓reduceIte] at choose
      cases Result.ok_injective choose
      rfl
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at choose
      obtain ⟨path, select, choose⟩ := bind_eq_ok choose
      have keepPath : match path with
          | .inl m => m = ev.decls
          | .inr out => out.1 = .Ok () →
              out.2.decls.flat = ev.decls.flat ∧
              out.2.compact_name_intern = ev.compact_name_intern := by
        by_cases noWrites : core.option.Option.is_none ev.written = true
        · rw [ite_eq_left noWrites] at select
          obtain ⟨⟨opened, back⟩, borrow, select⟩ := bind_eq_ok select
          rcases arcGetMutLaw ev.decls opened back borrow with ⟨rfl, restore⟩ | ⟨rfl, restore⟩
          · cases Result.ok_injective select
            exact restore
          · obtain ⟨⟨added, m⟩, insert, select⟩ := bind_eq_ok select
            cases added with
            | true =>
              obtain ⟨⟨_, _⟩, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro _
              refine ⟨?_, rfl⟩
              show (back (some m)).flat = ev.decls.flat
              rw [restore]
              exact map_insert_if_absent_flat insert
            | false =>
              iterate 6 obtain ⟨_, _, select⟩ := bind_eq_ok select
              have eq := Result.ok_injective select
              subst path
              intro impossible
              change core.result.Result.Err _ = core.result.Result.Ok () at impossible
              cases impossible
        · rw [ite_eq_right noWrites] at select
          cases Result.ok_injective select
          rfl
      cases path with
      | inl m => cases Result.ok_injective choose; cases keepPath; rfl
      | inr out => cases Result.ok_injective choose; exact keepPath
  cases step with
  | inl out =>
    rw [show out = ev from keep] at h
    peel h as ⟨present, hpres⟩
    cases present with
    | true =>
      simp only [↓reduceIte] at h
      unwind h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      peel h as ⟨out, put⟩
      cases Result.ok_injective h
      exact ⟨env_put_decls_flat put, env_put_compact put⟩
  | inr out =>
    cases Result.ok_injective h
    exact keep rfl

/-- A successful insertion keeps the declaration map's base. -/
theorem env_insert_decls_flat {ev ev' : env.Environment} {d : env.Decl}
    (h : env.Environment.insert ev d = Result.ok (.Ok (), ev')) : ev'.decls.flat = ev.decls.flat :=
  (env_insert_flat_compact h).1

/-- Inserting a row keeps the core with the row function updated at its name. -/
theorem InputCore.envInsert {inp : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {d : env.Decl}
    {e : env.Environment} (hc : InputCore inp rows k) (hpart : d.«partial» = true → plainKind d.kind)
    (h : env.Environment.insert inp.env d = Result.ok (.Ok (), e)) :
    InputCore { inp with env := e } (Function.update rows d.name (some d)) k := by
  obtain ⟨habs, hrows', hn, hm, hk, hi⟩ := env_insert_rows hc.rows h
  obtain ⟨hflat, hcomp⟩ := env_insert_flat_compact h
  have hps : PartialShape e := by
    intro n d' hl hp
    have hupd : Function.update rows d.name (some d) n = some d' :=
      Result.ok_injective ((hrows'.map n).symm.trans hl)
    by_cases hne : n = d.name
    · subst hne
      simp only [Function.update_self, Option.some.injEq] at hupd
      subst hupd
      exact hpart hp
    · simp only [Function.update_of_ne hne] at hupd
      exact hc.partialShape n d' ((hc.rows.map n).symm ▸ congrArg Result.ok hupd) hp
  have hkeys' : NameKeysOK e := Layered.Session.NameKeysOK.congr_names hc.keys hn hm hk hi
  have hunp : InputUnpacked { inp with env := e } := by
    obtain ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, u10, u11, u12, u13, u14⟩ := hc.unpacked
    exact ⟨u1, u2, u3, u4, u5, u6, u7, u8, u9, by rw [hn]; exact u10, by rw [hk]; exact u11,
      by rw [hm]; exact u12, by rw [hi]; exact u13, by rw [hflat]; exact u14⟩
  have hcl : InputCellsLe inp { inp with env := e } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => by rw [hk]; exact h, fun n d' hd' => by
      have hr : rows n = some d' := Result.ok_injective ((hc.rows.map n).symm.trans hd')
      have hne : n ≠ d.name := fun hEq => by rw [hEq, habs] at hr; cases hr
      exact ⟨d', by rw [hrows'.map n, Function.update_of_ne hne, hr]⟩⟩
  exact ⟨hrows', hps, hkeys', hcomp.trans hc.compactNone, hc.store, hc.levels, hc.inst, hunp,
    hc.views.congr rfl rfl, hc.fingerprintsTo hcl rfl (hc.views.congr rfl rfl) hc.store hc.levels hkeys'.tables.2.1⟩

/-! ### Validation of a flagged row -/

/-- Validating an unsafe or partial row returns the terms unchanged: a non-reserved name is accepted as is, and a reserved shape refuses a flagged row before building anything. -/
theorem validate_flagged_terms {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hfl : d.unsafe_ = true ∨ d.«partial» = true)
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : t' = t := by
  unfold builtins.validate at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨quotient1, _, h⟩ := bind_eq_ok h
  obtain ⟨shape, _, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases (Prod.mk.inj (Result.ok_injective h)).2
    cases quotient1 with
    | true => simp only [↓reduceIte] at hs; cases Result.ok_injective hs
    | false =>
      cases shape with
      | none =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        cases Sum.inr.inj (Result.ok_injective hs); rfl
      | some sh =>
        simp only [Bool.false_eq_true, ↓reduceIte, bind_ok] at hs
        cases Result.ok_injective hs
  | inl shape1 =>
    rcases hfl with hdu | hdp
    · simp only [hdu, ↓reduceIte] at h
      iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    · cases hdu : d.unsafe_ with
      | true =>
        simp only [hdu, ↓reduceIte] at h
        iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact (Prod.mk.inj (Result.ok_injective h)).2.symm
      | false =>
        simp only [hdu, Bool.false_eq_true, ↓reduceIte, hdp] at h
        iterate 5 obtain ⟨_, _, h⟩ := bind_eq_ok h
        exact (Prod.mk.inj (Result.ok_injective h)).2.symm

/-! ### Facts recorded at each step of `install` -/

/-- The terms a validation returns, for a flagged row. -/
structure FlaggedTerms (d : env.Decl) (t' t : term.Terms) : Prop where
  eq : (d.unsafe_ = true ∨ d.«partial» = true) → t' = t

theorem validate_flaggedTerms {t t' : term.Terms} {ev : env.Environment} {ctx : synthetic.Context} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : builtins.validate t ev ctx d = Result.ok (r, t')) : FlaggedTerms d t' t :=
  ⟨fun hfl => validate_flagged_terms hfl h⟩

/-- What an insertion does to the core, on either verdict. -/
structure CoreInsertFact (r : core.result.Result Unit (error_ast.Error error.Diagnostic)) (e a : env.Environment)
    (d : env.Decl) : Prop where
  onOk : r = .Ok () → ∀ (inp : parse.Input) (rows : U32 → Option env.Decl) (k : Nat), InputCore inp rows k →
    inp.env = a → (d.«partial» = true → plainKind d.kind) →
    InputCore { inp with env := e } (Function.update rows d.name (some d)) k
  onErr : ∀ x, r = .Err x → e = a

theorem insert_coreInsertFact {a e : env.Environment} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : env.Environment.insert a d = Result.ok (r, e)) : CoreInsertFact r e a d where
  onOk hr inp rows k hc hinp hp := by
    subst hr hinp
    exact hc.envInsert hp h
  onErr x hx := by
    subst hx
    exact env_insert_err h

theorem insert_arc_coreInsertFact {a e : env.Environment} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : env.Environment.insert_arc a d = Result.ok (r, e)) : CoreInsertFact r e a d :=
  insert_coreInsertFact (by unfold env.Environment.insert; simp only [lift, alloc.sync.Arc.new, bind_ok]; exact h)

/-- A successful insertion closes the core at an output with the inserted environment. -/
theorem CoreInsertFact.close {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} {e a : env.Environment}
    {d : env.Decl} {p X : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} (F : CoreInsertFact r e a d)
    (hc : InputCore p rows k) (hr : r = .Ok ()) (hp : p.env = a) (hs : d.«partial» = true → plainKind d.kind)
    (he : X.env = e) (ht : X.t = p.t) (hv : X.views = p.views) (hro : X.root = p.root)
    (hf : X.fingerprints = p.fingerprints) : ∃ rows', InputCore X rows' k :=
  ⟨_, (F.onOk hr p rows k hc hp hs).congr he ht hv hro hf⟩

/-- A refused insertion closes the core at an output with the unchanged environment. -/
theorem CoreInsertFact.closeErr {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {e a : env.Environment} {d : env.Decl} {p X : parse.Input} {rows : U32 → Option env.Decl} {k : Nat}
    (F : CoreInsertFact r e a d) (hc : InputCore p rows k) {x : error_ast.Error error.Diagnostic} (hr : r = .Err x)
    (hp : p.env = a) (he : X.env = e) (ht : X.t = p.t) (hv : X.views = p.views) (hro : X.root = p.root)
    (hf : X.fingerprints = p.fingerprints) : ∃ rows', InputCore X rows' k :=
  ⟨_, hc.congr (he.trans ((F.onErr x hr).trans hp.symm)) ht hv hro hf⟩

/-- The partial-row side condition of an inserted row: the row is not partial, its kind is a plain literal, or it is the
source kind under the declaration's own side condition. -/
macro "kind_side" : tactic =>
  `(tactic| first
    | exact fun _ => trivial
    | assumption
    | (intro h; exact absurd h Bool.false_ne_true)
    | (intro _; apply_assumption <;> assumption))

open Lean Elab Tactic in
/-- Run a tactic, keeping its effect only when it neither fails nor logs an error. A `by` block inside an elaborated
term logs its failure instead of throwing it. -/
def tryClean (t : TacticM Unit) : TacticM Bool := do
  let s ← saveState
  let saved := (← getThe Core.State).messages
  modifyThe Core.State fun st => { st with messages := {} }
  try
    Term.withoutErrToSorry t
    let new := (← getThe Core.State).messages
    if new.hasErrors then
      s.restore
      return false
    modifyThe Core.State fun st => { st with messages := saved ++ new }
    return true
  catch _ =>
    s.restore
    return false

open Lean Elab Tactic Meta in
/-- Record the core after each successful insertion, from a core hypothesis about the inserting input. -/
elab "core_insert" : tactic => do
  for _ in [0:8] do
    let added ← withMainContext do
      let mut facts : Array LocalDecl := #[]
      let mut cores : Array LocalDecl := #[]
      for ld in (← getLCtx) do
        if ld.isImplementationDetail then continue
        let ty := (← instantiateMVars ld.type).consumeMData
        if ty.isAppOfArity ``CoreInsertFact 4 then facts := facts.push ld
        else if ty.isAppOfArity ``InputCore 3 then cores := cores.push ld
      for f in facts do
        let fty := (← instantiateMVars f.type).consumeMData
        for c in cores do
          let x := (← instantiateMVars c.type).consumeMData.getArg! 0
          unless ← sameInput (mkApp (mkConst ``parse.Input.env) x) (fty.getArg! 2) do continue
          let fs ← Term.exprToSyntax f.toExpr
          let cs ← Term.exprToSyntax c.toExpr
          let s ← saveState
          if ← tryClean (evalTactic (← `(tactic| have hcore := ($fs).onOk rfl _ _ _ $cs rfl (by kind_side)))) then
            let fresh ← withMainContext do
              let lctx ← getLCtx
              let some last := lctx.lastDecl | return false
              let lty := (← instantiateMVars last.type).consumeMData
              for c2 in cores do
                if ← withReducible (isDefEq (← instantiateMVars c2.type).consumeMData lty) then return false
              return true
            if fresh then return true
            s.restore
      return false
    unless added do return

open Lean Elab Tactic Meta in
/-- Close `∃ rows', InputCore X rows' k` from a core hypothesis, the recorded insertion facts and the flagged-row validation facts. -/
elab "core_finish" : tactic => withMainContext do
  let tgt := (← instantiateMVars (← getMainTarget)).consumeMData
  let X ← match tgt.getAppArgs.back? with
    | some (.lam _ _ body _) => pure (body.consumeMData.getArg! 0)
    | _ => throwError "core_finish: the goal is not `∃ rows', InputCore X rows' k`"
  let b ← inputBase X
  for ld in (← getLCtx) do
    if ld.isImplementationDetail then continue
    let ty := (← instantiateMVars ld.type).consumeMData
    if ty.isAppOfArity ``InputCore 3 then
      let x := ty.getArg! 0
      unless (← sameInput x X) || (← sameInput x b) || (← sameInput (← inputBase x) b) do continue
      let hs ← Term.exprToSyntax ld.toExpr
      let attempts : List (TSyntax `tactic) := [
        ← `(tactic| exact ⟨_, InputCore.congr $hs rfl rfl rfl rfl rfl⟩),
        ← `(tactic| exact ⟨_, InputCore.congr $hs rfl
          ((‹FlaggedTerms _ _ _›).eq (by first | exact .inl rfl | exact .inr rfl | assumption)) rfl rfl rfl⟩),
        ← `(tactic| exact (‹CoreInsertFact _ _ _ _›).close $hs rfl rfl
          (by kind_side) rfl
          ((‹FlaggedTerms _ _ _›).eq (by first | exact .inl rfl | exact .inr rfl | assumption)) rfl rfl rfl),
        ← `(tactic| exact (‹CoreInsertFact _ _ _ _›).close $hs rfl rfl
          (by kind_side) rfl rfl rfl rfl rfl),
        ← `(tactic| exact (‹CoreInsertFact _ _ _ _›).closeErr $hs rfl rfl rfl
          ((‹FlaggedTerms _ _ _›).eq (by first | exact .inl rfl | exact .inr rfl | assumption)) rfl rfl rfl),
        ← `(tactic| exact (‹CoreInsertFact _ _ _ _›).closeErr $hs rfl rfl rfl rfl rfl rfl rfl)]
      for a in attempts do
        if ← tryClean (evalTactic a) then return
  throwError "core_finish: no core hypothesis closes the goal"

end Layered.Session
