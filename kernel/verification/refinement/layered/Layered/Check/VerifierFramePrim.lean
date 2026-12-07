import Layered.Check.VerifierFrameCore

/-!
# Frames of the verifier's primitive builders, and the tactic that composes them

`VF.f` is the frame of `native.Verifier.f`: from the verifier state of its input and live handle
arguments, a returning call is a `Step` to its output. A builder keeps the state and returns a live
handle; a schema check keeps the state when it succeeds.

`vrun` proves the frame of a method body bind by bind: it applies the `VF` lemma of each verifier
method called, lifts the live handles along the step, and splits on the matches in between. In a
loop body proved by `partial_induct`, a call of the recursion `rec` takes its frame from `ih`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-- Every handle of an array is live. -/
def LiveArr {n : Usize} (v : native.Verifier) (a : Array U32 n) : Prop := ∀ x ∈ a.val, Live v x

/-- The domain handle of every binder of a context array is live. -/
def LiveCtx {n : Usize} (v : native.Verifier) (a : Array (U32 × U32) n) : Prop :=
  ∀ p ∈ a.val, Live v p.2

theorem LiveArr.lift {n : Usize} {v w : native.Verifier} {a : Array U32 n} (h : LiveArr v a)
    (g : Step v w) : LiveArr w a := fun x hx => (h x hx).lift g

theorem LiveCtx.lift {n : Usize} {v w : native.Verifier} {a : Array (U32 × U32) n} (h : LiveCtx v a)
    (g : Step v w) : LiveCtx w a := fun p hp => (h p hp).lift g

theorem array_index_mem {α : Type} {n : Usize} {a : Array α n} {i : Usize} {x : α}
    (h : Array.index_usize a i = ok x) : x ∈ a.val := by
  unfold Array.index_usize at h
  split at h
  · simp at h
  · rename_i y hy
    cases Result.ok_injective h
    rw [Array.getElem?_Usize_eq] at hy
    exact List.mem_of_getElem? hy

theorem LiveArr.index {n : Usize} {v : native.Verifier} {a : Array U32 n} {i : Usize} {x : U32}
    (h : LiveArr v a) (call : Array.index_usize a i = ok x) : Live v x := h x (array_index_mem call)

theorem LiveCtx.index {n : Usize} {v : native.Verifier} {a : Array (U32 × U32) n} {i : Usize}
    {x : U32 × U32} (h : LiveCtx v a) (call : Array.index_usize a i = ok x) : Live v x.2 :=
  h x (array_index_mem call)

/-! ### Tactics for live handles

The tactics name the hypotheses they work with (`h`, `call`, `hv`, `g0`, `P`), so their quotations
are unhygienic. -/

set_option hygiene false

/-- A live handle argument. -/
macro "vlive" : tactic => `(tactic| first | assumption | (dsimp only; assumption))

/-- Every handle of a literal slice or of a live array is live. -/
macro "vlive_slice" : tactic => `(tactic| first
  | assumption
  | (intro a ha
     simp only [Array.to_slice, Slice.from_val, Array.make_val, Std.Array.empty, List.mem_cons,
       List.not_mem_nil, or_false] at ha
     repeat' (rcases ha with rfl | ha)
     all_goals first | assumption | (dsimp only; assumption))
  | (intro a ha
     simp only [Array.to_slice, Slice.from_val] at ha
     first
       | exact (by assumption : LiveArr _ _) a ha
       | exact (by assumption : LiveCtx _ _) a ha))

/-- Every handle of a literal array, or a live array. -/
macro "vlive_arr" : tactic => `(tactic| first
  | assumption
  | (first | unfold LiveArr | unfold LiveCtx
     intro a ha
     simp only [Array.make_val, List.mem_cons, List.not_mem_nil, or_false] at ha
     repeat' (rcases ha with rfl | ha)
     all_goals first | assumption | (dsimp only; assumption)))

section
open Lean Meta Elab Tactic

/-- Lift every live handle of the step's source to its target. -/
elab "vlift " g:ident : tactic => withMainContext do
  let some gd := (← getLCtx).findFromUserName? g.getId | throwError "vlift: no step {g}"
  let gty ← instantiateMVars gd.type
  let some v := gty.getAppArgs[0]? | throwError "vlift: not a step"
  let mut goal ← getMainGoal
  for d in (← getLCtx) do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    let some (lift, idx) :=
        if ty.isAppOfArity ``Layered.Check.Live 2 then some (``Layered.Check.Live.lift, 0)
        else if ty.isAppOfArity ``Layered.Check.LiveArr 3 then some (``Layered.Check.LiveArr.lift, 1)
        else if ty.isAppOfArity ``Layered.Check.LiveCtx 3 then some (``Layered.Check.LiveCtx.lift, 1)
        else if ty.isAppOfArity ``Layered.Check.EnvAt 3 then some (``Layered.Check.EnvAt.lift, 2)
        else none | continue
    do
      if ← isDefEq ty.getAppArgs[idx]! v then
        let pf ← mkAppM lift #[d.toExpr, gd.toExpr]
        let pty ← inferType pf
        let g2 ← goal.assert (← mkFreshUserName `live) pty pf
        let (_, g3) ← g2.intro1P
        goal ← g3.tryClear d.fvarId
  replaceMainGoal [goal]

/-- Split every conjunction among the hypotheses. -/
elab "vsplitAnds" : tactic => do
  replaceMainGoal [← (← getMainGoal).casesAnd]

/-- Split a conjunction `P`, keeping the name `P` for its last part. -/
partial def vsplitP : TacticM Unit := withMainContext do
  let some pd := (← getLCtx).findFromUserName? `P | return
  unless (← instantiateMVars pd.type).isAppOfArity ``And 2 do return
  let l := mkIdent (← mkFreshUserName `live)
  evalTactic (← `(tactic| obtain ⟨$l, P⟩ := P))
  vsplitP

/-- Take apart the product-typed variables a match or a pattern `let` (`uncurry`) of `h` scrutinises. -/
def vcasesDiscrs : TacticM Bool := withMainContext do
  let some hd := (← getLCtx).findFromUserName? `h | return false
  let ty ← instantiateMVars hd.type
  let some (_, lhs, _) := ty.eq? | return false
  let some fn := lhs.getAppFn.constName? | return false
  let args := lhs.getAppArgs
  let discrs ← match ← getMatcherInfo? fn with
    | some info => pure (args.extract info.getFirstDiscrPos (info.getFirstDiscrPos + info.numDiscrs))
    | none =>
      if fn.getString! == "uncurry" then
        try
          evalTactic (← `(tactic| simp only [uncurry_apply_pair] at h))
          return true
        catch _ => pure args
      else return false
  let mut fvs : Array FVarId := #[]
  for d in discrs do
    for fv in (collectFVars {} (← instantiateMVars d)).fvarIds do
      if (← whnfR (← inferType (.fvar fv))).isAppOf ``Prod then fvs := fvs.push fv
  let some fv := fvs[0]? | return false
  let gs ← (← getMainGoal).cases fv
  replaceMainGoal (gs.map (·.mvarId)).toList
  evalTactic (← `(tactic| (try simp only [uncurry_apply_pair] at h); try dsimp only at h))
  return true

/-- The frame lemma of a verifier method. -/
def vframeLemma (fn : Name) : Option Name :=
  if [`native.Verifier.bool_type, `native.Verifier.fix, `native.Verifier.fuel,
      `native.Verifier.logic, `Kernel.native.Verifier.bool_type, `Kernel.native.Verifier.fix,
      `Kernel.native.Verifier.fuel, `Kernel.native.Verifier.logic].contains fn then none
  else if (`native.Verifier).isPrefixOf fn then
    some (fn.replacePrefix `native.Verifier `Layered.Check.VF)
  else if (`Kernel.native.Verifier).isPrefixOf fn then
    some (fn.replacePrefix `Kernel.native.Verifier `Layered.Check.VF)
  else none

/-- Take apart a returned tuple. -/
partial def vsplitResult : TacticM Unit := withMainContext do
  let some rd := (← getLCtx).findFromUserName? `_r | return
  let ty ← whnfR (← instantiateMVars rd.type)
  if ty.isAppOf ``Prod then
    evalTactic (← `(tactic| rcases _r with ⟨_r1, _r2⟩))

/-- Apply the frame of the verifier method `call` returned from, and carry the step. -/
def vcall : TacticM Unit := withMainContext do
  let some cd := (← getLCtx).findFromUserName? `call | throwError "vcall: no call"
  let cty ← instantiateMVars cd.type
  let some (_, lhs, _) := cty.eq? | throwError "vcall: not an equation"
  let some fn := lhs.getAppFn.constName? | return
  if let some lem := (if (← isMatcher fn) then none else vframeLemma fn) then
    unless (← getEnv).contains lem do throwError "vcall: no frame lemma {lem}"
    let lemId := mkIdent lem
    let some xd := (← getLCtx).findFromUserName? `_x | throwError "vcall: no result"
    if (← whnfR (← instantiateMVars xd.type)).isAppOf ``Sum then
      evalTactic (← `(tactic| (
        have P := $lemId hv call
        clear call
        rcases _x with ⟨_r, _w⟩ | _w <;> first
          | (obtain ⟨g, P⟩ := P.1 _ rfl
             dsimp only at g P
             vlift g
             have g0 := g0.trans g
             try dsimp only at h
             clear g)
          | (obtain ⟨g, hv⟩ := P.2 _ rfl
             vlift g
             have g0 := g0.trans g
             try dsimp only at h
             clear g P))))
      return
    evalTactic (← `(tactic| (
      rcases _x with ⟨_r, _w⟩
      obtain ⟨g, P⟩ := $lemId hv call
      try obtain ⟨hv, P⟩ := P)))
    vsplitP
    evalTactic (← `(tactic| (
      vlift g
      have g0 := g0.trans g)))
    vsplitResult
    evalTactic (← `(tactic| (
      try dsimp only at P
      try simp only [uncurry_apply_pair] at h
      try dsimp only at h
      clear call g)))
  else if fn == ``Kernel.term.Terms.node then
    evalTactic (← `(tactic| (
      rcases _x with ⟨_r, _t⟩
      obtain ⟨g, hv, P⟩ := Layered.Check.VF.lam_node hv call
      vlift g
      have g0 := g0.trans g
      try simp only [uncurry_apply_pair] at h
      try dsimp only at h
      clear call g)))
  else if fn == ``Kernel.native.fix_functional then
    evalTactic (← `(tactic| (have P := Layered.Check.VF.fix_functional_live hv (by assumption) call; clear call)))
  else if fn == ``Kernel.native.bitwise_function then
    evalTactic (← `(tactic| (have P := Layered.Check.VF.bitwise_function_live hv (by assumption) call; clear call)))
  else if fn == ``Aeneas.Std.lift then
    evalTactic (← `(tactic| (simp only [lift] at call; cases Result.ok_injective call; try dsimp only at h)))
  else
    if fn == ``Aeneas.Std.Array.index_usize then
      evalTactic (← `(tactic| first
        | have hix := LiveArr.index (by assumption) call
        | have hix := LiveCtx.index (by assumption) call
        | skip))
    withMainContext do
      let some xd := (← getLCtx).findFromUserName? `_x | return
      let ty ← whnfR (← instantiateMVars xd.type)
      if ty.isAppOf ``Prod then
        evalTactic (← `(tactic| (
          rcases _x with ⟨_a, _b⟩
          try dsimp only at hix
          try simp only [uncurry_apply_pair] at h
          try dsimp only at h)))

/-- The frame of a tail call. -/
def vtail (fn : Name) : TacticM Unit := do
  let some lem := vframeLemma fn | throwError "vrun: no frame for {fn}"
  unless (← getEnv).contains lem do throwError "vrun: no frame lemma {lem}"
  let lemId := mkIdent lem
  evalTactic (← `(tactic| (
    obtain ⟨g, P⟩ := $lemId hv h
    exact ⟨g0.trans g, P⟩)))

/-- A loop's recursive call `rec`, from the induction hypothesis `ih`. -/
def vrecTail : TacticM Unit := withMainContext do
  let some ihd := (← getLCtx).findFromUserName? `ih | throwError "vrun: no ih"
  let (n, m) ← forallTelescopeReducing (← instantiateMVars ihd.type) fun xs _ => do
    for i in [:xs.size] do
      if (← inferType xs[i]!).isEq then return (i, xs.size - i - 2)
    throwError "vrun: ih has no call"
  let holes ← (List.replicate n 0).toArray.mapM fun _ => `(_)
  let lives ← (List.replicate m 0).toArray.mapM fun _ =>
    `(by first | vlive | vlive_arr | vlive_slice)
  evalTactic (← `(tactic| exact LoopPost.pre g0 (ih $holes* h hv $lives*)))

/-- The output facts of a frame. -/
syntax "vout" : tactic
macro_rules
  | `(tactic| vout) => `(tactic| first
    | trivial
    | vlive
    | vlive_arr
    | (intro x hc; cases hc <;> (try dsimp only) <;> vout)
    | (refine ⟨?_, ?_⟩ <;> (try dsimp only) <;> vout))

/-- Close a returning `ok`. -/
macro "vfinish" : tactic => `(tactic| (
  have hres := Result.ok_injective h
  simp only [Prod.mk.injEq] at hres
  obtain ⟨rfl, rfl⟩ := hres
  refine ⟨g0, ?_⟩
  first
    | exact fun _ => hv
    | (intro hc; cases hc; done)
    | (intro x hc; cases hc <;> exact hv)
    | exact P
    | (refine ⟨hv, ?_⟩; vout)))

/-- Close a loop body's returning `ok`. -/
macro "vloopfinish" : tactic => `(tactic| (
  unfold LoopPost
  cases Result.ok_injective h
  refine ⟨?_, ?_⟩ <;> intro q hq <;> cases hq <;> (try dsimp only) <;> refine ⟨g0, ?_⟩ <;>
    first | exact hv | exact fun _ => hv | (intro hc; cases hc; done) | exact P))

/-- After a split on the result of a check or an optional builder, take what its frame gives:
specialise every fact `∀ y, a = some y → C` or `a = some () → C` whose `a` has become a `some`,
naming a verifier state `hv`. -/
elab "vsome" : tactic => withMainContext do
  let mut goal ← getMainGoal
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isForall do continue
    let found ← withNewMCtxDepth (allowLevelAssignments := true) do
      let (ms, _, body) ← forallMetaTelescope ty
      unless ms.size == 1 || ms.size == 2 do return none
      let some (_, a, b) := (← inferType ms.back!).eq? | return none
      unless b.isAppOf ``Option.some do return none
      unless ← isDefEq a b do return none
      ms.back!.mvarId!.assign (← mkEqRefl a)
      let pf ← instantiateMVars (mkAppN d.toExpr ms)
      let body ← instantiateMVars body
      if pf.hasExprMVar || body.hasExprMVar then return none
      return some (pf, body)
    let some (pf, body) := found | continue
    let isState := body.isAppOf ``Layered.Check.VS
    let fresh ← mkFreshUserName (Name.mkSimple "live")
    let g2 ← goal.assert (if isState then Name.mkSimple "hv" else fresh) body pf
    let (_, g3) ← g2.intro1P
    goal ← g3.tryClear d.fvarId
  replaceMainGoal [← goal.casesAnd]

partial def vrunCore : TacticM Unit := do
  if (← getGoals).isEmpty then return
  let done ← withMainContext do
    let some hd := (← getLCtx).findFromUserName? `h | throwError "vrun: no h"
    let ty ← instantiateMVars hd.type
    let some (_, lhs, _) := ty.eq? | throwError "vrun: h is not an equation"
    let lhs ← instantiateMVars lhs
    if lhs.isAppOf ``Aeneas.Std.Result.ok then
      evalTactic (← `(tactic| first | vloopfinish | vfinish))
      return true
    if let .fvar fv := lhs.getAppFn then
      if (← fv.getUserName) == `rec then
        vrecTail
        return true
    let x? := if lhs.isAppOfArity ``Bind.bind 6 then some lhs.getAppArgs[4]!
      else if lhs.isAppOfArity ``Aeneas.Std.bind 4 then some lhs.getAppArgs[2]! else none
    if let some x := x? then
      if x.isAppOf ``Bind.bind || x.isAppOf ``Aeneas.Std.bind then
        evalTactic (← `(tactic| first | rw [Aeneas.Std.bind_assoc] at h | rw [bind_assoc_eq] at h))
        return false
      if x.isAppOf ``Aeneas.Std.Result.ok then
        evalTactic (← `(tactic| (first | rw [Aeneas.Std.bind_ok] at h | rw [bind_tc_ok] at h); try dsimp only at h))
        return false
      let isMatch ← match x.getAppFn.constName? with
        | some n => isMatcher n
        | none => pure false
      if isMatch || x.isAppOf ``ite || x.isAppOf ``dite then
        evalTactic (← `(tactic| split at h))
        return false
    if lhs.isAppOf ``Bind.bind || lhs.isAppOf ``Aeneas.Std.bind then
      evalTactic (← `(tactic| obtain ⟨_x, call, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h))
      vcall
      return false
    if let some fn := lhs.getAppFn.constName? then
      if (vframeLemma fn).isSome && !(← isMatcher fn) then
        vtail fn
        return true
    if ← vcasesDiscrs then return false
    evalTactic (← `(tactic| split at h))
    return false
  unless done do
    let gs ← getGoals
    let mut rest := []
    for gl in gs do
      setGoals [gl]
      evalTactic (← `(tactic| vsome))
      vrunCore
      rest := rest ++ (← getGoals)
    setGoals rest

/-- Prove the frame of a method body in `h`, from the state `hv` and the step `g0` so far. -/
elab "vrun" : tactic => vrunCore

/-- Start a frame proof on the body of `f` in `call`. -/
macro "vstart " f:ident : tactic => `(tactic| (
  unfold $f:ident at call
  have g0 := Step.refl hv
  have h := call
  clear call))

end

set_option hygiene true

/-! ### Primitive builders -/

namespace VF

private theorem en_of {v w : native.Verifier} {t : term.Terms}
    (h : w = { v with en := { v.en with t := t } }) : w.en = { v.en with t := w.en.t } := by
  subst h; rfl

theorem c {rows Δ} {v w : native.Verifier} {n r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.c v n = ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨hen, b⟩ := verifier_c_term hv.base call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem lit {rows Δ} {v w : native.Verifier} {k r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.lit v k = ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨hen, b⟩ := verifier_lit_term hv.base call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem prop {rows Δ} {v w : native.Verifier} {r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.prop v = ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨hen, b⟩ := verifier_prop_term hv.base call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem c1 {rows Δ} {v w : native.Verifier} {n r : U32} {k : Usize} (hv : VS rows Δ v)
    (call : native.Verifier.c1 v n k = ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨hen, b⟩ := verifier_c1_term hv.base call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem hole {rows Δ} {v w : native.Verifier} {r : U32 × U32} (hv : VS rows Δ v)
    (call : native.Verifier.hole v = ok (r, w)) : Step v w ∧ VS rows Δ w ∧ Live w r.2 := by
  obtain ⟨p, i⟩ := r
  obtain ⟨-, hen, b⟩ := verifier_hole_term hv.base call
  have hen' : w.en = { v.en with t := w.en.t } := congrArg native.Verifier.en hen
  obtain ⟨g, s⟩ := built_frame hv hen' b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem forall2_of_raws {R : U32 → RawTerm → Prop} :
    ∀ l : List U32, (∀ a ∈ l, ∃ raw, R a raw) → ∃ rs, List.Forall₂ R l rs
  | [], _ => ⟨[], .nil⟩
  | a :: l, h => by
    obtain ⟨ra, hra⟩ := h a (by simp)
    obtain ⟨rl, hrl⟩ := forall2_of_raws l (fun x hx => h x (by simp [hx]))
    exact ⟨ra :: rl, .cons hra hrl⟩

theorem app {rows Δ} {v w : native.Verifier} {f r : U32} {args : Slice U32} (hv : VS rows Δ v)
    (call : native.Verifier.app v f args = ok (r, w)) (hf : Live v f := by vlive)
    (hargs : ∀ a ∈ args.val, Live v a := by vlive_slice) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨rf, hrf⟩ := hf.raw hv.base
  have hraws : ∀ a ∈ args.val, ∃ raw, RawTermDenotes (arenaCell v.en.t.scope.nodes) a raw :=
    fun a ha => (hargs a ha).raw hv.base
  obtain ⟨rs, hrs⟩ := forall2_of_raws args.val hraws
  obtain ⟨hen, b⟩ := verifier_app_term hv.base hrf hrs call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem arrow {rows Δ} {v w : native.Verifier} {dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.arrow v dom body = ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨rd, hrd⟩ := hd.raw hv.base
  obtain ⟨rb, hrb⟩ := hb.raw hv.base
  obtain ⟨hen, b⟩ := verifier_arrow_term hv.base hrd hrb call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem konst {rows Δ} {v w : native.Verifier} {dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.konst v dom body = ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨rd, hrd⟩ := hd.raw hv.base
  obtain ⟨rb, hrb⟩ := hb.raw hv.base
  obtain ⟨hen, b⟩ := verifier_konst_term hv.base hrd hrb call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem pi {rows Δ} {v w : native.Verifier} {p dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.pi v p dom body = ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨rd, hrd⟩ := hd.raw hv.base
  obtain ⟨rb, hrb⟩ := hb.raw hv.base
  obtain ⟨hen, b⟩ := verifier_pi_term hv.base hrd hrb call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem lam {rows Δ} {v w : native.Verifier} {p dom body r : U32} (hv : VS rows Δ v)
    (call : native.Verifier.lam v p dom body = ok (r, w)) (hd : Live v dom := by vlive)
    (hb : Live v body := by vlive) : Step v w ∧ VS rows Δ w ∧ Live w r := by
  obtain ⟨rd, hrd⟩ := hd.raw hv.base
  obtain ⟨rb, hrb⟩ := hb.raw hv.base
  obtain ⟨hen, b⟩ := verifier_lam_term hv.base hrd hrb call
  obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
  exact ⟨g, s, b.bound⟩

theorem bool_lit {rows Δ} {v w : native.Verifier} {bit : Bool} {r : Option U32} (hv : VS rows Δ v)
    (call : native.Verifier.bool_lit v bit = ok (r, w)) :
    Step v w ∧ VS rows Δ w ∧ ∀ i, r = some i → Live w i := by
  cases r with
  | none =>
    unfold native.Verifier.bool_lit at call
    cases hb : v.boolean with
    | none =>
      simp only [hb] at call
      cases (Prod.mk.inj (Result.ok_injective call)).2
      exact ⟨Step.refl hv, hv, fun _ hc => by cases hc⟩
    | some t =>
      obtain ⟨b, no, yes⟩ := t
      simp only [hb] at call
      cases bit <;> simp only [Bool.false_eq_true, ↓reduceIte] at call <;>
      · obtain ⟨_, _, call⟩ := bind_eq_ok call
        cases (Prod.mk.inj (Result.ok_injective call)).1
  | some i =>
    obtain ⟨_, _, _, _, hen, b⟩ := verifier_bool_lit_term hv.base call
    obtain ⟨g, s⟩ := built_frame hv (en_of hen) b.growth b.metas b.u
    exact ⟨g, s, fun j hj => by cases hj; exact b.bound⟩

/-! ### Schema checks -/

theorem holds {rows Δ} {v w : native.Verifier} {ctx : Slice (U32 × U32)} {ty lhs rhs : U32}
    {r : Option Unit} (hv : VS rows Δ v) (call : native.Verifier.holds v ctx ty lhs rhs = ok (r, w))
    (hF : HoldsRefusalFrame rows := by assumption) (ht : Live v ty := by vlive)
    (hl : Live v lhs := by vlive) (hr : Live v rhs := by vlive)
    (hctx : ∀ p ∈ ctx.val, Live v p.2 := by vlive_slice) :
    Step v w ∧ (r = some () → VS rows Δ w) := by
  obtain ⟨G, s⟩ := hv
  cases r with
  | none =>
    obtain ⟨ext, metas, map⟩ := hF s ht hl hr hctx call
    exact ⟨⟨s.store, s.levels, ext, metas, map⟩, fun hc => by cases hc⟩
  | some u =>
    cases u
    obtain ⟨_, _, _, _, G', _, _, ext, metas, u, s', _⟩ := holds_verifier_state s ht hl hr hctx call
    exact ⟨⟨s.store, s.levels, ext, metas, fun _ => by rw [u]⟩, fun _ => ⟨G', s'⟩⟩


/-- A lambda node built over live handles, at the verifier holding the new store. -/
theorem lam_node {rows Δ} {v : native.Verifier} {d b i : U32} {t : term.Terms} (hv : VS rows Δ v)
    (call : term.Terms.node v.en.t (expr_ast.Node.Lam d b) = ok (i, t))
    (hd : Live v d := by vlive) (hb : Live v b := by vlive) :
    Step v {v with en := { v.en with t }} ∧ VS rows Δ {v with en := { v.en with t }} ∧
      Live {v with en := { v.en with t }} i := by
  obtain ⟨rd, hrd⟩ := hd.raw hv.base
  obtain ⟨rb, hrb⟩ := hb.raw hv.base
  have bt := built_node hv.base call ⟨rd, rb, rfl, hrd, hrb⟩
  obtain ⟨g, s⟩ := built_frame (w := {v with en := { v.en with t }}) hv rfl bt.growth bt.metas bt.u
  exact ⟨g, s, bt.bound⟩

/-- The handles `fix_functional` reads from a declaration's value are live. -/
theorem fix_functional_live {rows Δ ev} {v : native.Verifier} {u : U32} {over : Bool}
    {o : Option (Option U32 × U32)} (hv : VS rows Δ v) (he : EnvAt rows ev v)
    (call : native.fix_functional v.en.t ev u over = ok o) :
    ∀ x, o = some x → Live v x.2 ∧ ∀ y, x.1 = some y → Live v y := by
  rintro ⟨d, f⟩ rfl
  obtain ⟨ctx, he⟩ := he
  have wf := hv.store.terms.nodesWF
  obtain ⟨_, _, _, _, _, _, _, hf, arm⟩ := fix_functional_terms he wf call
  refine ⟨rawTermDenotes_lt wf hf, ?_⟩
  rintro y rfl
  rcases arm with ⟨_, hc, _⟩ | ⟨_, dom, rd, hdom, hd, _⟩
  · cases hc
  · cases hdom
    exact rawTermDenotes_lt wf hd

/-- The handle `bitwise_function` reads from a declaration's value is live. -/
theorem bitwise_function_live {rows Δ ev} {v : native.Verifier} {op b : U32} {o : Option U32}
    (hv : VS rows Δ v) (he : EnvAt rows ev v) (call : native.bitwise_function v.en.t ev op b = ok o) :
    ∀ i, o = some i → Live v i := by
  rintro i rfl
  obtain ⟨ctx, he⟩ := he
  obtain ⟨_, _, _, _, _, _, _, _, hf⟩ := bitwise_function_terms he hv.store.terms.nodesWF call
  exact rawTermDenotes_lt hv.store.terms.nodesWF hf

end VF

end Layered.Check
