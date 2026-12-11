import Model.Native.Ops
import LeapRefinement.Terms.Store
import Layered.Terms.MetaCell
import Layered.Terms.Store
import Layered.Nbe.Physical.InitEngine
import Layered.Nbe.Sound.DerivesSound
import Layered.Check.RowNodesCongr
import Layered.Check.RenameCtx

/-!
# Native Arithmetic Verifier Bridge — Core State, Builders, and `holds → ClosedCheck`

Packed-store (`termCell` / `TermCellsExtend`) foundation connecting `Kernel.native.Verifier`
(`kernel/src/native.rs`) to `Model.Native.ClosedCheck` (`theory/Model/Native/`):

1. `natFreeWorld`: nat-free physical world over packed `termCell t.scope` and `arenaCell t.u.levels`.
2. `VState` / `VExt`: physical verifier invariant preserved across every builder and `Verifier.holds`,
   keeping `env`, `context`, `known`, `u`, `one`, `nat`, `zero`, `succ`, `boolean` fixed while
   growing `t.scope` monotonically (`TermCellsExtend`) and bumping `next`.
3. `DenotesHead` / `PeanoMatch` / `BoolsMatch`: ties `Verifier`'s `U32` handles to `Model.Native.Peano`
   and `Model.Native.Bools` in any agreeing `LogicalWorld` `L` (`L.ps = List.nil`, `L.unsafe_ = false`).
4. `VRead` & `VTeles`: reading open verifier terms under fresh placeholder IDs `ps : List U32`
   into `Expr L.ζ 0 ps.length` and `Ctx L.ζ 0 0 ps.length`, monotone under `TermCellsExtend`
   and weakening (`ps ++ [p]`).
5. Primitive builder lemmas (`v_c`, `v_c1`, `v_hole`, `v_lit`, `v_prop`, `v_app`, `v_app2`,
   `v_succ`, `v_zero`, `v_nat`, `v_bool_type`, `v_bool_lit`, `v_bool_arrow2`, `v_arrow`,
   `v_konst`, `v_pi`, `v_lam`) and the master schema theorem `holds_closedCheck` (plus
   `typed_closedCheck` and `congruence_closedCheck`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound
open Model.Native

namespace Layered.Stateful.Native

/-! ### 1. Nat-free physical world and verifier state -/

/-- Convert an extracted `env.Decl` into the evaluator's `DeclInfo`. -/
def declInfoOf (d : env.Decl) : DeclInfo :=
  ⟨d.params.val, d.ty, d.kind, d.unsafe_, d.«partial»⟩

/-- Nat-free physical world read from packed `(t, ev, kn)` (`authorized := fun _ => False`). -/
noncomputable def natFreeWorld (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) :
    Layered.Nbe.World := by
  classical exact
  { node := fun e => termCell t.scope e.val
    srcLevel := fun l => arenaCell t.u.levels l.val
    level := fun l => if h : ∃ u, LvlEval (arenaCell t.u.levels) l u then some h.choose else none
    decl := fun n =>
      if h : ∃ d : env.Decl, env.Environment.get ev n = Result.ok (.Ok d)
      then some (declInfoOf h.choose) else none
    known := kn
    natOp := fun n =>
      if h : ∃ op s, arenaCell ev.names n.val = some s ∧ native.Op.of s = Result.ok (some op)
      then some h.choose else none
    authorized := fun _ => False }

/-- Update `L.nodes` to a newer packed term store while keeping `E`, `B`, `srcLevels`, `ps`, and flags fixed. -/
noncomputable def withTerms (L : LogicalWorld) (t : term.Terms) : LogicalWorld :=
  { L with nodes := termCell t.scope }

/-- Update both `L.nodes` and `L.srcLevels` to a newer term store (e.g. after `Terms.succ` appends
level `1`) while keeping `E`, `B`, `ps`, and flags fixed (`(withTermsLevels L t).E = L.E`,
`(withTermsLevels L t).B = L.B`, so `Peano L.E`, `Bools L.E`, `DenotesHead`, and `ClosedCheck L.E`
are definitionally unchanged). -/
noncomputable def withTermsLevels (L : LogicalWorld) (t : term.Terms) : LogicalWorld :=
  { L with nodes := termCell t.scope, srcLevels := arenaCell t.u.levels }

/-- Agreement between `env.Environment.impl.decls` (`storage.Map.get`, read by `Closure.of`,
`fix_functional`, `bitwise_function`, and `native.verify`) and `env.Environment.get` (used in
`natFreeWorld.decl`). -/
def DeclsMapAgree (ev : env.Environment) : Prop :=
  ∀ n d,
    (do let m ← env.Environment.impl.decls ev
        storage.Map.get U32.Insts.CoreHashHash core.cmp.EqU32
          U32.Insts.Leap_kernelStorageStableHash U32.Insts.CoreHashHash
          core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
          (core.borrow.Borrow.Blanket Std.U32)
          PairU32ArcDecl.Insts.Leap_kernelStoragePageRecord m n) = Result.ok (some d) ↔
    env.Environment.get ev n = Result.ok (.Ok d)

/-- Reflexive-transitive closure of constants mentioned in `Definition` bodies reachable from
`root` (the exact worklist walked by `native.Closure.of`). -/
inductive DefWalk (W : Layered.Nbe.World) (root : U32) : U32 → Prop where
  | root : DefWalk W root root
  | step {m k : U32} {d : DeclInfo} {val : U32} {hints} :
      DefWalk W root m → W.decl m = some d → d.kind = .Definition val hints →
      CTermNames W.node val k → DefWalk W root k

/-- Every declaration term handle (`d.ty`, `Definition.value`, `Recursor.rule.rhs`) in `ev`
is already allocated below `termLen t.scope`, so extending `t.scope` adds no new `CRowEdge`. -/
def DeclsTermsIn (t : term.Terms) (ev : env.Environment) (kn : nbe.Known) : Prop :=
  ∀ n d, (natFreeWorld t ev kn).decl n = some d →
    d.ty.val < termLen t.scope ∧
    (∀ val hints, d.kind = .Definition val hints → val.val < termLen t.scope) ∧
    (∀ np ni nm nmin rules k ind r, d.kind = .Recursor np ni nm nmin rules k ind →
      r ∈ rules.val → r.rhs.val < termLen t.scope)

/-- Physical invariant of a `native.Verifier` engine in a closed nat-free checking frame:
carries `Inv`, `Layered.Terms.TermStoreOK` (for packed metadata & `abstract_free`),
`DeclsTermsIn` (so `t.scope` growth adds no `CRowEdge`), empty overlays, and levels `0`/`1`. -/
structure VState (G : Ghost) (Δ : Layered.Nbe.Ctx) (v : native.Verifier) : Prop where
  inv : Inv (natFreeWorld v.en.t v.en.env v.en.known) G Δ v.en
  storeOK : Layered.Terms.StoreOK v.en.t.u.levels v.en.t.scope
  declsIn : DeclsTermsIn v.en.t v.en.env v.en.known
  closed : Δ.params = List.nil ∧ Δ.unsafe_ = false ∧ Δ.partial_ = false ∧
    Δ.depth = 0 ∧ Δ.context = 0
  emptySlices : v.en.packed.val = List.nil ∧ v.en.extra.val = List.nil ∧ v.en.locals.val = List.nil
  levelZero : arenaCell v.en.t.u.levels 0 = some .Zero
  levelOne : arenaCell v.en.t.u.levels v.one.val = some (.Succ 0#u32)

/-- Monotonicity relation between two `native.Verifier` states within one `Verifier.op` run:
only `v.en.t.scope` grows and `v.next` advances (never wrapping). -/
structure VExt (v w : native.Verifier) : Prop where
  cells : TermCellsExtend v.en.t.scope w.en.t.scope
  uEq : w.en.t.u = v.en.t.u
  envEq : w.en.env = v.en.env
  ctxEq : w.en.context = v.en.context
  knownEq : w.en.known = v.en.known
  oneEq : w.one = v.one
  natEq : w.nat = v.nat
  zeroEq : w.zero = v.zero
  succEq : w.succ = v.succ
  boolEq : w.boolean = v.boolean
  nextLe : v.next.val ≤ w.next.val

theorem VExt.refl (v : native.Verifier) : VExt v v :=
  ⟨fun _ _ h => h, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, Nat.le_refl _⟩

theorem VExt.trans {u v w : native.Verifier} (h₁ : VExt u v) (h₂ : VExt v w) : VExt u w :=
  ⟨fun i nd hi => h₂.cells i nd (h₁.cells i nd hi),
   h₂.uEq.trans h₁.uEq, h₂.envEq.trans h₁.envEq, h₂.ctxEq.trans h₁.ctxEq,
   h₂.knownEq.trans h₁.knownEq, h₂.oneEq.trans h₁.oneEq, h₂.natEq.trans h₁.natEq,
   h₂.zeroEq.trans h₁.zeroEq, h₂.succEq.trans h₁.succEq, h₂.boolEq.trans h₁.boolEq,
   Nat.le_trans h₁.nextLe h₂.nextLe⟩

private theorem cTermNames_mono {node node' : U32 → Option expr_ast.Node}
    (hn : ∀ i x, node i = some x → node' i = some x) {e c : U32} (h : CTermNames node e c) :
    CTermNames node' e c := by
  induction h with
  | const hc => exact .const (hn _ _ hc)
  | projOwner hc => exact .projOwner (hn _ _ hc)
  | projRecv hc _ ih => exact .projRecv (hn _ _ hc) ih
  | appL hc _ ih => exact .appL (hn _ _ hc) ih
  | appR hc _ ih => exact .appR (hn _ _ hc) ih
  | lamDom hc _ ih => exact .lamDom (hn _ _ hc) ih
  | lamBody hc _ ih => exact .lamBody (hn _ _ hc) ih
  | piDom hc _ ih => exact .piDom (hn _ _ hc) ih
  | piBody hc _ ih => exact .piBody (hn _ _ hc) ih
  | letTy hc _ ih => exact .letTy (hn _ _ hc) ih
  | letVal hc _ ih => exact .letVal (hn _ _ hc) ih
  | letBody hc _ ih => exact .letBody (hn _ _ hc) ih

private theorem natFreeWorld_decl_vext {v w : native.Verifier} (hext : VExt v w) :
    (natFreeWorld w.en.t w.en.env w.en.known).decl = (natFreeWorld v.en.t v.en.env v.en.known).decl := by
  unfold natFreeWorld
  rw [hext.envEq]

private theorem natFreeWorld_node_vext {v w : native.Verifier} (hext : VExt v w) :
    ∀ i x, (natFreeWorld v.en.t v.en.env v.en.known).node i = some x →
      (natFreeWorld w.en.t w.en.env w.en.known).node i = some x :=
  fun i x h => hext.cells i.val x h

private theorem cRowEdge_vext {v w : native.Verifier} (hext : VExt v w) {n m : U32}
    (h : CRowEdge (natFreeWorld v.en.t v.en.env v.en.known) n m) :
    CRowEdge (natFreeWorld w.en.t w.en.env w.en.known) n m := by
  have hd := natFreeWorld_decl_vext hext
  have hn := natFreeWorld_node_vext hext
  cases h with
  | ty hd' ht => exact .ty (hd ▸ hd') (cTermNames_mono hn ht)
  | defVal hd' hs hk ht => exact .defVal (hd ▸ hd') hs hk (cTermNames_mono hn ht)
  | recRuleCtor hd' hk hr => exact .recRuleCtor (hd ▸ hd') hk hr
  | recRuleRhs hd' hk hr ht => exact .recRuleRhs (hd ▸ hd') hk hr (cTermNames_mono hn ht)
  | ctorInduct hd' hk => exact .ctorInduct (hd ▸ hd') hk
  | recInduct hd' hk => exact .recInduct (hd ▸ hd') hk
  | indCtor hd' hk hc => exact .indCtor (hd ▸ hd') hk hc
  | indAll hd' hk hm => exact .indAll (hd ▸ hd') hk hm

/-- `CFootprint` is monotone under `VExt` (growing `t.scope` preserves every existing `CTermNames`
and `CRowEdge`, while leaving `env` and `known` unchanged). -/
theorem cfootprint_of_vext {v w : native.Verifier} {g : GenContextC} {K : U32 → Prop} {n : U32}
    (h : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K n) (hext : VExt v w) :
    CFootprint (natFreeWorld w.en.t w.en.env w.en.known) g K n := by
  induction h with
  | ofKey hk => exact .ofKey hk
  | ofSpelling hs => exact .ofSpelling hs
  | step _ he ih => exact .step ih (cRowEdge_vext hext he)

/-! ### Reading a row's declaration terms in a grown store -/

section Grown

/-- Some `ExprDenotes` over `nodes` reads the handle `e`. -/
private def ReadAt {ζ : Sigs} (E : Env ζ) (K : HeadRuleSet ζ) {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
    (B : BindingTable E pre) (nodes : Nat → Option expr_ast.Node) (levels : Nat → Option level_ast.Univ)
    (ps : List U32) (hnd : ps.Nodup) (e : U32) : Prop :=
  ∃ (n m : Nat) (Ξ : LocalTele ζ ps.length n m) (φ : U32 → Option (Var n)) (t : Expr ζ ps.length n),
    ExprDenotes E K B nodes levels ps hnd Ξ φ e t

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as}
  {B : BindingTable E pre} {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
  {ps : List U32} {hnd : ps.Nodup}

private theorem readAt_children {p : U32} {x : expr_ast.Node} (h : ReadAt E K B nodes levels ps hnd p)
    (hc : nodes p.val = some x) :
    match x with
    | .App f a => ReadAt E K B nodes levels ps hnd f ∧ ReadAt E K B nodes levels ps hnd a
    | .Lam d b => ReadAt E K B nodes levels ps hnd d ∧ ReadAt E K B nodes levels ps hnd b
    | .Pi d b => ReadAt E K B nodes levels ps hnd d ∧ ReadAt E K B nodes levels ps hnd b
    | .Let a v b => ReadAt E K B nodes levels ps hnd a ∧ ReadAt E K B nodes levels ps hnd v ∧
        ReadAt E K B nodes levels ps hnd b
    | .Proj _ _ s => ReadAt E K B nodes levels ps hnd s
    | _ => True := by
  obtain ⟨n, m, Ξ, φ, t, hd⟩ := h
  cases hd with
  | bound _ hcell => rw [hcell] at hc; cases hc; trivial
  | free hcell _ => rw [hcell] at hc; cases hc; trivial
  | sort hcell _ => rw [hcell] at hc; cases hc; trivial
  | const hcell _ _ _ _ => rw [hcell] at hc; cases hc; trivial
  | app hcell hf ha => rw [hcell] at hc; cases hc; exact ⟨⟨_, _, _, _, _, hf⟩, ⟨_, _, _, _, _, ha⟩⟩
  | lam hcell ht hb => rw [hcell] at hc; cases hc; exact ⟨⟨_, _, _, _, _, ht⟩, ⟨_, _, _, _, _, hb⟩⟩
  | pi hcell ht hb => rw [hcell] at hc; cases hc; exact ⟨⟨_, _, _, _, _, ht⟩, ⟨_, _, _, _, _, hb⟩⟩
  | letE hcell ht hv hb =>
    rw [hcell] at hc; cases hc
    exact ⟨⟨_, _, _, _, _, ht⟩, ⟨_, _, _, _, _, hv⟩, ⟨_, _, _, _, _, hb⟩⟩
  | natLit hcell _ => rw [hcell] at hc; cases hc; trivial
  | strLit hcell _ => rw [hcell] at hc; cases hc; trivial
  | proj hcell _ _ _ _ _ _ hs _ _ _ => rw [hcell] at hc; cases hc; exact ⟨_, _, _, _, _, hs⟩

private theorem readAt_cell {p : U32} (h : ReadAt E K B nodes levels ps hnd p) : ∃ x, nodes p.val = some x := by
  obtain ⟨n, m, Ξ, φ, t, hd⟩ := h
  cases hd <;> exact ⟨_, ‹_›⟩

private theorem nodesV_some {p : U32} {X : Leap.SessionTheory.NodeView U32}
    (h : Layered.Session.nodesV nodes (Layered.Session.index p) = some X) :
    ∃ Y, nodes p.val = some Y ∧ Layered.Session.nodeV Y = X :=
  Option.map_eq_some_iff.mp h

/-- Every slot the cell walks from a read handle reach is read. -/
private theorem readAt_below {t : U32} (ht : ReadAt E K B nodes levels ps hnd t) :
    ∀ {h : U32}, Layered.Check.SlotBelow Layered.Session.index (Layered.Session.nodesV nodes) t h →
      ReadAt E K B nodes levels ps hnd h := by
  intro h hb
  induction hb with
  | refl => exact ht
  | appF _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.app.inj hv
    exact (readAt_children ih hY).1
  | appA _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.app.inj hv
    exact (readAt_children ih hY).2
  | lamD _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.lam.inj hv
    exact (readAt_children ih hY).1
  | lamB _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.lam.inj hv
    exact (readAt_children ih hY).2
  | piD _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.pi.inj hv
    exact (readAt_children ih hY).1
  | piB _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl⟩ := Leap.SessionTheory.NodeView.pi.inj hv
    exact (readAt_children ih hY).2
  | letT _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := Leap.SessionTheory.NodeView.letE.inj hv
    exact (readAt_children ih hY).1
  | letV _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := Leap.SessionTheory.NodeView.letE.inj hv
    exact (readAt_children ih hY).2.1
  | letB _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, rfl, rfl⟩ := Leap.SessionTheory.NodeView.letE.inj hv
    exact (readAt_children ih hY).2.2
  | projS _ hc ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_some hc
    cases Y <;> simp only [Layered.Session.nodeV, reduceCtorEq] at hv
    obtain ⟨rfl, -, rfl⟩ := Leap.SessionTheory.NodeView.proj.inj hv
    exact readAt_children ih hY

end Grown

/-- A row a store reads keeps its reading in a grown store. -/
private theorem rowReadsAsC_vext {v w : native.Verifier} (hext : VExt v w) {L : LogicalWorld}
    {d : DeclInfo} {occ : Occurrence} (h : RowReadsAsC (withTerms L v.en.t) d occ) :
    RowReadsAsC (withTerms L w.en.t) d occ := by
  have hn : ∀ i x, termCell v.en.t.scope i = some x → termCell w.en.t.scope i = some x := hext.cells
  obtain ⟨rc, hnd, ty₀, u, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := h
  have hA : ∀ hh, Layered.Check.SlotBelow Layered.Session.index
      (Layered.Session.nodesV (termCell v.en.t.scope)) d.ty hh →
      Layered.Session.nodesV (termCell w.en.t.scope) (Layered.Session.index hh) =
        Layered.Session.nodesV (termCell v.en.t.scope) (Layered.Session.index hh) := by
    intro hh hb
    obtain ⟨x, hx⟩ := readAt_cell (readAt_below ⟨_, _, _, _, _, h2⟩ hb)
    have hx' : termCell v.en.t.scope hh.val = some x := hx
    simp only [Layered.Session.nodesV, Layered.Session.index, hx', hn _ _ hx']
  refine ⟨rc, hnd, ty₀, u, h1, ExprDenotes.mono_nodes hn h2, ExprProjTeleOK.mono_nodes hn h3, h4, h5, ?_, h7,
    ?_, ?_, h10⟩
  · intro val hints hk hs
    obtain ⟨v₀, a, b, c, e⟩ := h6 val hints hk hs
    exact ⟨v₀, ExprDenotes.mono_nodes hn a, ExprProjTeleOK.mono_nodes hn b, c, e⟩
  · intro ind np nf hk
    obtain ⟨ι, η, sSort, c, occInd, e1, e2, e3, e4, e5, f⟩ := h8 ind np nf hk
    refine ⟨ι, η, sSort, c, occInd, e1, e2, e3, e4, e5, fun hz hc hi dec hdec => ?_⟩
    obtain ⟨hEq, hw⟩ := f hz hc hi dec hdec
    exact ⟨hEq, Layered.Check.writtenCtorTele_below hA hw⟩
  · intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, e1, e2, e3, e4, e5, e6, e7, e8, e9, f⟩ :=
      h9 np ni nm nmin rules k ind hk
    refine ⟨ι, η, sSort, dec, occInd, hpsLen, e1, e2, e3, e4, e5, e6, e7, e8, e9, ?_⟩
    intro _ _ r hr
    obtain ⟨c, occC, rhs₀, a1, a2, a3, a4, a5, a6, a7⟩ := f r hr
    exact ⟨c, occC, rhs₀, a1, a2, a3, ExprDenotes.mono_nodes hn a4, ExprProjTeleOK.mono_nodes hn a5, a6, a7⟩

/-- `VExt` lifts a `WorldAgreesC` witness on `natFreeWorld` from `v` to `w` (provided `K` is
invariant, e.g. names constants of existing rows / spellings). -/
theorem worldAgreesC_of_vext {v w : native.Verifier} {g : GenContextC} {K : U32 → Prop}
    {L : LogicalWorld}
    (hL : WorldAgreesC (natFreeWorld v.en.t v.en.env v.en.known) g K (withTerms L v.en.t))
    (hext : VExt v w)
    (hclosed : ∀ n m, CRowEdge (natFreeWorld w.en.t w.en.env w.en.known) n m →
      CRowEdge (natFreeWorld v.en.t v.en.env v.en.known) n m) :
    WorldAgreesC (natFreeWorld w.en.t w.en.env w.en.known) g K (withTerms L w.en.t) := by
  have hW : natFreeWorld w.en.t w.en.env w.en.known =
      { natFreeWorld v.en.t v.en.env v.en.known with node := fun e => termCell w.en.t.scope e.val } := by
    unfold natFreeWorld
    rw [hext.envEq, hext.knownEq, hext.uEq]
  rw [hW] at hclosed ⊢
  have back : ∀ {n : U32}, CFootprint { natFreeWorld v.en.t v.en.env v.en.known with
      node := fun e => termCell w.en.t.scope e.val } g K n →
      CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K n := by
    intro n h
    induction h with
    | ofKey hk => exact .ofKey hk
    | ofSpelling hs => exact .ofSpelling hs
    | step _ he ih => exact .step ih (hclosed _ _ he)
  exact
    { declSound := fun n d occ hdn hocc => rowReadsAsC_vext hext (hL.declSound n d occ hdn hocc)
      resolveSafe := hL.resolveSafe
      resolvesSafeFoot := fun n d hfoot hdn hs => hL.resolvesSafeFoot n d (back hfoot) hdn hs
      spellingsAgree := hL.spellingsAgree
      knownMatch := by obtain ⟨⟩ := hL.knownMatch; constructor <;> assumption
      nodesAgree := fun _ _ h => h
      nodesAgreeInv := fun _ _ h => h
      ctorCoordKind := hL.ctorCoordKind
      srcLevelsAgree := hL.srcLevelsAgree
      levelsAgree := hL.levelsAgree
      reservedBuiltins := hL.reservedBuiltins
      nativeSound := fun _ _ _ _ _ _ _ _ _ hauth => by simp [natFreeWorld] at hauth
      propProjMotiveOK := hL.propProjMotiveOK }

/-! ### 2. Closed head denotations, Peano/Bools coupling, and open placeholder readings -/

/-- Constant handle `n` instantiated at `k` copies of level `1` (`Level.succ .zero`) denotes
closed expression `h : Expr L.ζ 0 0` in `L`. -/
def DenotesHead (L : LogicalWorld) (n : U32) (k : Nat) (h : Expr L.ζ 0 0) : Prop :=
  ∃ occ rc, L.B.resolve n = some occ ∧ L.B.coord occ = some rc ∧
    denoteCoord (ℓ := 0) L.E L.B rc (List.replicate k (.succ .zero)) = some h

/-- Every constant returned by `native.Closure.get c text = Result.ok (some d)` lies in `CFootprint`
of `K₀` in `natFreeWorld v.en.t v.en.env v.en.known`. -/
def ClosureInFootprint (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (c : native.Closure) : Prop :=
  ∀ text d, native.Closure.get c text = Result.ok (some d) →
    CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ d

/-- Any safe declaration `n` in `CFootprint` with universe arity `k` denotes a closed head
`h : Expr L.ζ 0 0` at `k` copies of level `1` (from `WorldAgreesC.resolvesSafeFoot` +
`RowReadsAsC`). -/
theorem denotesHead_of_safe_footprint {v : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {n : U32} {d : DeclInfo} {k : Nat}
    (hL : WorldAgreesC (natFreeWorld v.en.t v.en.env v.en.known) g K₀ (withTerms L v.en.t))
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ n)
    (hdecl : (natFreeWorld v.en.t v.en.env v.en.known).decl n = some d)
    (hsafe : d.Safe) (harity : d.params.length = k) :
    ∃ h : Expr L.ζ 0 0, DenotesHead L n k h := by
  obtain ⟨occ, hocc⟩ := hL.resolvesSafeFoot n d hfoot hdecl hsafe
  obtain ⟨rc, hnd, ty₀, u, hco, -, -, -, hden, -⟩ := hL.declSound n d occ hdecl hocc
  obtain ⟨t, ht, -⟩ := hden (ℓ := 0) (List.replicate k (.succ .zero)) (by simp [harity])
  exact ⟨t, occ, rc, hocc, hco, ht⟩

/-- Coupling of `v`'s `Nat`/`Nat.zero`/`Nat.succ` handles to a `Model.Native.Peano L.E`
matching `litN L.E L.B`, with all three handles in `CFootprint`. -/
structure PeanoMatch (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (P : Peano L.E) : Prop where
  footNat : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ v.nat
  footZero : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ v.zero
  footSucc : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ v.succ
  nat : DenotesHead L v.nat 0 P.nat
  zero : DenotesHead L v.zero 0 P.zero
  succ : DenotesHead L v.succ 0 P.succ
  litEq : ∀ k : Nat, litN L.E L.B k = some (P.lit k)

/-- Coupling of `v.boolean = some (b, ff, tt)` to `Bools L.E`, with all three handles in `CFootprint`. -/
structure BoolsMatch (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (b ff tt : U32) (Bl : Bools L.E) : Prop where
  footBool : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ b
  footFf : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ ff
  footTt : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ tt
  bool : DenotesHead L b 0 Bl.bool
  ff : DenotesHead L ff 0 Bl.ff
  tt : DenotesHead L tt 0 Bl.tt

/-- Bundle of a closed, safe `LogicalWorld` `L` coupled to `v` with Peano/Bool heads and
nat-free world agreement at footprint root `K₀` (every constant in `Closure.of` lies in `CFootprint`). -/
structure VWorld (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (P : Peano L.E) (Bl : Option (Bools L.E)) : Prop where
  psEmpty : L.ps = List.nil
  safe : L.unsafe_ = false
  srcLevels : L.srcLevels = arenaCell v.en.t.u.levels
  agrees : WorldAgreesC (natFreeWorld v.en.t v.en.env v.en.known) g K₀ (withTerms L v.en.t)
  peano : PeanoMatch v g K₀ L P
  bools : ∀ b ff tt, v.boolean = some (b, ff, tt) →
    ∃ B, Bl = some B ∧ BoolsMatch v g K₀ L b ff tt B

theorem VWorld.mono {v w : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    (hW : VWorld v g K₀ L P Bl) (hext : VExt v w)
    (hclosed : ∀ n m, CRowEdge (natFreeWorld w.en.t w.en.env w.en.known) n m →
      CRowEdge (natFreeWorld v.en.t v.en.env v.en.known) n m) :
    VWorld w g K₀ L P Bl where
  psEmpty := hW.psEmpty
  safe := hW.safe
  srcLevels := by rw [hext.uEq]; exact hW.srcLevels
  agrees := worldAgreesC_of_vext hW.agrees hext hclosed
  peano :=
    { footNat := by rw [hext.natEq]; exact cfootprint_of_vext hW.peano.footNat hext
      footZero := by rw [hext.zeroEq]; exact cfootprint_of_vext hW.peano.footZero hext
      footSucc := by rw [hext.succEq]; exact cfootprint_of_vext hW.peano.footSucc hext
      nat := by rw [hext.natEq]; exact hW.peano.nat
      zero := by rw [hext.zeroEq]; exact hW.peano.zero
      succ := by rw [hext.succEq]; exact hW.peano.succ
      litEq := hW.peano.litEq }
  bools := by
    intro b ff tt hbw
    rw [hext.boolEq] at hbw
    obtain ⟨B, hB, hM⟩ := hW.bools b ff tt hbw
    exact ⟨B, hB, ⟨cfootprint_of_vext hM.footBool hext, cfootprint_of_vext hM.footFf hext,
      cfootprint_of_vext hM.footTt hext, hM.bool, hM.ff, hM.tt⟩⟩

private theorem avoids_vext {v w : native.Verifier} (hext : VExt v w) {e : U32} {i : Nat}
    (h : Avoids (natFreeWorld v.en.t v.en.env v.en.known) e i) :
    Avoids (natFreeWorld w.en.t w.en.env w.en.known) e i := by
  have hn := natFreeWorld_node_vext hext
  induction h with
  | bound hc hj => exact .bound (hn _ _ hc) hj
  | free hc => exact .free (hn _ _ hc)
  | sort hc => exact .sort (hn _ _ hc)
  | const hc => exact .const (hn _ _ hc)
  | nat hc => exact .nat (hn _ _ hc)
  | str hc => exact .str (hn _ _ hc)
  | app hc _ _ ih1 ih2 => exact .app (hn _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hn _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hn _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hn _ _ hc) ih1 ih2 ih3
  | proj hc _ ih => exact .proj (hn _ _ hc) ih

/-- A name `CTermNames` finds in an extension of a store, below a handle the store reads, it finds
in the store itself. -/
private theorem cTermNames_of_denotes {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes nodes' : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnodup : ps.Nodup}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e c : U32}
    (hc : CTermNames (fun x => nodes' x.val) e c) :
    ∀ {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)} {t : Expr ζ ps.length n},
      ExprDenotes E K B nodes levels ps hnodup Ξ φ e t → CTermNames (fun x => nodes x.val) e c := by
  induction hc with
  | const hcell =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .const ‹_›
  | projOwner hcell =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projOwner ‹_›
  | projRecv hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projRecv ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamDom hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamDom ‹_› (ih (by assumption))
  | lamBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamBody ‹_› (ih (by assumption))
  | piDom hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piDom ‹_› (ih (by assumption))
  | piBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piBody ‹_› (ih (by assumption))
  | letTy hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letTy ‹_› (ih (by assumption))
  | letVal hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letVal ‹_› (ih (by assumption))
  | letBody hcell _ ih =>
    intro n m Ξ φ t hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letBody ‹_› (ih (by assumption))

/-- A name `CTermNames` finds in an extension of a store, below a handle the store decodes, it
finds in the store itself. -/
private theorem cTermNames_of_raw {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x) {e c : U32}
    (hc : CTermNames (fun x => nodes' x.val) e c) :
    ∀ {raw : RawTerm}, RawTermDenotes nodes e raw → CTermNames (fun x => nodes x.val) e c := by
  induction hc with
  | const hcell =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .const ‹_›
  | projOwner hcell =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projOwner ‹_›
  | projRecv hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .projRecv ‹_› (ih (by assumption))
  | appL hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appL ‹_› (ih (by assumption))
  | appR hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .appR ‹_› (ih (by assumption))
  | lamDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamDom ‹_› (ih (by assumption))
  | lamBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .lamBody ‹_› (ih (by assumption))
  | piDom hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piDom ‹_› (ih (by assumption))
  | piBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .piBody ‹_› (ih (by assumption))
  | letTy hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letTy ‹_› (ih (by assumption))
  | letVal hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letVal ‹_› (ih (by assumption))
  | letBody hcell _ ih =>
    intro raw hd
    cases hd <;> (have h2 := hn _ _ ‹nodes _ = some _›; rw [h2] at hcell; cases hcell)
    exact .letBody ‹_› (ih (by assumption))

/-- Under `VState`, all declarations in `v.en.env` are closed in `v.en.t.scope`, so `VExt`
preserves `VWorld` with no extra `CRowEdge` side condition. -/
theorem VState.vworld_mono {G : Ghost} {Δ : Layered.Nbe.Ctx} {v w : native.Verifier}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hext : VExt v w) :
    VWorld w g K₀ L P Bl := by
  refine hW.mono hext fun n m he => ?_
  have hd := natFreeWorld_decl_vext hext
  have hn : ∀ i x, termCell v.en.t.scope i = some x → termCell w.en.t.scope i = some x := hext.cells
  have back : ∀ {e c : U32}, e.val < termLen v.en.t.scope →
      CTermNames (natFreeWorld w.en.t w.en.env w.en.known).node e c →
      CTermNames (natFreeWorld v.en.t v.en.env v.en.known).node e c := fun hlt hc => by
    obtain ⟨raw, hraw⟩ := hst.storeOK.terms.decodes _ hlt
    exact cTermNames_of_raw hn hc hraw
  cases he with
  | ty hd' ht =>
    rw [hd] at hd'
    exact .ty hd' (back (hst.declsIn _ _ hd').1 ht)
  | defVal hd' hs hk ht =>
    rw [hd] at hd'
    exact .defVal hd' hs hk (back ((hst.declsIn _ _ hd').2.1 _ _ hk) ht)
  | recRuleCtor hd' hk hr => exact .recRuleCtor (hd ▸ hd') hk hr
  | recRuleRhs hd' hk hr ht =>
    rw [hd] at hd'
    exact .recRuleRhs hd' hk hr (back ((hst.declsIn _ _ hd').2.2 _ _ _ _ _ _ _ _ hk hr) ht)
  | ctorInduct hd' hk => exact .ctorInduct (hd ▸ hd') hk
  | recInduct hd' hk => exact .recInduct (hd ▸ hd') hk
  | indCtor hd' hk hc => exact .indCtor (hd ▸ hd') hk hc
  | indAll hd' hk hm => exact .indAll (hd ▸ hd') hk hm

/-- Convert a `Metalean.Ctx` (no `let` bindings) into a `LocalTele`. -/
def localTeleOfCtx {ζ : Sigs} {ℓ : Nat} : {k : Nat} → Metalean.Ctx ζ ℓ 0 k → LocalTele ζ ℓ k k
  | 0, .nil => .nil
  | _ + 1, .snoc Γ A => (localTeleOfCtx Γ).snocVar A

/-- Map the `i`-th placeholder ID `ps[i]` to `Var i : Var ps.length` (`0` = outermost). -/
def placeholderMap : (ps : List U32) → U32 → Option (Var ps.length)
  | List.nil, _ => none
  | p :: ps, q =>
      if q = p then some ⟨0, by simp⟩
      else (placeholderMap ps q).map fun v => ⟨v.val + 1, by simp⟩

/-- Structural projection-safety for a verifier handle `e : U32` reading as `E_e : Expr L.ζ 0 k`:
every `.Proj` node reachable below `e` in `nodes` sits inside a closed, well-typed subterm in
`L.E[.nil]` (vacuously true for all projection-free syntax built by `Verifier`'s builders, with
zero top-level typing assumptions on `E_e` or binder domains, and satisfied by closed safe
definition subterms extracted by `fix_functional` / `bitwise_function`). -/
inductive VClosedProj (L : LogicalWorld) (nodes : Nat → Option expr_ast.Node) :
    {k : Nat} → U32 → Expr L.ζ 0 k → Prop where
  | closedTyped {k : Nat} {e : U32} {E_e : Expr L.ζ 0 k} {E₀ T : Expr L.ζ 0 0} :
      E_e = E₀.rename (Fin.elim0 : Ren 0 k) →
      ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil .nil (fun _ => none) e E₀ →
      ExprProjTeleOK L.E L.B nodes e E₀ →
      (L.E[.nil] ⊢ E₀ : T) →
      VClosedProj L nodes (k := k) e E_e
  | bound {k : Nat} {e : U32} {i : U32} {v : Var k} :
      nodes e.val = some (.Bound i) → VClosedProj L nodes e (.var v)
  | free {k : Nat} {e : U32} {p : U32} {v : Var k} :
      nodes e.val = some (.Free p) → VClosedProj L nodes e (.var v)
  | sort {k : Nat} {e : U32} {l : U32} {lv : Level 0} :
      nodes e.val = some (.Sort l) → VClosedProj L nodes (k := k) e (.sort lv)
  | const {k : Nat} {e : U32} {n : U32} {us : expr_ast.universe_args.UniverseArgs} {t : Expr L.ζ 0 k} :
      nodes e.val = some (.Const n us) → VClosedProj L nodes e t
  | natLit {k : Nat} {e : U32} {n : BigUint} {t : Expr L.ζ 0 k} :
      nodes e.val = some (.Nat n) → VClosedProj L nodes e t
  | strLit {k : Nat} {e : U32} {s : String} {t : Expr L.ζ 0 k} :
      nodes e.val = some (.Str s) → VClosedProj L nodes e t
  | app {k : Nat} {e f a : U32} {fE aE : Expr L.ζ 0 k} :
      nodes e.val = some (.App f a) →
      VClosedProj L nodes f fE → VClosedProj L nodes a aE →
      VClosedProj L nodes e (.app fE aE)
  | lam {k : Nat} {e d b : U32} {dE : Expr L.ζ 0 k} {bE : Expr L.ζ 0 (k + 1)} :
      nodes e.val = some (.Lam d b) →
      VClosedProj L nodes d dE → VClosedProj L nodes b bE →
      VClosedProj L nodes e (.lam dE bE)
  | pi {k : Nat} {e d b : U32} {dE : Expr L.ζ 0 k} {bE : Expr L.ζ 0 (k + 1)} :
      nodes e.val = some (.Pi d b) →
      VClosedProj L nodes d dE → VClosedProj L nodes b bE →
      VClosedProj L nodes e (.forallE dE bE)
  | letE {k : Nat} {e t v b : U32} {tE vE : Expr L.ζ 0 k} {bE : Expr L.ζ 0 (k + 1)} :
      nodes e.val = some (.Let t v b) →
      VClosedProj L nodes t tE → VClosedProj L nodes v vE → VClosedProj L nodes b bE →
      VClosedProj L nodes e (.letE tE vE bE)

theorem VClosedProj.mono {L : LogicalWorld} {nodes nodes' : Nat → Option expr_ast.Node}
    (hn : ∀ i x, nodes i = some x → nodes' i = some x)
    {k : Nat} {e : U32} {E_e : Expr L.ζ 0 k} (h : VClosedProj L nodes e E_e) :
    VClosedProj L nodes' e E_e := by
  induction h with
  | @closedTyped k e E_e E₀ T hEq hd hp ht =>
    exact .closedTyped (k := k) hEq (ExprDenotes.mono_nodes hn hd) (ExprProjTeleOK.mono_nodes hn hp) ht
  | bound hc => exact .bound (hn _ _ hc)
  | free hc => exact .free (hn _ _ hc)
  | sort hc => exact .sort (hn _ _ hc)
  | const hc => exact .const (hn _ _ hc)
  | natLit hc => exact .natLit (hn _ _ hc)
  | strLit hc => exact .strLit (hn _ _ hc)
  | app hc _ _ ih1 ih2 => exact .app (hn _ _ hc) ih1 ih2
  | lam hc _ _ ih1 ih2 => exact .lam (hn _ _ hc) ih1 ih2
  | pi hc _ _ ih1 ih2 => exact .pi (hn _ _ hc) ih1 ih2
  | letE hc _ _ _ ih1 ih2 ih3 => exact .letE (hn _ _ hc) ih1 ih2 ih3

theorem VClosedProj.rename {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {k : Nat} {e : U32} {E_e : Expr L.ζ 0 k} (h : VClosedProj L nodes e E_e) :
    ∀ {k' : Nat} (ρ : Ren k k'), VClosedProj L nodes e (E_e.rename ρ) := by
  induction h with
  | @closedTyped k e E_e E₀ T hEq hd hp ht =>
    intro k' ρ
    have hEq' : E_e.rename ρ = E₀.rename (Fin.elim0 : Ren 0 k') := by
      rw [hEq, Expr.rename_rename]
      exact congrArg (fun r => E₀.rename r) (funext fun (v : Fin 0) => v.elim0)
    exact .closedTyped (k := k') hEq' hd hp ht
  | bound hc => intro k' ρ; exact .bound (k := k') hc
  | free hc => intro k' ρ; exact .free (k := k') hc
  | sort hc => intro k' ρ; exact .sort (k := k') hc
  | const hc => intro k' ρ; exact .const (k := k') hc
  | natLit hc => intro k' ρ; exact .natLit (k := k') hc
  | strLit hc => intro k' ρ; exact .strLit (k := k') hc
  | app hc _ _ ih1 ih2 => intro k' ρ; exact .app hc (ih1 ρ) (ih2 ρ)
  | lam hc _ _ ih1 ih2 => intro k' ρ; exact .lam hc (ih1 ρ) (ih2 ρ.lift)
  | pi hc _ _ ih1 ih2 => intro k' ρ; exact .pi hc (ih1 ρ) (ih2 ρ.lift)
  | letE hc _ _ _ ih1 ih2 ih3 => intro k' ρ; exact .letE hc (ih1 ρ) (ih2 ρ) (ih3 ρ.lift)

/-- Structural reading of physical handle `e : U32` in `t.scope` as open expression
`E_e : Expr L.ζ 0 ps.length` under placeholder list `ps` and telescope `Γ`: no loose bound
variables (`∀ i, Avoids ... e i`), all constants inside `CFootprint` of `K₀`, `ExprDenotes` +
`ExprProjTeleOK`, and projection-safety `VClosedProj`. Does NOT assert top-level object-language
typing on `E_e` (object typing is established at checked boundaries `holds_closedCheck`,
`typed_closedCheck`, `congruence_closedCheck`). -/
def VRead (L : LogicalWorld) (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (ps : List U32) (Γ : Metalean.Ctx L.ζ 0 0 ps.length) (e : U32) (E_e : Expr L.ζ 0 ps.length) : Prop :=
  ps.Nodup ∧
  (∀ p ∈ ps, p.val < v.next.val) ∧
  (∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) e i) ∧
  (∀ c, CTermNames (fun x => termCell v.en.t.scope x.val) e c →
    CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ c) ∧
  ExprDenotes L.E .all L.B (termCell v.en.t.scope) L.srcLevels List.nil List.nodup_nil
    (localTeleOfCtx Γ) (placeholderMap ps) e E_e ∧
  ExprProjTeleOK L.E L.B (termCell v.en.t.scope) e E_e ∧
  VClosedProj L (termCell v.en.t.scope) e E_e

/-- A telescope `ctx : List (U32 × U32)` matches `Γ : Ctx L.ζ 0 0 k` in `(L, v)`:
distinct placeholders `< v.next`, and each domain `ctx[i].2` reads as `Γ`'s `i`-th binder domain
under the prefix `ps.take i`. -/
inductive VTeles (L : LogicalWorld) (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop) :
    (ctx : List (U32 × U32)) → Metalean.Ctx L.ζ 0 0 ctx.length → Prop where
  | nil : VTeles L v g K₀ List.nil .nil
  | snoc {ctx : List (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.length}
      {p dom : U32} {D : Expr L.ζ 0 ctx.length} :
      VTeles L v g K₀ ctx Γ →
      p ∉ ctx.map Prod.fst →
      p.val < v.next.val →
      VRead L v g K₀ (ctx.map Prod.fst) (by simpa using Γ) dom (by simpa using D) →
      VTeles L v g K₀ (ctx ++ [(p, dom)]) (by simpa [List.length_append] using Γ.snoc D)


/-- The empty telescope is well formed. -/
theorem ctxOK_nil (L : LogicalWorld) :
    L.E[(localTeleOfCtx (.nil : Metalean.Ctx L.ζ 0 0 0)).toCtx] ⊢ ok :=
  .nil

/-- The one-variable `Nat` telescope is well formed. -/
theorem ctxOK_tele1 (L : LogicalWorld) (P : Peano L.E) :
    L.E[(localTeleOfCtx (tele1 P.N : Metalean.Ctx L.ζ 0 0 1)).toCtx] ⊢ ok := by
  have h : L.E[(.nil : Metalean.Ctx L.ζ 0 0 0)] ⊢ P.nat typ :=
    Metalean.TypeEq.left (Metalean.Defeq.uniqTy L.hE .nil (P.lit_ty 0) (P.lit_ty 0))
  have he : (Fin.elim0 : Subst L.ζ 0 0 0) = Subst.id := funext fun v => v.elim0
  exact .snoc .nil (by simpa [localTeleOfCtx, LocalTele.toCtx, LocalTele.letSubst, he, Expr.subst_id] using h)

theorem VRead.mono {L : LogicalWorld} {v w : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v g K₀ ps Γ e E_e) (hext : VExt v w) :
    VRead L w g K₀ ps Γ e E_e := by
  obtain ⟨hnd, hlt, hav, hct, hden, hpt, hcp⟩ := h
  have hn : ∀ i x, termCell v.en.t.scope i = some x → termCell w.en.t.scope i = some x := hext.cells
  exact ⟨hnd, fun p hp => Nat.lt_of_lt_of_le (hlt p hp) hext.nextLe, fun i => avoids_vext hext (hav i),
    fun c hc => cfootprint_of_vext (hct c (cTermNames_of_denotes hn hc hden)) hext,
    ExprDenotes.mono_nodes hn hden, ExprProjTeleOK.mono_nodes hn hpt, hcp.mono hn⟩

/-! ### Weakening a reading by one placeholder -/

private theorem exprDenotes_raw {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ}
    {pre : Metalean.Checker.Value.punitEnv.as ⟶ E.as} {B : BindingTable E pre}
    {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ}
    {ps : List U32} {hnd : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : U32 → Option (Var n)} {e : U32} {t : Expr ζ ps.length n}
    (h : ExprDenotes E K B nodes levels ps hnd Ξ φ e t) : ∃ r, RawTermDenotes nodes e r := by
  induction h with
  | bound _ hc => exact ⟨_, .bound hc⟩
  | free hc _ => exact ⟨_, .free hc⟩
  | sort hc _ => exact ⟨_, .sort hc⟩
  | const hc _ _ _ _ => exact ⟨_, .const hc⟩
  | app hc _ _ ih1 ih2 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; exact ⟨_, .app hc h1 h2⟩
  | lam hc _ _ ih1 ih2 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; exact ⟨_, .lam hc h1 h2⟩
  | pi hc _ _ ih1 ih2 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; exact ⟨_, .pi hc h1 h2⟩
  | letE hc _ _ _ ih1 ih2 ih3 =>
    obtain ⟨r1, h1⟩ := ih1; obtain ⟨r2, h2⟩ := ih2; obtain ⟨r3, h3⟩ := ih3
    exact ⟨_, .letE hc h1 h2 h3⟩
  | natLit hc _ => exact ⟨_, .natLit hc⟩
  | strLit hc _ => exact ⟨_, .strLit hc⟩
  | proj hc _ _ _ _ _ _ _ _ _ _ ih => obtain ⟨r, hr⟩ := ih; exact ⟨_, .proj hc hr⟩

/-- A handle that avoids every bound index from `k` on decodes with loose indices below `k`. -/
private theorem maxBound_le_of_avoids {W : Layered.Nbe.World} {nodes : Nat → Option expr_ast.Node}
    (hW : ∀ e, W.node e = nodes e.val) {e : U32} {r : RawTerm} (hr : RawTermDenotes nodes e r) :
    ∀ k, (∀ i, k ≤ i → Avoids W e i) → r.maxBound ≤ k := by
  induction hr with
  | @bound e idx hc =>
    intro k hk
    simp only [RawTerm.maxBound]
    by_contra hlt
    have h := hk idx.val (by omega)
    cases h <;> simp_all
  | free _ | sort _ | const _ | natLit _ | strLit _ => intro k _; simp [RawTerm.maxBound]
  | @app e f a rf ra hc _ _ ih1 ih2 =>
    intro k hk
    have hav : ∀ i, k ≤ i → Avoids W f i ∧ Avoids W a i := fun i hi => by
      have h := hk i hi; cases h <;> simp_all
    simp only [RawTerm.maxBound]
    exact Nat.max_le.mpr ⟨ih1 k (fun i hi => (hav i hi).1), ih2 k (fun i hi => (hav i hi).2)⟩
  | @lam e t b rt rb hc _ _ ih1 ih2 =>
    intro k hk
    have hav : ∀ i, k ≤ i → Avoids W t i ∧ Avoids W b (i + 1) := fun i hi => by
      have h := hk i hi; cases h <;> simp_all
    have h2 := ih2 (k + 1) fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (hav j (by omega)).2
    simp only [RawTerm.maxBound]
    exact Nat.max_le.mpr ⟨ih1 k (fun i hi => (hav i hi).1), by omega⟩
  | @pi e t b rt rb hc _ _ ih1 ih2 =>
    intro k hk
    have hav : ∀ i, k ≤ i → Avoids W t i ∧ Avoids W b (i + 1) := fun i hi => by
      have h := hk i hi; cases h <;> simp_all
    have h2 := ih2 (k + 1) fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (hav j (by omega)).2
    simp only [RawTerm.maxBound]
    exact Nat.max_le.mpr ⟨ih1 k (fun i hi => (hav i hi).1), by omega⟩
  | @letE e t v b rt rv rb hc _ _ _ ih1 ih2 ih3 =>
    intro k hk
    have hav : ∀ i, k ≤ i → Avoids W t i ∧ Avoids W v i ∧ Avoids W b (i + 1) := fun i hi => by
      have h := hk i hi; cases h <;> simp_all
    have h3 := ih3 (k + 1) fun i hi => by
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      exact (hav j (by omega)).2.2
    simp only [RawTerm.maxBound]
    exact Nat.max_le.mpr ⟨ih1 k (fun i hi => (hav i hi).1),
      Nat.max_le.mpr ⟨ih2 k (fun i hi => (hav i hi).2.1), by omega⟩⟩
  | @proj e nm idx s rs hc _ ih =>
    intro k hk
    have hav : ∀ i, k ≤ i → Avoids W s i := fun i hi => by
      have h := hk i hi; cases h <;> simp_all
    simp only [RawTerm.maxBound]
    exact ih k hav

private theorem localTeleOfCtx_letSubst {ζ : Sigs} {ℓ : Nat} :
    ∀ {k : Nat} (Γ : Metalean.Ctx ζ ℓ 0 k), (localTeleOfCtx Γ).letSubst = Subst.id
  | 0, .nil => funext fun v => v.elim0
  | _ + 1, .snoc Γ _ => by
    simp only [localTeleOfCtx, LocalTele.letSubst, localTeleOfCtx_letSubst Γ, Subst.lift_id]

private theorem localTeleOfCtx_toCtx {ζ : Sigs} {ℓ : Nat} :
    ∀ {k : Nat} (Γ : Metalean.Ctx ζ ℓ 0 k), (localTeleOfCtx Γ).toCtx = Γ
  | 0, .nil => rfl
  | _ + 1, .snoc Γ _ => by
    simp only [localTeleOfCtx, LocalTele.toCtx, localTeleOfCtx_letSubst, Expr.subst_id, localTeleOfCtx_toCtx Γ]

private theorem placeholderMap_append {p : U32} :
    ∀ {ps : List U32} {q : U32} {v : Var ps.length}, placeholderMap ps q = some v →
      placeholderMap (ps ++ [p]) q = some ⟨v.val, by simp⟩
  | [], _, _, h => by simp [placeholderMap] at h
  | a :: ps, q, v, h => by
    change placeholderMap (a :: (ps ++ [p])) q = _
    unfold placeholderMap at h ⊢
    by_cases hq : q = a
    · subst hq
      simp only [↓reduceIte, Option.some.injEq] at h ⊢
      subst h; rfl
    · simp only [hq, ↓reduceIte] at h ⊢
      obtain ⟨w, hw, rfl⟩ := Option.map_eq_some_iff.mp h
      rw [placeholderMap_append hw]; rfl

private theorem rename_succ_heq {ζ : Sigs} {ℓ n m : Nat} (hm : n + 1 = m) (e : Expr ζ ℓ n) :
    HEq (e.rename (fun v : Fin n => (⟨v.val, by omega⟩ : Fin m))) e.wk := by
  subst hm
  apply heq_of_eq
  simp only [Expr.wk, Expr.wkFrom]
  congr 1
  funext v
  exact Fin.ext (by simp [Ren.wkFrom, Fin.castSucc])

private theorem snoc_substWF_heq {ζ : Sigs} {ℓ n m : Nat} {E : Env ζ} (hm : n + 1 = m)
    {Γ : Metalean.Ctx ζ ℓ 0 n} {D : Expr ζ ℓ n} {Γ' : Metalean.Ctx ζ ℓ 0 m}
    (hΓ' : HEq Γ' (Γ.snoc D)) (hok : E[Γ] ⊢ ok) :
    E[Γ'] ⊢ (fun v : Fin n => (Expr.var ⟨v.val, by omega⟩ : Expr ζ ℓ m)) ⊣ Γ := by
  subst hm
  obtain rfl := eq_of_heq hΓ'
  convert SubstWF.wk D hok using 1
  funext v
  simp [Subst.wk]; rfl

private theorem snoc_typing_heq {ζ : Sigs} {ℓ n m : Nat} {E : Env ζ} (hm : n + 1 = m)
    {Γ : Metalean.Ctx ζ ℓ 0 n} {D e T : Expr ζ ℓ n} {Γ' : Metalean.Ctx ζ ℓ 0 m} {e' T' : Expr ζ ℓ m}
    (hΓ' : HEq Γ' (Γ.snoc D)) (he' : HEq e' e.wk) (hT' : HEq T' T.wk) (h : E[Γ] ⊢ e : T) :
    E[Γ'] ⊢ e' : T' := by
  subst hm
  obtain rfl := eq_of_heq hΓ'
  obtain rfl := eq_of_heq he'
  obtain rfl := eq_of_heq hT'
  exact Defeq.wk D h

private theorem rename_closedTyped_vclosedProj
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {n₂ m₂ : Nat} {Ξ₂ : LocalTele L.ζ 0 n₂ m₂} {φ₂ : U32 → Option (Var n₂)}
    {e : U32} {E₀ T : Expr L.ζ 0 0} {r : RawTerm}
    (hd₀ : ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil .nil (fun _ => none) e E₀)
    (hp₀ : ExprProjTeleOK L.E L.B nodes e E₀)
    (ht₀ : L.E[.nil] ⊢ E₀ : T)
    (hr : RawTermDenotes nodes e r) :
    ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil Ξ₂ φ₂ e (E₀.rename (Fin.elim0 : Ren 0 n₂)) ∧
    ExprProjTeleOK L.E L.B nodes e (E₀.rename (Fin.elim0 : Ren 0 n₂)) := by
  have hmb₀ : r.maxBound ≤ 0 := Layered.Check.exprDenotes_maxBound_le hd₀ hr
  have he : (Fin.elim0 : Subst L.ζ 0 0 0) = Subst.id := funext fun (v : Fin 0) => v.elim0
  exact Layered.Check.exprDenotes_rename_ctx hd₀ hp₀ Ξ₂ φ₂ (Fin.elim0 : Ren 0 n₂) Fin.elim0 0 r hr hmb₀
    (Nat.zero_le _) (Nat.zero_le _)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ hv => by cases hv)
    (fun (v : Fin 0) => v.elim0)
    (fun (v : Fin 0) => v.elim0)
    .nil
    ⟨T, by simpa [LocalTele.toCtx, LocalTele.letSubst, he, Expr.subst_id] using ht₀⟩

private theorem exprDenotes_rename_vclosedProj
    {L : LogicalWorld} {nodes : Nat → Option expr_ast.Node}
    {psL : List U32} {hndL : psL.Nodup}
    {n₁ m₁ : Nat} {Ξ₁ : LocalTele L.ζ psL.length n₁ m₁} {φ₁ : U32 → Option (Var n₁)}
    {e : U32} {E_e : Expr L.ζ psL.length n₁}
    (hden : ExprDenotes L.E .all L.B nodes L.srcLevels psL hndL Ξ₁ φ₁ e E_e) :
    ∀ (hpsL : psL = List.nil) {n₂ m₂ : Nat} {Ξ₂ : LocalTele L.ζ 0 n₂ m₂} {φ₂ : U32 → Option (Var n₂)}
      {ρ : Ren n₁ n₂} {d : Nat} {r : RawTerm},
      ExprProjTeleOK L.E L.B nodes e E_e →
      VClosedProj L nodes e (hpsL ▸ E_e) →
      RawTermDenotes nodes e r → r.maxBound ≤ d → (hd₁ : d ≤ n₁) → (hd₂ : d ≤ n₂) →
      (∀ i (hi : i < d), ρ ⟨n₁ - 1 - i, by omega⟩ = ⟨n₂ - 1 - i, by omega⟩) →
      (∀ fv v, φ₁ fv = some v → φ₂ fv = some (ρ v)) →
      ExprDenotes L.E .all L.B nodes L.srcLevels List.nil List.nodup_nil Ξ₂ φ₂ e ((hpsL ▸ E_e).rename ρ) ∧
      ExprProjTeleOK L.E L.B nodes e ((hpsL ▸ E_e).rename ρ) := by
  induction hden with
  | bound hlt hc =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ hr hmb hd₁ hd₂ hρb _
    cases hr with
    | bound hc' =>
      rw [hc] at hc'; cases hc'
      simp only [RawTerm.maxBound] at hmb
      simp only [Expr.rename, hρb _ hmb]
      exact ⟨.bound (by omega) hc, .bound hc⟩
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | free hc hv =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ hφ
    exact ⟨.free hc (hφ _ _ hv), .free hc⟩
  | sort hc hl =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    exact ⟨.sort hc hl, .sort hc⟩
  | const hc hres hco hl hd =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.const hc hres hco hl hd, .const hc⟩
  | natLit hc hl =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.natLit hc hl, .natLit hc⟩
  | strLit hc hl =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ _ _ _ _ _ _ _
    rw [Expr.wkClosed_rename]
    exact ⟨.strLit hc hl, .strLit hc⟩
  | @app n₁ _ _ _ _ _ _ _ _ hc _ _ ih1 ih2 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    cases hcp with
    | closedTyped hE hd₀ hp₀ ht₀ =>
      rw [hE, Expr.rename_rename]
      have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
        funext fun (v : Fin 0) => v.elim0
      rw [hEq]
      exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
    | app hc' hcf hca =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | app hc3 pf pa =>
        rw [hc] at hc3; cases hc3
        cases hr with
        | app hc'' rf ra =>
          rw [hc] at hc''; cases hc''
          simp only [RawTerm.maxBound, Nat.max_le] at hmb
          obtain ⟨df, pf'⟩ := ih1 rfl pf hcf rf hmb.1 hd₁ hd₂ hρb hφ
          obtain ⟨da, pa'⟩ := ih2 rfl pa hca ra hmb.2 hd₁ hd₂ hρb hφ
          exact ⟨.app hc df da, .app hc pf' pa'⟩
        | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | @lam n₁ _ _ φ₁ _ _ _ _ _ hc _ _ ih1 ih2 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    cases hcp with
    | closedTyped hE hd₀ hp₀ ht₀ =>
      rw [hE, Expr.rename_rename]
      have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
        funext fun (v : Fin 0) => v.elim0
      rw [hEq]
      exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
    | lam hc' hcd hcb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | lam hc3 pt pb =>
        rw [hc] at hc3; cases hc3
        cases hr with
        | lam hc'' rt rb =>
          rw [hc] at hc''; cases hc''
          simp only [RawTerm.maxBound, Nat.max_le] at hmb
          obtain ⟨dt, pt'⟩ := ih1 rfl pt hcd rt hmb.1 hd₁ hd₂ hρb hφ
          have hρb' : ∀ i (hi : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
            intro i hi
            cases i with
            | zero => simp [Ren.lift, Fin.last]
            | succ j =>
              have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                  Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, Ren.lift_castSucc, hρb j (by omega)]
              exact Fin.ext (by dsimp; omega)
          have hφ' : ∀ fv u0, liftFree φ₁ fv = some u0 → liftFree φ₂ fv = some (ρ.lift u0) := by
            intro fv u0 hu0
            simp only [liftFree, Option.map_eq_some_iff] at hu0 ⊢
            obtain ⟨v₀, hv₀, rfl⟩ := hu0
            exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
          obtain ⟨db, pb'⟩ := ih2 rfl (Ξ₂ := Ξ₂.snocVar _) pb hcb rb (by omega) (by omega) (by omega) hρb' hφ'
          exact ⟨.lam hc dt db, .lam hc pt' pb'⟩
        | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | @pi n₁ _ _ φ₁ _ _ _ _ _ hc _ _ ih1 ih2 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    cases hcp with
    | closedTyped hE hd₀ hp₀ ht₀ =>
      rw [hE, Expr.rename_rename]
      have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
        funext fun (v : Fin 0) => v.elim0
      rw [hEq]
      exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
    | pi hc' hcd hcb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | pi hc3 pt pb =>
        rw [hc] at hc3; cases hc3
        cases hr with
        | pi hc'' rt rb =>
          rw [hc] at hc''; cases hc''
          simp only [RawTerm.maxBound, Nat.max_le] at hmb
          obtain ⟨dt, pt'⟩ := ih1 rfl pt hcd rt hmb.1 hd₁ hd₂ hρb hφ
          have hρb' : ∀ i (hi : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
            intro i hi
            cases i with
            | zero => simp [Ren.lift, Fin.last]
            | succ j =>
              have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                  Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, Ren.lift_castSucc, hρb j (by omega)]
              exact Fin.ext (by dsimp; omega)
          have hφ' : ∀ fv u0, liftFree φ₁ fv = some u0 → liftFree φ₂ fv = some (ρ.lift u0) := by
            intro fv u0 hu0
            simp only [liftFree, Option.map_eq_some_iff] at hu0 ⊢
            obtain ⟨v₀, hv₀, rfl⟩ := hu0
            exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
          obtain ⟨db, pb'⟩ := ih2 rfl (Ξ₂ := Ξ₂.snocVar _) pb hcb rb (by omega) (by omega) (by omega) hρb' hφ'
          exact ⟨.pi hc dt db, .pi hc pt' pb'⟩
        | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | @letE n₁ _ _ φ₁ _ _ _ _ _ _ _ hc _ _ _ ih1 ih2 ih3 =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r hpt hcp hr hmb hd₁ hd₂ hρb hφ
    cases hcp with
    | closedTyped hE hd₀ hp₀ ht₀ =>
      rw [hE, Expr.rename_rename]
      have hEq : ρ.comp (Fin.elim0 : Ren 0 n₁) = (Fin.elim0 : Ren 0 n₂) :=
        funext fun (v : Fin 0) => v.elim0
      rw [hEq]
      exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
    | letE hc' hct hcv hcb =>
      rw [hc] at hc'; cases hc'
      cases hpt with
      | letE hc3 pt pv pb =>
        rw [hc] at hc3; cases hc3
        cases hr with
        | letE hc'' rt rv rb =>
          rw [hc] at hc''; cases hc''
          simp only [RawTerm.maxBound, Nat.max_le] at hmb
          obtain ⟨dt, pt'⟩ := ih1 rfl pt hct rt hmb.1 hd₁ hd₂ hρb hφ
          obtain ⟨dv, pv'⟩ := ih2 rfl pv hcv rv hmb.2.1 hd₁ hd₂ hρb hφ
          have hρb' : ∀ i (hi : i < d + 1), ρ.lift ⟨n₁ + 1 - 1 - i, by omega⟩ = ⟨n₂ + 1 - 1 - i, by omega⟩ := by
            intro i hi
            cases i with
            | zero => simp [Ren.lift, Fin.last]
            | succ j =>
              have h1 : (⟨n₁ + 1 - 1 - (j + 1), by omega⟩ : Var (n₁ + 1)) =
                  Fin.castSucc ⟨n₁ - 1 - j, by omega⟩ := Fin.ext (by dsimp; omega)
              rw [h1, Ren.lift_castSucc, hρb j (by omega)]
              exact Fin.ext (by dsimp; omega)
          have hφ' : ∀ fv u0, liftFree φ₁ fv = some u0 → liftFree φ₂ fv = some (ρ.lift u0) := by
            intro fv u0 hu0
            simp only [liftFree, Option.map_eq_some_iff] at hu0 ⊢
            obtain ⟨v₀, hv₀, rfl⟩ := hu0
            exact ⟨ρ v₀, hφ fv v₀ hv₀, (Ren.lift_castSucc ρ v₀).symm⟩
          obtain ⟨db, pb'⟩ := ih3 rfl (Ξ₂ := Ξ₂.snocLet _ _) pb hcb rb (by omega) (by omega) (by omega) hρb' hφ'
          exact ⟨.letE hc dt dv db, .letE hc pt' pv' pb'⟩
        | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
      | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *
  | proj hc _ _ _ _ _ _ _ _ _ _ _ =>
    intro hpsL; subst hpsL
    intro n₂ m₂ Ξ₂ φ₂ ρ d r _ hcp hr _ _ _ _ _
    cases hcp with
    | closedTyped hE hd₀ hp₀ ht₀ =>
      rw [hE, Expr.rename_rename]
      have hEq : ρ.comp (Fin.elim0 : Ren 0 _) = (Fin.elim0 : Ren 0 n₂) :=
        funext fun (v : Fin 0) => v.elim0
      rw [hEq]
      exact rename_closedTyped_vclosedProj hd₀ hp₀ ht₀ hr
    | _ => simp only [hc, Option.some.injEq, reduceCtorEq] at *

private theorem VRead.wk_heq {L : LogicalWorld} {v : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p : U32}
    {D : Expr L.ζ 0 ps.length} {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v g K₀ ps Γ e E_e) (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (_hok : L.E[(localTeleOfCtx Γ).toCtx] ⊢ ok)
    {Γ' : Metalean.Ctx L.ζ 0 0 (ps ++ [p]).length} {E' : Expr L.ζ 0 (ps ++ [p]).length}
    (_hΓ' : HEq Γ' (Γ.snoc D)) (hE' : HEq E' E_e.wk) :
    VRead L v g K₀ (ps ++ [p]) Γ' e E' := by
  obtain ⟨hnd, hlt, hav, hct, hden, hpt, hcp⟩ := h
  obtain ⟨r, hr⟩ := exprDenotes_raw hden
  have hmb : r.maxBound ≤ 0 :=
    maxBound_le_of_avoids (W := natFreeWorld v.en.t v.en.env v.en.known) (fun _ => rfl) hr 0 (fun i _ => hav i)
  have hm : ps.length + 1 = (ps ++ [p]).length := by simp
  obtain rfl : E' = E_e.rename (fun v => ⟨v.val, by omega⟩) :=
    eq_of_heq (hE'.trans (rename_succ_heq hm E_e).symm)
  refine ⟨?_, fun q hq => ?_, hav, hct, ?_⟩
  · simp only [List.nodup_append, hnd, List.nodup_singleton, true_and]
    simp only [List.mem_singleton]
    exact fun a ha b hb => hb ▸ fun h => hfresh (h ▸ ha)
  · simp only [List.mem_append, List.mem_singleton] at hq
    rcases hq with hq | rfl
    · exact hlt q hq
    · exact hp
  obtain ⟨hden', hpt'⟩ := exprDenotes_rename_vclosedProj hden rfl hpt hcp hr hmb
    (Nat.zero_le _) (Nat.zero_le _)
    (fun _ hi => absurd hi (Nat.not_lt_zero _))
    (fun _ _ hv => placeholderMap_append hv)
  exact ⟨hden', hpt', hcp.rename _⟩

theorem VRead.wk {L : LogicalWorld} {v : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {p : U32}
    {D : Expr L.ζ 0 ps.length} {e : U32} {E_e : Expr L.ζ 0 ps.length}
    (h : VRead L v g K₀ ps Γ e E_e) (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (hok : L.E[(localTeleOfCtx Γ).toCtx] ⊢ ok) :
    VRead L v g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc D) e
      (by simpa [List.length_append] using E_e.wk) :=
  VRead.wk_heq h hfresh hp hok
    (cast_heq _ _)
    (cast_heq _ _)

theorem VTeles.mono {L : LogicalWorld} {v w : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {ctx : List (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.length}
    (h : VTeles L v g K₀ ctx Γ) (hext : VExt v w) :
    VTeles L w g K₀ ctx Γ := by
  induction h with
  | nil => exact .nil
  | snoc _ hp hlt hd ih => exact .snoc ih hp (Nat.lt_of_lt_of_le hlt hext.nextLe) (hd.mono hext)

/-! ### 3. Primitive `Verifier` builder lemmas -/

theorem v_c {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {n i : U32} {h : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ n)
    (hhead : DenotesHead L n 0 h)
    (hcall : native.Verifier.c v n = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Model.Native.w h) := by
  sorry

theorem v_c1 {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {n i : U32} {k : Usize} {h : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ n)
    (hhead : DenotesHead L n k.val h)
    (hcall : native.Verifier.c1 v n k = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Model.Native.w h) := by
  sorry

theorem v_hole {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {D : Expr L.ζ 0 ps.length} {p i : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ q ∈ ps, q.val < v.next.val)
    (hcall : native.Verifier.hole v = Result.ok ((p, i), w)) :
    VState G Δ w ∧ VExt v w ∧ p = v.next ∧ p ∉ ps ∧ p.val < w.next.val ∧
    VRead L w g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc D) i
      (by simpa [List.length_append] using (Expr.var (Fin.last ps.length) : Expr L.ζ 0 (ps.length + 1))) := by
  sorry

theorem v_lit {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {k i : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.lit v k = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (P.L k.val) := by
  sorry

theorem v_prop {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.prop v = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i Model.Native.prop := by
  sorry

theorem v_app {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f i : U32} {args : Slice U32} {fE : Expr L.ζ 0 ps.length} {argsE : List (Expr L.ζ 0 ps.length)}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hf : VRead L v g K₀ ps Γ f fE)
    (hargs : List.Forall₂ (VRead L v g K₀ ps Γ) args.val argsE)
    (hcall : native.Verifier.app v f args = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Model.Native.ap fE argsE) := by
  sorry

theorem v_app2 {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {f a b i : U32} {fE : Expr L.ζ 0 0} {aE bE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ f)
    (hhead : DenotesHead L f 0 fE)
    (ha : VRead L v g K₀ ps Γ a aE) (hb : VRead L v g K₀ ps Γ b bE)
    (hcall : native.Verifier.app2 v f a b = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Model.Native.ap₂ (Model.Native.w fE) aE bE) := by
  sorry

theorem v_nat {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.impl.nat v = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i P.N := by
  sorry

theorem v_zero {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.impl.zero v = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i P.Z := by
  sorry

theorem v_succ {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {a i : U32} {aE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (ha : VRead L v g K₀ ps Γ a aE)
    (hcall : native.Verifier.impl.succ v a = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (P.S aE) := by
  sorry

theorem v_bool_type {v : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)} {b : U32}
    (hW : VWorld v g K₀ L P Bl)
    (hcall : native.Verifier.bool_type v = Result.ok (some b)) :
    ∃ (B : Bools L.E) (ff tt : U32),
      Bl = some B ∧ v.boolean = some (b, ff, tt) ∧ BoolsMatch v g K₀ L b ff tt B := by
  sorry

theorem v_bool_lit {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {bit : Bool} {i : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.bool_lit v bit = Result.ok (some i, w)) :
    ∃ B : Bools L.E, Bl = some B ∧
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (B.BL bit) := by
  sorry

theorem v_bool_arrow2 {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length} {i : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val)
    (hcall : native.Verifier.bool_arrow2 v = Result.ok (some i, w)) :
    ∃ B : Bools L.E, Bl = some B ∧
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (BitsHeads.boolArrow2 B) := by
  sorry

theorem v_arrow {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {dom body i : U32} {dE bE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hd : VRead L v g K₀ ps Γ dom dE) (hb : VRead L v g K₀ ps Γ body bE)
    (hcall : native.Verifier.arrow v dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Model.Native.arrow dE bE) := by
  sorry

theorem v_konst {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {dom body i : U32} {dE bE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hd : VRead L v g K₀ ps Γ dom dE) (hb : VRead L v g K₀ ps Γ body bE)
    (hcall : native.Verifier.konst v dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Model.Native.konst dE bE) := by
  sorry

theorem v_pi {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p dom body i : U32} {dE : Expr L.ζ 0 ps.length} {bE : Expr L.ζ 0 (ps.length + 1)}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (hd : VRead L v g K₀ ps Γ dom dE)
    (hb : VRead L v g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc dE) body
      (by simpa [List.length_append] using bE))
    (hcall : native.Verifier.pi v p dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (.forallE dE bE) := by
  sorry

theorem v_lam {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p dom body i : U32} {dE : Expr L.ζ 0 ps.length} {bE : Expr L.ζ 0 (ps.length + 1)}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfresh : p ∉ ps) (hp : p.val < v.next.val)
    (hd : VRead L v g K₀ ps Γ dom dE)
    (hb : VRead L v g K₀ (ps ++ [p]) (by simpa [List.length_append] using Γ.snoc dE) body
      (by simpa [List.length_append] using bE))
    (hcall : native.Verifier.lam v p dom body = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (.lam dE bE) := by
  sorry

/-! ### 4. Master `Verifier.holds` → `Model.Native.ClosedCheck` bridge -/

/-- `holds_loop` abstracts every placeholder in `ctx` from right to left, producing closed
handles `(pi, l, r)` that denote `(Γ.pi T, Γ.lam lhsE, Γ.lam rhsE)` in `L` under `List.nil`. -/
theorem holds_loop_denotes {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.val.length}
    {ty lhs rhs pi l r : U32} {T lhsE rhsE : Expr L.ζ 0 ctx.val.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (htele : VTeles L v g K₀ ctx.val Γ)
    (hty : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) ty (by simpa using T))
    (hlhs : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) lhs (by simpa using lhsE))
    (hrhs : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) rhs (by simpa using rhsE))
    (hcall : native.Verifier.holds_loop ctx v ty lhs rhs (Slice.len ctx) = Result.ok (w, pi, l, r)) :
    VState G Δ w ∧ VExt v w ∧
    VRead L w g K₀ List.nil .nil pi (Γ.pi T) ∧
    VRead L w g K₀ List.nil .nil l (Γ.lam lhsE) ∧
    VRead L w g K₀ List.nil .nil r (Γ.lam rhsE) := by
  sorry

/-- Master schema bridge (`Verifier.holds` → `Model.Native.ClosedCheck`): combines
`holds_loop_denotes`, `nbe.Engine.check_decl_type` / `check_decl_value` / `eval_term` /
`types_agree` (over `natFreeWorld`), and `DerivesSound` (`schemaCert_at_readings`) to produce
`ClosedCheck L.E Γ T lhsE rhsE` while preserving `VState` and `VExt`. -/
theorem holds_closedCheck {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.val.length}
    {ty lhs rhs : U32} {T lhsE rhsE : Expr L.ζ 0 ctx.val.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (htele : VTeles L v g K₀ ctx.val Γ)
    (hty : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) ty (by simpa using T))
    (hlhs : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) lhs (by simpa using lhsE))
    (hrhs : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) rhs (by simpa using rhsE))
    (hcall : native.Verifier.holds v ctx ty lhs rhs = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ ClosedCheck L.E Γ T lhsE rhsE := by
  sorry

/-- A successful `Verifier.holds` on an expression built by `Verifier.c v c` and `Verifier.app`
checks `Const c []` at 0 universe arguments in `natFreeWorld`, establishing `∃ hC, DenotesHead L c 0 hC`
without needing an external zero-arity assumption on `c`. -/
theorem holds_const_app_zero_arity {v v1 v2 w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {c pp lhs ty rhs : U32} {args : Slice U32} {ctx : Slice (U32 × U32)}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ c)
    (hc : native.Verifier.c v c = Result.ok (pp, v1))
    (happ : native.Verifier.app v1 pp args = Result.ok (lhs, v2))
    (hhold : native.Verifier.holds v2 ctx ty lhs rhs = Result.ok (some (), w)) :
    ∃ hC : Expr L.ζ 0 0, DenotesHead L c 0 hC := by
  sorry

/-- `Verifier.typed` is `holds ctx ty e e`, yielding reflexive `ClosedCheck L.E Γ T eE eE`. -/
theorem typed_closedCheck {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ctx : Slice (U32 × U32)} {Γ : Metalean.Ctx L.ζ 0 0 ctx.val.length}
    {ty e : U32} {T eE : Expr L.ζ 0 ctx.val.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (htele : VTeles L v g K₀ ctx.val Γ)
    (hty : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) ty (by simpa using T))
    (he : VRead L v g K₀ (ctx.val.map Prod.fst) (by simpa using Γ) e (by simpa using eE))
    (hcall : native.Verifier.typed v ctx ty e = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ ClosedCheck L.E Γ T eE eE := by
  exact holds_closedCheck hst hW htele hty he he (by simpa [native.Verifier.typed] using hcall)

/-- `Verifier.congruence f ty` checks `∀ a b : Nat, f a b : ty` (i.e. reflexive `ClosedCheck`
over `tele2 P.N P.N`). -/
theorem congruence_closedCheck {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f ty : U32} {fE tyE : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootF : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ f)
    (hheadF : DenotesHead L f 0 fE)
    (hty : VRead L v g K₀ List.nil .nil ty tyE)
    (hcall : native.Verifier.congruence v f ty = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele2 P.N P.N) (Model.Native.w tyE)
        (ap₂ (Model.Native.w fE) (Model.Native.v 0) (Model.Native.v 1))
        (ap₂ (Model.Native.w fE) (Model.Native.v 0) (Model.Native.v 1)) := by
  sorry

end Layered.Stateful.Native
