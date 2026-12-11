import Layered.Check.GenerateInnerOk

/-!
# Rows written in order, and the store across the inductive metadata

Facts about row functions updated along a list of declarations, and the transport of a fresh checking store's invariant across `install_inductive_metadata`, which replaces the formers' rows by their metadata rows.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

theorem foldl_update_mem_or {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32) (d : env.Decl),
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = some d →
      (∃ x ∈ xs, key x = n ∧ d = val x) ∨ (base n = some d ∧ ∀ x ∈ xs, key x ≠ n)
  | [], base, n, d, h => .inr ⟨h, fun _ hm => nomatch hm⟩
  | x :: xs, base, n, d, h => by
    rcases foldl_update_mem_or key val xs (Function.update base (key x) (some (val x))) n d h with
      ⟨y, hy, hkn, hdv⟩ | ⟨hb, hne⟩
    · exact .inl ⟨y, List.mem_cons_of_mem _ hy, hkn, hdv⟩
    · by_cases hxn : key x = n
      · rw [hxn, Function.update_self] at hb
        exact .inl ⟨x, List.mem_cons_self, hxn, (Option.some.inj hb).symm⟩
      · rw [Function.update_of_ne (Ne.symm hxn)] at hb
        refine .inr ⟨hb, fun y hy => ?_⟩
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hxn
        · exact hne y hy'

theorem foldl_update_mem_index {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32) (d : env.Decl),
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = some d →
      (∃ (j : Nat) (hj : j < xs.length), key (xs[j]'hj) = n ∧ d = val (xs[j]'hj)) ∨
        (base n = some d ∧ ∀ x ∈ xs, key x ≠ n) := by
  intro xs base n d h
  rcases foldl_update_mem_or key val xs base n d h with ⟨x, hx, hkn, hdv⟩ | hbase
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    exact .inl ⟨j, hj, hkn, hdv⟩
  · exact .inr hbase

theorem foldl_update_eq_of_forall_ne {α : Type} (key : α → U32) (val : α → env.Decl) :
    ∀ (xs : List α) (base : U32 → Option env.Decl) (n : U32),
      (∀ x ∈ xs, key x ≠ n) →
      xs.foldl (fun (r : U32 → Option env.Decl) (x : α) => Function.update r (key x) (some (val x))) base n = base n
  | [], _, _, _ => rfl
  | x :: xs, base, n, hne => by
    rw [List.foldl_cons, foldl_update_eq_of_forall_ne key val xs _ n (fun y hy => hne y (List.mem_cons_of_mem _ hy))]
    exact Function.update_of_ne (Ne.symm (hne x List.mem_cons_self)) _ _

/-- A `foldl` of updates with distinct names holds each written row at its name. -/
theorem foldl_update_nodup_get {r : U32 → Option env.Decl} :
    ∀ (ds : List env.Decl), (ds.map (·.name)).Nodup → ∀ d ∈ ds,
      ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) r d.name =
        some d := by
  intro ds hnd d hd
  induction ds generalizing r with
  | nil => cases hd
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons] at hnd
    rcases List.mem_cons.mp hd with rfl | hd
    · rw [List.foldl_cons, foldl_update_eq_of_forall_ne (·.name) (fun x => x) xs _ d.name
        (fun y hy he => hnd.1 (he ▸ List.mem_map_of_mem hy))]
      simp
    · exact ih hnd.2 hd


/-- Transports `∀ W', NativeOK W' ⟨checks, out4.env⟩ → StoreInv W' Ghost.init checks out4.env` across `install_inductive_metadata`
(`dsMeta` replacing the `IndRow` rows `ds`) to the same guard at `out`'s environment.
Any entry in `checks.heads` must have class `.Opaque` (by universal quantification over `W'`),
which is disjoint from `.Inductive`, `.Constructor`, and `.Recursor`, so `out.env` preserves both
`contains_decl` and `View.class` on every cached head. -/
theorem storeInv_of_meta_replace
    {out4 out : parse.Input} {rows : U32 → Option env.Decl}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {ils : alloc.vec.Vec U32} {decls : alloc.vec.Vec env.Decl}
    {ds dsMeta : List env.Decl} {i0 : inductive.Ind} {names : alloc.vec.Vec U32}
    {recursive reflexive : Bool} {res : U32} {checks : nbe.Store}
    (hst4 : ∀ W', NativeOK W' ⟨checks, out4.env⟩ → StoreInv W' Ghost.init checks out4.env)
    (hds : List.Forall₂ (IndRow i0.params recursive (alloc.vec.Vec.deref names) res) (inds.val.zip ils.val) ds)
    (hMetaRows : List.Forall₂ (MetaRow recursive reflexive 0#usize res) (inds.val.zip ils.val) dsMeta)
    (hDeclRec : ∀ d ∈ decls.val, ∃ np ni nm nmin rules k ind, d.kind = .Recursor np ni nm nmin rules k ind)
    (hE4 : EnvOK out4.t out4.env synthetic.Context.LIVE
      (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
            Function.update r c.d.name (some (ctorRow i0.params c)))
          (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))
    (hEOut : EnvOK out.t out.env synthetic.Context.LIVE
      (dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
        (decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d))
          (ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
              Function.update r c.d.name (some (ctorRow i0.params c)))
            (ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows))))) :
    ∀ W', NativeOK W' ⟨checks, out.env⟩ → StoreInv W' Ghost.init checks out.env := by
  intro W' hn
  let rows1 := ds.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows
  let rows2 := ctors.val.foldl (fun (r : U32 → Option env.Decl) (c : inductive.Ctor) =>
    Function.update r c.d.name (some (ctorRow i0.params c))) rows1
  let rows4 := decls.val.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows2
  let rowsFinal := dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4
  have hn4 : NativeOK W' ⟨checks, out4.env⟩ := fun n y hm => hn n y hm
  have hbase := hst4 W' hn4
  refine hbase.transport hbase.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h)
    hbase.cache.scopes hbase.scopesValid hbase.scopesBound hbase.lastScopeValid (hnat := hbase.native)
    (hheadsEnv := fun hh => ?_)
  intro k v n ls hpack hhas
  obtain ⟨c, hslot, hcls4, hcont4⟩ := hh k v n ls hpack hhas
  have hcOp : c = .Opaque := by
    let dDef : DeclInfo := ⟨[], 0#u32, .Definition 0#u32 .Opaque, false, false⟩
    let dRec : DeclInfo :=
      ⟨[], 0#u32, .Recursor 0#usize 0#usize 0#usize 0#usize (alloc.vec.Vec.new _) false 0#u32, false, false⟩
    let Wdef : Nbe.World := { W' with decl := fun _ => some dDef }
    let Wrec : Nbe.World := { W' with decl := fun _ => some dRec }
    have h1 := (hst4 Wdef hn4).valsClass v _ _ n ls c hslot rfl
    have h2 := (hst4 Wrec hn4).valsClass v _ _ n ls c hslot rfl
    have hc1 : Wdef.cls n = .Definition := rfl
    have hc2 : Wrec.cls n = .Recursor := rfl
    rcases h1 with h1 | h1
    · rcases h2 with h2 | h2
      · rw [hc1] at h1; rw [hc2] at h2; rw [h1] at h2; cases h2
      · exact h2
    · exact h1
  subst hcOp
  have ⟨d4, hr4⟩ : ∃ d4, rows4 n = some d4 := by
    have hsome : (rows4 n).isSome = true := (contains_decl_rows hE4.table hcont4).mp rfl
    cases hr : rows4 n with
    | none => rw [hr] at hsome; simp at hsome
    | some d4 => exact ⟨d4, rfl⟩
  have hCls4Eq : classOf ((rows4 n).map declInfo) = .Opaque := by
    let vw0 : nbe.View :=
      ⟨out4.t, checks, alloc.vec.Vec.deref (alloc.vec.Vec.new _),
        alloc.vec.Vec.deref (alloc.vec.Vec.new _), alloc.vec.Vec.deref (alloc.vec.Vec.new _),
        out4.env, checks.verdict_known⟩
    exact (view_class_rows_env hE4.table (vw := vw0) rfl (hcls4 vw0 rfl rfl)).symm
  have hNotMeta : ∀ dm ∈ dsMeta, dm.name ≠ n := by
    intro dm hdm heq
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hdm
    have hlenM : dsMeta.length = (inds.val.zip ils.val).length := hMetaRows.length_eq.symm
    have hlenD : ds.length = (inds.val.zip ils.val).length := hds.length_eq.symm
    have hmr := hMetaRows.get (i := j) (by omega) hj
    have hir := hds.get (i := j) (by omega) (by omega)
    simp only [List.get_eq_getElem] at hmr hir
    obtain ⟨_, hdmEq⟩ := hmr
    obtain ⟨_, _, _, hdEq⟩ := hir
    have hdName : (ds[j]'(by omega)).name = n := by
      rw [hdEq]; simp only; rw [← heq, hdmEq]
    have hdMem : ds[j]'(by omega) ∈ ds := List.getElem_mem (by omega)
    have hClsOp := hCls4Eq
    rw [hr4] at hClsOp
    rcases foldl_update_mem_or (·.name) (fun x => x) decls.val rows2 n d4 hr4 with ⟨dr, hdr, -, rfl⟩ | ⟨hr2, -⟩
    · obtain ⟨_, _, _, _, _, _, _, hdk⟩ := hDeclRec d4 hdr
      simp [classOf, declInfo, hdk] at hClsOp
    · rcases foldl_update_mem_or (·.d.name) (ctorRow i0.params) ctors.val rows1 n d4 hr2 with
        ⟨ct, _, -, rfl⟩ | ⟨hr1, -⟩
      · simp [classOf, declInfo, ctorRow] at hClsOp
      · rcases foldl_update_mem_or (·.name) (fun x => x) ds rows n d4 hr1 with ⟨di, hdi, -, rfl⟩ | ⟨-, hneDs⟩
        · obtain ⟨j', hj', rfl⟩ := List.getElem_of_mem hdi
          have hir' := hds.get (i := j') (by omega) hj'
          simp only [List.get_eq_getElem] at hir'
          obtain ⟨_, _, _, hdiEq⟩ := hir'
          simp [classOf, declInfo, hdiEq] at hClsOp
        · exact hneDs _ hdMem hdName
  have hrFin : rowsFinal n = some d4 := by
    change dsMeta.foldl (fun (r : U32 → Option env.Decl) (d : env.Decl) => Function.update r d.name (some d)) rows4 n = some d4
    rw [foldl_update_eq_of_forall_ne (·.name) (fun x => x) dsMeta rows4 n hNotMeta, hr4]
  refine ⟨.Opaque, hslot, ?_, ?_⟩
  · intro vw hvw _
    obtain ⟨c', hc'⟩ := view_class_total hEOut (vw := vw) hvw n
    have hcEq := view_class_rows_env hEOut.table hvw hc'
    change c' = classOf ((rowsFinal n).map declInfo) at hcEq
    rw [hrFin] at hcEq
    rw [hr4] at hCls4Eq
    rw [hcEq, hCls4Eq] at hc'
    exact hc'
  · obtain ⟨b, hb⟩ := contains_decl_total hEOut.table n
    have hiff := contains_decl_rows hEOut.table hb
    change b = true ↔ (rowsFinal n).isSome at hiff
    rw [hrFin] at hiff
    have hbt : b = true := by simpa using hiff
    rwa [hbt] at hb

end Layered.Check
