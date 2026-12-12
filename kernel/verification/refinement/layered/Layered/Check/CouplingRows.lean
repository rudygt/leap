import Layered.Check.M1Coupling

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (arenaCell arenaLen)
open Metalean Layered.Terms Layered.Nbe Layered.Nbe.Physical Layered.Nbe.Sound

namespace Layered.Check

/-- The native operation at an existing name index is preserved by name-arena growth. -/
theorem staticWorld_natOp_back_of_lt {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {kn kn' : nbe.Known} {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows)
    (hxNm : ArenaExtends ev.names ev'.names) (m : U32) (op : native.Op)
    (hmLt : m.val < arenaLen ev.names)
    (hnop : (staticWorld t' ev' ctx' kn').natOp m = some op) :
    (staticWorld t ev ctx kn).natOp m = some op := by
  obtain ⟨s0, hs0⟩ := arenaCell_of_lt hE.namesWF hmLt
  have hc0 : arenaCell ev.names (UScalar.cast .Usize m).val = some s0 := by simpa using hs0
  have ha0 : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord
      ev.names (UScalar.cast .Usize m) = Result.ok s0 := index_cell_iff.mpr hc0
  dsimp only [staticWorld] at hnop ⊢
  split at hnop
  · rename_i h1
    have hEqOp : h1.choose = op := Option.some.inj hnop
    obtain ⟨s1, hs1, hnat1⟩ := h1.choose_spec
    obtain ⟨a, ha, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective ha
    obtain ⟨i, hi, hs1⟩ := bind_eq_ok hs1; cases Result.ok_injective hi
    obtain ⟨a1, ha1, hs1⟩ := bind_eq_ok hs1
    have hc1 : arenaCell ev'.names (UScalar.cast .Usize m).val = some a1 := index_cell_iff.mp ha1
    rw [hxNm _ _ hc0] at hc1
    cases hc1
    have hs1' : (do
      let a ← env.Environment.impl.names ev
      let i ← lift (UScalar.cast .Usize m)
      let a1 ← verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index
        alloc.sync.ArcStr.Insts.Leap_kernelStoragePageRecord a i
      Result.ok (alloc.sync.Arc.deref a1)) = Result.ok s1 := by
      rw [env.Environment.impl.names, bind_ok, lift, bind_ok, ha0, bind_ok]; exact hs1
    split
    · rename_i h0
      obtain ⟨s0', hs0', hnat0⟩ := h0.choose_spec
      rw [hs1'] at hs0'
      cases Result.ok_injective hs0'
      rw [hnat1] at hnat0
      rw [← Option.some.inj (Result.ok_injective hnat0), hEqOp]
    · rename_i h0
      exact (h0 ⟨h1.choose, s1, hs1', hnat1⟩).elim
  · cases hnop


/-- The native operation of a declared constant reads its name, which a grown name arena keeps. -/
theorem staticWorld_natOp_back {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {kn kn' : nbe.Known} {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows)
    (hxNm : ArenaExtends ev.names ev'.names) (m : U32) (op : native.Op)
    (hdne : (staticWorld t' ev' ctx' kn').decl m ≠ none)
    (hnop : (staticWorld t' ev' ctx' kn').natOp m = some op) :
    (staticWorld t ev ctx kn).natOp m = some op := by
  rw [staticWorld_decl_eq_rows hE'] at hdne
  cases hr : rows m with
  | none => rw [hr] at hdne; exact (hdne rfl).elim
  | some d =>
    have hmLt : m.val < arenaLen ev.names := hE.rowsNamed m d hr
    exact staticWorld_natOp_back_of_lt hE hE' hxNm m op hmLt hnop

theorem view_class_rows_congr {t t' : term.Terms} {ev ev' : env.Environment} {ctx ctx' : synthetic.Context}
    {rows : U32 → Option env.Decl} (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows) {vw : nbe.View}
    (hvw : vw.env = ev') (n : U32) : nbe.View.class vw n = nbe.View.class { vw with env := ev } n := by
  obtain ⟨c, hc⟩ := view_class_total hE' hvw n
  obtain ⟨c', hc'⟩ := view_class_total hE (vw := { vw with env := ev }) rfl n
  rw [hc, hc', view_class_rows_env hE'.table hvw hc, view_class_rows_env hE.table rfl hc']

theorem contains_decl_rows_congr {ev ev' : env.Environment} {rows : U32 → Option env.Decl} (hr : EnvRows ev rows)
    (hr' : EnvRows ev' rows) (n : U32) : ev'.contains_decl n = ev.contains_decl n := by
  obtain ⟨b, hb⟩ := contains_decl_total hr' n
  obtain ⟨b', hb'⟩ := contains_decl_total hr n
  rw [hb, hb']
  have h1 := contains_decl_rows hr' hb
  have h2 := contains_decl_rows hr hb'
  cases b <;> cases b' <;> simp_all

/-- A store's invariant reads the environment only through its rows. -/
theorem StoreInv.env_congr_rows {W : World} {G : Ghost} {s : nbe.Store} {t t' : term.Terms}
    {ev ev' : env.Environment} {ctx ctx' : synthetic.Context} {rows : U32 → Option env.Decl}
    (h : StoreInv W G s ev) (hE : EnvOK t ev ctx rows) (hE' : EnvOK t' ev' ctx' rows) : StoreInv W G s ev' :=
  h.transport h.clearable (fun _ _ h => h) rfl rfl (fun _ _ h => h) h.cache.scopes h.scopesValid h.scopesBound
    h.lastScopeValid (hnat := h.native) (hheadsEnv := fun hh k v n ls hpack hhas => by
      obtain ⟨c, hslot, hcls, hcont⟩ := hh k v n ls hpack hhas
      refine ⟨c, hslot, fun vw hvw => ?_, by rw [contains_decl_rows_congr hE.table hE'.table]; exact hcont⟩
      rw [view_class_rows_congr hE hE' hvw]
      exact hcls { vw with env := ev } rfl)

/-- A store valid in every world has no positive native verdict. -/
theorem HolderOK.of_storeInv_all {s : nbe.Store} {G : Ghost} {t : term.Terms}
    {ev : env.Environment} (valid : ∀ W reader, StoreInv W G s reader) :
    HolderOK t ev s.verdict_known s.native := by
  let W : World := ⟨fun _ => none, fun _ => none, fun _ => none, fun _ => none,
    s.verdict_known, fun _ => some .Add, fun _ => False⟩
  intro _ _ n member
  exact False.elim ((valid W ev).native n true member rfl .Add rfl)

end Layered.Check
