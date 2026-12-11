import Layered.Session.Core
import Layered.Check.PagesUnpacked

/-!
# The physical core across inspections, view naming and memory calls

These calls write no field the core reads: inspections have no mutable input, the two naming calls return their input on idle views, the flag getter clears one flag, and a memory release rewrites only the store pool and trims pages that an unpacked input does not have.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Layered.Terms Layered.Check

namespace Layered.Session

/-- `take_large_checking_release` returns the release flag and clears it, changing nothing else. -/
theorem take_large_checking_release_eq {inp inp' : parse.Input} {r : Bool}
    (h : parse.Input.take_large_checking_release inp = Result.ok (r, inp')) :
    r = inp.large_checking_release ∧ inp' = { inp with large_checking_release := false } := by
  simp only [parse.Input.take_large_checking_release, core.mem.take,
    core.default.DefaultBool.default, bind_ok] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-- The release loop rewrites only the store pool. -/
theorem release_loop_frame : ∀ (i : parse.Input) (j : Usize) (i' : parse.Input),
    parse.Input.release_checking_memory_loop i j = Result.ok i' → { i' with stores := i.stores } = i := by
  partial_induct parse.Input.release_checking_memory_loop
  intro loop ih i j i' h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    exact congrArg (fun x : parse.Input => { x with stores := i.stores }) (ih _ _ _ h)
  · cases Result.ok_injective h
    rfl

/-- A memory release rewrites at most the store pool of an unpacked input: both refusals return the input, and success trims no page. -/
theorem release_checking_memory_frame (hArc : ArcGetMutLaw) {inp inp' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)} (hu : InputUnpacked inp)
    (h : parse.Input.release_checking_memory inp = Result.ok (r, inp')) : { inp' with stores := inp.stores } = inp := by
  unfold parse.Input.release_checking_memory at h
  obtain ⟨rdy, -, h⟩ := bind_eq_ok h
  cases rdy with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
  | Ok _ =>
    dsimp only at h
    obtain ⟨bj, -, h⟩ := bind_eq_ok h
    split at h
    · obtain ⟨bp, hi, h⟩ := bind_eq_ok h
      obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2
      have hfr := release_loop_frame _ _ _ hi
      have hui : InputUnpacked bp := by
        have he : bp.env = inp.env := by rw [← hfr]
        have ht : bp.t = inp.t := by rw [← hfr]
        unfold InputUnpacked at hu ⊢
        rw [he, ht]
        exact hu
      rw [trim_decoded_pages_unpacked hArc hui hi1]
      exact hfr
    · obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).2; rfl
/-- Outside a module view `declaration_name` returns the name and leaves the input unchanged. -/
theorem declaration_name_no_view {inp inp' : parse.Input} {n r : U32} (hv : inp.views.current = none)
    (h : parse.views.Input.declaration_name inp n = Result.ok (r, inp')) : inp' = inp ∧ r = n := by
  unfold parse.views.Input.declaration_name parse.views.Input.view_declaration_name at h
  simp only [hv, core.option.Option.is_none, Option.isNone_none, ite_true] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

/-- With no copies and no minted names `display_name` returns the name and leaves the input unchanged. -/
theorem display_name_idle {inp inp' : parse.Input} {n r : U32} {k : Nat} (hv : ViewsIdle inp k)
    (h : parse.views.Input.display_name inp n = Result.ok (r, inp')) : inp' = inp ∧ r = n := by
  unfold parse.views.Input.display_name at h
  have h1 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      inp.views.copy_of = Result.ok 0#usize := hv.copyOf.1
  have h2 : storage.Map.impl.len U32.Insts.CoreHashHash core.cmp.EqU32 U32.Insts.Leap_kernelStorageStableHash
      inp.views.minted = Result.ok 0#usize := hv.minted.1
  simp only [h1, h2, bind_ok, ite_true] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  exact ⟨rfl, rfl⟩

theorem InputCore.takeRelease {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {r : Bool}
    (hc : InputCore inp rows k) (h : parse.Input.take_large_checking_release inp = Result.ok (r, inp')) :
    InputCore inp' rows k := by
  obtain ⟨-, rfl⟩ := take_large_checking_release_eq h
  exact hc.congr rfl rfl rfl rfl rfl

theorem InputCore.releaseMem (hArc : ArcGetMutLaw) {inp inp' : parse.Input} {rows : U32 → Option env.Decl}
    {k : Nat} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hc : InputCore inp rows k) (h : parse.Input.release_checking_memory inp = Result.ok (r, inp')) :
    InputCore inp' rows k := by
  have hfr := release_checking_memory_frame hArc hc.unpacked h
  exact hc.congr (by rw [← hfr]) (by rw [← hfr]) (by rw [← hfr]) (by rw [← hfr]) (by rw [← hfr])

theorem InputCore.viewOp {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {k : Nat} {op : ViewCallOp}
    {r : U32} (hc : InputCore inp rows k) (h : op.run inp = Result.ok (r, inp')) : inp' = inp := by
  cases op with
  | declarationName n => exact (declaration_name_no_view hc.views.current h).1
  | displayName n => exact (display_name_idle hc.views h).1

end Layered.Session
