import Layered.Session.Agree
import Layered.Nbe.NodeBridge

/-!
# Signed and pure readings

The signed readings (`Leap.EndStatement`, `Layered.Nbe`) read physical cells through a checker table; the pure readings of the session theory read the views of those cells through a theory table at `H := U32`. Through `tableC` and the cell views the two are the same relation, constructor for constructor: universe readings, expression readings and their projection companions.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Metalean Metalean.Checker.Value Layered.Nbe

namespace Layered.Session

theorem nodesV_av (a : CapturedArenas) : nodesV a.nodes = (av a).node := rfl

theorem levelsV_av (a : CapturedArenas) : levelsV a.levels = (av a).level := rfl

/-! ### Tables -/

section Table

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} (B : Leap.SessionTheory.BindingTable U32 E pre)

theorem tableC_resolve {n : U32} {occ : Occurrence} :
    (tableC B).resolve n = some occ ↔ B.resolve n = some (placeOf occ) := by
  change (B.resolve n).map occOf = some occ ↔ _
  cases B.resolve n with
  | none => simp
  | some o =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro he; rw [he]; rfl

theorem tableC_resolve_of {n : U32} {occ : Placement} (h : B.resolve n = some occ) :
    (tableC B).resolve n = some (occOf occ) :=
  (tableC_resolve B).mpr h

theorem litL_tableC {ℓ : Nat} : ∀ cs : List Char,
    Leap.EndStatement.litL (ℓ := ℓ) E (tableC B) cs = Leap.SessionTheory.litL E B cs
  | [] => by simp only [Leap.EndStatement.litL, Leap.SessionTheory.litL, litC_tableC]
  | c :: cs => by
    simp only [Leap.EndStatement.litL, Leap.SessionTheory.litL, litC_tableC, litN_tableC, litL_tableC cs]

theorem litS_tableC {ℓ : Nat} (s : String) :
    Leap.EndStatement.litS (ℓ := ℓ) E (tableC B) s = Leap.SessionTheory.litS E B s := by
  simp only [Leap.EndStatement.litS, Leap.SessionTheory.litS, litC_tableC, litL_tableC]

end Table

/-! ### Universes -/

section Univ

variable {levels : Nat → Option level_ast.Univ} {ps : List U32} {hnd : ps.Nodup}

theorem rawUniv_toV {l : U32} {r : RawLevel ps.length}
    (h : Leap.EndStatement.RawUnivDenotes levels ps hnd l r) :
    Leap.SessionTheory.RawUnivDenotes index (levelsV levels) ps hnd l r := by
  induction h with
  | zero hl => exact .zero (levelsV_of hl)
  | param hl hp => exact .param (levelsV_of hl) hp
  | succ hl _ ih => exact .succ (levelsV_of hl) ih
  | max hl _ _ iha ihb => exact .max (levelsV_of hl) iha ihb
  | imax hl _ _ iha ihb => exact .imax (levelsV_of hl) iha ihb

theorem rawUniv_ofV {l : U32} {r : RawLevel ps.length}
    (h : Leap.SessionTheory.RawUnivDenotes index (levelsV levels) ps hnd l r) :
    Leap.EndStatement.RawUnivDenotes levels ps hnd l r := by
  induction h with
  | zero hl =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    exact .zero hY
  | param hl hp =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    subst hv
    exact .param hY hp
  | succ hl _ ih =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    subst hv
    exact .succ hY ih
  | max hl _ _ iha ihb =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .max hY iha ihb
  | imax hl _ _ iha ihb =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .imax hY iha ihb

theorem univ_iff {l : U32} {u : Level ps.length} :
    Leap.EndStatement.UnivDenotes levels ps hnd l u ↔ Leap.SessionTheory.UnivDenotes index (levelsV levels) ps hnd l u :=
  ⟨fun ⟨r, hr, hu⟩ => ⟨r, rawUniv_toV hr, hu⟩, fun ⟨r, hr, hu⟩ => ⟨r, rawUniv_ofV hr, hu⟩⟩

theorem univs_iff {us : List U32} {ls : List (Level ps.length)} :
    List.Forall₂ (Leap.EndStatement.UnivDenotes levels ps hnd) us ls ↔
      List.Forall₂ (Leap.SessionTheory.UnivDenotes index (levelsV levels) ps hnd) us ls :=
  ⟨fun h => h.imp fun _ _ => univ_iff.mp, fun h => h.imp fun _ _ => univ_iff.mpr⟩

end Univ

/-! ### Expressions -/

section Expr

variable {ζ : Sigs} {E : Env ζ} {K : HeadRuleSet ζ} {pre : punitEnv.as ⟶ E.as}
  {B : Leap.SessionTheory.BindingTable U32 E pre}
  {nodes : Nat → Option expr_ast.Node} {levels : Nat → Option level_ast.Univ} {ps : List U32} {hnd : ps.Nodup}

theorem expr_toV {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)} {e : U32}
    {t : Expr ζ ps.length n}
    (h : Leap.EndStatement.ExprDenotes E K (tableC B) nodes levels ps hnd Ξ φ e t) :
    Leap.SessionTheory.ExprDenotes index E K B (nodesV nodes) (levelsV levels) ps hnd Ξ φ e t := by
  induction h with
  | bound hlt hX => exact .bound hlt (nodesV_of hX)
  | free hX hv => exact .free (nodesV_of hX) hv
  | sort hX hu => exact .sort (nodesV_of hX) (univ_iff.mp hu)
  | const hX hr hc hus hd =>
    exact .const (nodesV_of hX) ((tableC_resolve B).mp hr) hc (univs_iff.mp hus)
      ((denoteCoord_tableC B _ _).symm.trans hd)
  | app hX _ _ ihf iha => exact .app (nodesV_of hX) ihf iha
  | lam hX _ _ iht ihb => exact .lam (nodesV_of hX) iht ihb
  | pi hX _ _ iht ihb => exact .pi (nodesV_of hX) iht ihb
  | letE hX _ _ _ iht ihv ihb => exact .letE (nodesV_of hX) iht ihv ihb
  | natLit hX hl => exact .natLit (nodesV_of hX) ((litN_tableC B _).symm.trans hl)
  | strLit hX hl => exact .strLit (nodesV_of hX) ((litS_tableC B _).symm.trans hl)
  | proj hX hr hc hd hu hlt hf _ hty hst htp ih =>
    exact .proj (nodesV_of hX) ((tableC_resolve B).mp hr) hc hd hu hlt hf ih hty hst htp

theorem expr_ofV {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)} {e : U32}
    {t : Expr ζ ps.length n}
    (h : Leap.SessionTheory.ExprDenotes index E K B (nodesV nodes) (levelsV levels) ps hnd Ξ φ e t) :
    Leap.EndStatement.ExprDenotes E K (tableC B) nodes levels ps hnd Ξ φ e t := by
  induction h with
  | bound hlt hX =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    subst hv
    exact .bound hlt hY
  | free hX hfv =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    subst hv
    exact .free hY hfv
  | sort hX hu =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    subst hv
    exact .sort hY (univ_iff.mpr hu)
  | const hX hr hc hus hd =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .const hY (tableC_resolve_of B hr) hc (univs_iff.mpr hus) ((denoteCoord_tableC B _ _).trans hd)
  | app hX _ _ ihf iha =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .app hY ihf iha
  | lam hX _ _ iht ihb =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .lam hY iht ihb
  | pi hX _ _ iht ihb =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .pi hY iht ihb
  | letE hX _ _ _ iht ihv ihb =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    exact .letE hY iht ihv ihb
  | natLit hX hl =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    subst hv
    exact .natLit hY ((litN_tableC B _).trans hl)
  | strLit hX hl =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    subst hv
    exact .strLit hY ((litS_tableC B _).trans hl)
  | proj hX hr hc hd hu hlt hf _ hty hst htp ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    exact .proj hY (tableC_resolve_of B hr) hc hd hu hlt hf ih hty hst htp

theorem expr_iff {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)} {e : U32}
    {t : Expr ζ ps.length n} :
    Leap.EndStatement.ExprDenotes E K (tableC B) nodes levels ps hnd Ξ φ e t ↔
      Leap.SessionTheory.ExprDenotes index E K B (nodesV nodes) (levelsV levels) ps hnd Ξ φ e t :=
  ⟨expr_toV, expr_ofV⟩

theorem typedRead_iff {n m : Nat} {Ξ : LocalTele ζ ps.length n m} {φ : U32 → Option (Var n)} {e : U32}
    {r : Expr ζ ps.length n} {T : Expr ζ ps.length m} :
    Leap.EndStatement.TypedRead E K (tableC B) nodes levels ps hnd Ξ φ e r T ↔
      Leap.SessionTheory.TypedRead index E K B (nodesV nodes) (levelsV levels) ps hnd Ξ φ e r T := by
  simp only [Leap.EndStatement.TypedRead, Leap.SessionTheory.TypedRead, expr_iff]

theorem projTele_toV {ℓ n : Nat} {e : U32} {t : Expr ζ ℓ n}
    (h : ExprProjTeleOK E (tableC B) nodes e t) : ProjTeleOK index E B (nodesV nodes) e t := by
  induction h with
  | bound hX => exact .bound (nodesV_of hX)
  | free hX => exact .free (nodesV_of hX)
  | sort hX => exact .sort (nodesV_of hX)
  | const hX => exact .const (nodesV_of hX)
  | natLit hX => exact .natLit (nodesV_of hX)
  | strLit hX => exact .strLit (nodesV_of hX)
  | app hX _ _ ihf iha => exact .app (nodesV_of hX) ihf iha
  | lam hX _ _ iht ihb => exact .lam (nodesV_of hX) iht ihb
  | pi hX _ _ iht ihb => exact .pi (nodesV_of hX) iht ihb
  | letE hX _ _ _ iht ihv ihb => exact .letE (nodesV_of hX) iht ihv ihb
  | proj hX hr hc hd hu hlt hf _ hpp ih =>
    exact .proj (nodesV_of hX) ((tableC_resolve B).mp hr) hc hd hu hlt hf ih hpp

theorem projTele_ofV {ℓ n : Nat} {e : U32} {t : Expr ζ ℓ n}
    (h : ProjTeleOK index E B (nodesV nodes) e t) : ExprProjTeleOK E (tableC B) nodes e t := by
  induction h with
  | bound hX =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    exact .bound hY
  | free hX =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    exact .free hY
  | sort hX =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    exact .sort hY
  | const hX =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    exact .const hY
  | natLit hX =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    exact .natLit hY
  | strLit hX =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    exact .strLit hY
  | app hX _ _ ihf iha =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .app hY ihf iha
  | lam hX _ _ iht ihb =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .lam hY iht ihb
  | pi hX _ _ iht ihb =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .pi hY iht ihb
  | letE hX _ _ _ iht ihv ihb =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    exact .letE hY iht ihv ihb
  | proj hX hr hc hd hu hlt hf _ hpp ih =>
    obtain ⟨Y, hY, hv⟩ := nodesV_inv hX
    cases Y <;> simp [nodeV] at hv
    obtain ⟨rfl, rfl, rfl⟩ := hv
    exact .proj hY (tableC_resolve_of B hr) hc hd hu hlt hf ih hpp

end Expr

end Layered.Session
