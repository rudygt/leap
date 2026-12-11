module

public import SessionTheory.Tables

/-!
# Readings at larger cells

A reading through a world's public or checker table at the cells `a` is also a reading at any
larger cells `b`: the same table of the same world, the same tree.
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

theorem rawUnivDenotes_grow {a b : Cells H} (hab : CellsLe a b) {ps : List H} {hnd : ps.Nodup}
    {l : H} {r : RawLevel ps.length} (h : RawUnivDenotes index a.level ps hnd l r) :
    RawUnivDenotes index b.level ps hnd l r := by
  induction h with
  | zero hc => exact .zero (hab.2.1 _ _ hc)
  | param hc hp => exact .param (hab.2.1 _ _ hc) hp
  | succ hc _ ih => exact .succ (hab.2.1 _ _ hc) ih
  | max hc _ _ ih₁ ih₂ => exact .max (hab.2.1 _ _ hc) ih₁ ih₂
  | imax hc _ _ ih₁ ih₂ => exact .imax (hab.2.1 _ _ hc) ih₁ ih₂

theorem univDenotes_grow {a b : Cells H} (hab : CellsLe a b) {ps : List H} {hnd : ps.Nodup}
    {l : H} {u : Level ps.length} (h : UnivDenotes index a.level ps hnd l u) :
    UnivDenotes index b.level ps hnd l u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rawUnivDenotes_grow index hab hr, rfl⟩

theorem reads_grow_pub (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b)
    {K : HeadRuleSet W.ζ} {ps : List H} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {X : Expr W.ζ ps.length n}
    (hr : ExprDenotes index W.E K (W.pub index h a) a.node a.level ps hnd Ξ φ e X) :
    ExprDenotes index W.E K (W.pub index h b) b.node b.level ps hnd Ξ φ e X := by
  have hres := (tableExt_cells_pub index W h hab).resolve_mono
  induction hr with
  | bound hlt hc => exact .bound hlt (hab.1 _ _ hc)
  | free hc hfv => exact .free (hab.1 _ _ hc) hfv
  | sort hc hu => exact .sort (hab.1 _ _ hc) (univDenotes_grow index hab hu)
  | const hc hrs hco hls hdt =>
    exact .const (hab.1 _ _ hc) (hres _ _ hrs) hco
      (hls.imp fun _ _ hd => univDenotes_grow index hab hd) hdt
  | app hc _ _ ihf iha => exact .app (hab.1 _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hab.1 _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hab.1 _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hab.1 _ _ hc) iht ihv ihb
  | natLit hc hlit =>
    exact .natLit (hab.1 _ _ hc)
      (by rw [litN_congr (B₁ := W.pub index h b) (B₂ := W.pub index h a) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]; exact hlit)
  | strLit hc hlit =>
    exact .strLit (hab.1 _ _ hc)
      (by rw [litS_congr (B₁ := W.pub index h b) (B₂ := W.pub index h a) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)]; exact hlit)
  | proj hc hrs hco hdec huniq hlt hfi _ hsty hst hgp ihs =>
    exact .proj (hab.1 _ _ hc) (hres _ _ hrs) hco hdec huniq hlt hfi ihs hsty hst hgp

theorem reads_grow_chk (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b)
    {K : HeadRuleSet W.ζ} {ps : List H} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {X : Expr W.ζ ps.length n}
    (hr : ExprDenotes index W.E K (W.chk index h a) a.node a.level ps hnd Ξ φ e X) :
    ExprDenotes index W.E K (W.chk index h b) b.node b.level ps hnd Ξ φ e X :=
  reads_pub_to_chk index W h b (reads_grow_pub index W h hab (reads_chk_to_pub index W h a hr))

theorem projTeleOK_grow_chk (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b)
    {ℓ n : Nat} {e : H} {X : Expr W.ζ ℓ n}
    (hp : ProjTeleOK index W.E (W.chk index h a) a.node e X) :
    ProjTeleOK index W.E (W.chk index h b) b.node e X := by
  have hres := (tableExt_cells index W h hab).resolve_mono
  induction hp with
  | bound hc => exact .bound (hab.1 _ _ hc)
  | free hc => exact .free (hab.1 _ _ hc)
  | sort hc => exact .sort (hab.1 _ _ hc)
  | const hc => exact .const (hab.1 _ _ hc)
  | natLit hc => exact .natLit (hab.1 _ _ hc)
  | strLit hc => exact .strLit (hab.1 _ _ hc)
  | app hc _ _ ihf iha => exact .app (hab.1 _ _ hc) ihf iha
  | lam hc _ _ iht ihb => exact .lam (hab.1 _ _ hc) iht ihb
  | pi hc _ _ iht ihb => exact .pi (hab.1 _ _ hc) iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE (hab.1 _ _ hc) iht ihv ihb
  | proj hc hrs hco hdec huniq hlt hfi _ hok ihs =>
    exact .proj (hab.1 _ _ hc) (hres _ _ hrs) hco hdec huniq hlt hfi ihs hok

end Leap.SessionTheory
