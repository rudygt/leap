import Layered.Stateful.Native.Core

/-!
# Native Arithmetic Verifier Bridge — Primitive-Recursive Operations

Mechanical per-operation schema soundness theorems connecting `native.Verifier.{add, sub, beq,
ble, power, shift_left, shift_right}` (`Funs.lean:64227-64516`) to `Model.Native.{AddSchC,
SubSchC, BeqSchC, BleSchC, PowerSchC, ShlSchC, ShrSchC}` (`theory/Model/Native/PrimRec.lean`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Layered.Nbe Layered.Nbe.Physical
open Leap.Refinement.Fixpoint
open Model.Native

namespace Layered.Stateful.Native

/-- `Verifier.base op rhs`: verifies `∀ x : Nat, op x 0 ≡ rhs(x) : Nat` (`rhs = none` means `x`,
`rhs = some k` means constant literal `k`). -/
theorem verifier_base_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {rhs : Option U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.base v op rhs = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      match rhs with
      | none => ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) (Model.Native.v 0) P.Z) (Model.Native.v 0)
      | some k => ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) (Model.Native.v 0) P.Z) (P.L k.val) := by
  unfold native.Verifier.base at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨px, x⟩, v2⟩, hhole, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨zero, v3⟩, hzero, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨lhs, v4⟩, happ, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, hpeq, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst1 hW1 ⟨List.nodup_nil, by simp⟩ hhole
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨hst3, hx3, hrZ⟩ :=
    v_zero (ps := [px]) (Γ := tele1 P.N) hst2 hW2 ⟨by simp, by simpa using hplt⟩ hzero
  have hW3 := hst2.vworld_mono hW2 hx3
  have hx13 := (hx1.trans hx2).trans hx3
  obtain ⟨hst4, hx4, hrL⟩ :=
    v_app2 hst3 hW3 (cfootprint_of_vext hfoot hx13) hhead (hrX.mono hx3) hrZ happ
  have hW4 := hst3.vworld_mono hW3 hx4
  have hx24 := hx3.trans hx4
  have hplt4 : px.val < v4.next.val := Nat.lt_of_lt_of_le hplt hx24.nextLe
  have htele : VTeles L v4 g K₀ ([(px, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hplt4 (hrN.mono ((hx2.trans hx3).trans hx4))
  have hty : VRead L v4 g K₀ ([px] : List U32) (tele1 P.N) nat P.N :=
    VRead.wk (hrN.mono ((hx2.trans hx3).trans hx4)) (by simp) hplt4 (ctxOK_nil L)
  have hxr : VRead L v4 g K₀ ([px] : List U32) (tele1 P.N) x (Model.Native.v (k := 1) 0) := hrX.mono hx24
  cases rhs with
  | none =>
    simp only [lift, bind_ok] at hcall
    obtain ⟨G', hst', hx', hcc⟩ := holds_closedCheck (Γ := tele1 P.N) (T := P.N)
      (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 1) 0) P.Z) (rhsE := Model.Native.v (k := 1) 0)
      hst4 hW4 (by exact htele) (by exact hty) (by exact hrL) (by exact hxr) hcall
    exact ⟨G', hst', ((((hx1.trans hx2).trans hx3).trans hx4).trans hx'), hcc⟩
  | some k =>
    simp only [lift, bind_ok] at hcall
    obtain ⟨⟨rhs1, v5⟩, hlit, hcall⟩ := bind_eq_ok hcall
    obtain ⟨hst5, hx5, hrK⟩ := v_lit (ps := [px]) (Γ := tele1 P.N) hst4 hW4 ⟨by simp, by simpa using hplt4⟩ hlit
    have hW5 := hst4.vworld_mono hW4 hx5
    obtain ⟨G', hst', hx', hcc⟩ := holds_closedCheck (Γ := tele1 P.N) (T := P.N)
      (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 1) 0) P.Z) (rhsE := P.L k.val)
      hst5 hW5 (by exact htele.mono hx5) (by exact hty.mono hx5) (by exact hrL.mono hx5)
      (by exact hrK) hcall
    exact ⟨G', hst', (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx'), hcc⟩

/-- `Verifier.succ_succ op ty`: verifies `∀ a b : Nat, op (succ a) (succ b) ≡ op a b : ty`. -/
theorem verifier_succ_succ_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op ty : U32} {hOp tyE : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hty : VRead L v g K₀ List.nil .nil ty tyE)
    (hcall : native.Verifier.succ_succ v op ty = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele2 P.N P.N) (Model.Native.w tyE)
        (ap₂ (Model.Native.w hOp) (P.S (Model.Native.v 0)) (P.S (Model.Native.v 1)))
        (ap₂ (Model.Native.w hOp) (Model.Native.v 0) (Model.Native.v 1)) := by
  unfold native.Verifier.succ_succ at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨px, x⟩, v2⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨py, y⟩, v3⟩, hh2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sx, v4⟩, hsx, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sy, v5⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨lhs, v6⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨rhs, v7⟩, hr, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨hst2, hx2, -, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst1 hW1 ⟨List.nodup_nil, by simp⟩ hh1
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨hst3, hx3, -, hpy, hplt2, hrY⟩ :=
    v_hole (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst2 hW2 ⟨by simp, by simpa using hplt⟩ hh2
  have hW3 := hst2.vworld_mono hW2 hx3
  have hpx3 : px.val < v3.next.val := Nat.lt_of_lt_of_le hplt hx3.nextLe
  have hrX3 : VRead L v3 g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx3) hpy hplt2 (ctxOK_tele1 L P)
  obtain ⟨hst4, hx4, hrSX⟩ := v_succ hst3 hW3 hrX3 hsx
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨hst5, hx5, hrSY⟩ := v_succ hst4 hW4 (hrY.mono hx4) hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨hst6, hx6, hrL⟩ := v_app2 hst5 hW5 (cfootprint_of_vext hfoot hx15) hhead (hrSX.mono hx5) hrSY hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hrR⟩ := v_app2 hst6 hW6 (cfootprint_of_vext hfoot (hx15.trans hx6)) hhead
    ((hrX3.mono (hx4.trans hx5)).mono hx6) ((hrY.mono ((hx4.trans hx5).trans hx6))) hr
  have hW7 := hst6.vworld_mono hW6 hx7
  have hx37 := (((hx4.trans hx5).trans hx6).trans hx7)
  have hx27 := hx3.trans hx37
  have htele : VTeles L v7 g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) (Nat.lt_of_lt_of_le hplt hx27.nextLe)
      (hrN.mono (hx2.trans hx27))) (by simpa using hpy) (Nat.lt_of_lt_of_le hplt2 hx37.nextLe)
      (VRead.wk (hrN.mono (hx2.trans hx27)) (by simp) (Nat.lt_of_lt_of_le hplt hx27.nextLe) (ctxOK_nil L))
  have hty7 := hty.mono (hx15.trans (hx6.trans hx7))
  have hpx7 : px.val < v7.next.val := Nat.lt_of_lt_of_le hplt hx27.nextLe
  have hpy7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hplt2 hx37.nextLe
  have hty2 : VRead L v7 g K₀ ([px, py] : List U32) (tele2 P.N P.N) ty (Model.Native.w tyE) :=
    VRead.wk (VRead.wk hty7 (by simp) hpx7 (ctxOK_nil L)) (by simpa using hpy) hpy7 (ctxOK_tele1 L P)
  have hrL7 := hrL.mono hx7
  obtain ⟨G', hst', hx', hcc⟩ := holds_closedCheck (Γ := tele2 P.N P.N) (T := Model.Native.w tyE)
    (lhsE := ap₂ (Model.Native.w hOp) (P.S (Model.Native.v (k := 2) 0)) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1))
    hst7 hW7 (by exact htele) (by exact hty2) (by exact hrL7) (by exact hrR) hcall
  exact ⟨G', hst', (hx15.trans (hx6.trans hx7)).trans hx', hcc⟩

/-- `Verifier.add` (`native.rs:581-595`) yields `Model.Native.AddSchC P hOp`. -/
theorem verifier_add_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.add v op = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ AddSchC P hOp := by
  unfold native.Verifier.add at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨o, v2⟩, hbase, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u =>
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hB⟩ := verifier_base_sound hst1 hW1 (cfootprint_of_vext hfoot hx1) hhead hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, hh2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sy, v5⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨lhs, v6⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨xy, v7⟩, hxy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨rhs, v8⟩, hr, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨o1, v9⟩, hholds, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u1 =>
  obtain ⟨⟨o2, v10⟩, hcong, hcall⟩ := bind_eq_ok hcall
  cases o2 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u2 =>
  obtain ⟨⟨⟨px1, x1⟩, v11⟩, hh3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sx, v12⟩, hsx, hcall⟩ := bind_eq_ok hcall
  -- step: two holes
  obtain ⟨hst3, hx3, -, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst2 hW2 ⟨List.nodup_nil, by simp⟩ hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hplt2, hrY⟩ :=
    v_hole (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 hW3 ⟨by simp, by simpa using hplt⟩ hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2 (ctxOK_tele1 L P)
  obtain ⟨hst5, hx5, hrSY⟩ := v_succ hst4 hW4 hrY hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨hst6, hx6, hrL⟩ := v_app2 hst5 hW5 (cfootprint_of_vext hfoot hx15) hhead (hrX4.mono hx5) hrSY hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hrXY⟩ := v_app2 hst6 hW6 (cfootprint_of_vext hfoot (hx15.trans hx6)) hhead
    (hrX4.mono (hx5.trans hx6)) (hrY.mono (hx5.trans hx6)) hxy
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hrR⟩ := v_succ hst7 hW7 hrXY hr
  have hW8 := hst7.vworld_mono hW7 hx8
  have hx48 := ((hx5.trans hx6).trans hx7).trans hx8
  have hx38 := hx4.trans hx48
  have hpx8 : px.val < v8.next.val := Nat.lt_of_lt_of_le hplt hx38.nextLe
  have hpy8 : py.val < v8.next.val := Nat.lt_of_lt_of_le hplt2 hx48.nextLe
  have hrN8 := hrN.mono ((hx2.trans hx3).trans hx38)
  have htele : VTeles L v8 g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpx8 hrN8) (by simpa using hpy) hpy8
      (VRead.wk hrN8 (by simp) hpx8 (ctxOK_nil L))
  have hty2 : VRead L v8 g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrN8 (by simp) hpx8 (ctxOK_nil L)) (by simpa using hpy) hpy8 (ctxOK_tele1 L P)
  have hrL8 := hrL.mono (hx7.trans hx8)
  obtain ⟨G9, hst9, hx9, hStep⟩ := holds_closedCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := P.S (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (Model.Native.v (k := 2) 1)))
    hst8 hW8 (by exact htele) (by exact hty2) (by exact hrL8) (by exact hrR) hholds
  have hW9 := hst8.vworld_mono hW8 hx9
  -- opCongr
  have hx19 := (((hx15.trans hx6).trans hx7).trans hx8).trans hx9
  obtain ⟨G10, hst10, hx10, hCong⟩ := congruence_closedCheck hst9 hW9 (cfootprint_of_vext hfoot hx19) hhead
    (hrN.mono ((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9))) hcong
  have hW10 := hst9.vworld_mono hW9 hx10
  -- succCongr
  obtain ⟨hst11, hx11, -, -, hplt3, hrX1⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst10 hW10 ⟨List.nodup_nil, by simp⟩ hh3
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨hst12, hx12, hrSX⟩ := v_succ hst11 hW11 hrX1 hsx
  have hW12 := hst11.vworld_mono hW11 hx12
  have hx2_12 := ((((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12)
  have hpx12 : px1.val < v12.next.val := Nat.lt_of_lt_of_le hplt3 hx12.nextLe
  have hrN12 := hrN.mono hx2_12
  have htele1 : VTeles L v12 g K₀ ([(px1, nat)] : List (U32 × U32)) (tele1 P.N) :=
    VTeles.snoc VTeles.nil (by simp) hpx12 hrN12
  have hty1 : VRead L v12 g K₀ ([px1] : List U32) (tele1 P.N) nat P.N := VRead.wk hrN12 (by simp) hpx12 (ctxOK_nil L)
  obtain ⟨G13, hst13, hx13, hSucc⟩ := typed_closedCheck (Γ := tele1 P.N) (T := P.N)
    (eE := P.S (Model.Native.v (k := 1) 0))
    hst12 hW12 (by exact htele1) (by exact hty1) (by exact hrSX) hcall
  exact ⟨G13, hst13, (hx1.trans hx2_12).trans hx13, ⟨hB, hStep, hCong, hSucc⟩⟩

/-- `Verifier.sub` (`native.rs:598-621`) looks up `"Nat.pred"` in `c` and yields
`∃ hPred, SubSchC P hOp hPred`. -/
theorem verifier_sub_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v g K₀ c)
    (hcall : native.Verifier.sub v op c = Result.ok (some (), w)) :
    ∃ G' hPred, VState G' Δ w ∧ VExt v w ∧ SubSchC P hOp hPred := by
  unfold native.Verifier.sub at hcall
  obtain ⟨o, hget, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some pr =>
  have hfP := hclos _ _ hget
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨⟨zero, v2⟩, hz, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst2, hx2, hrZ⟩ := v_zero (ps := List.nil) (Γ := .nil) hst1 hW1 ⟨List.nodup_nil, by simp⟩ hz
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨pp, v3⟩, hc, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨lhs, v4⟩, happ, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨o1, v5⟩, hh1, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨hPred, hhP⟩ :=
    holds_const_app_zero_arity hst2 hW2 (cfootprint_of_vext hfP (hx1.trans hx2)) hc happ hh1
  obtain ⟨hst3, hx3, hrP⟩ := v_c (ps := List.nil) (Γ := .nil) hst2 hW2 ⟨List.nodup_nil, by simp⟩ (cfootprint_of_vext hfP (hx1.trans hx2)) hhP hc
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, hrL⟩ := v_app hst3 hW3 hrP (by exact .cons (hrZ.mono hx3) .nil) happ
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨G5, hst5, hx5, hPB⟩ := holds_closedCheck (Γ := tele0) (T := P.N) (lhsE := .app (Model.Native.w hPred) P.Z)
    (rhsE := P.Z) hst4 hW4 (by exact VTeles.nil) (by exact hrN.mono ((hx2.trans hx3).trans hx4)) (by exact hrL)
    (by exact hrZ.mono (hx3.trans hx4)) hh1
  have hW5 := hst4.vworld_mono hW4 hx5
  obtain ⟨⟨⟨py, y⟩, v6⟩, hh2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst6, hx6, -, -, hplt, hrY⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst5 hW5 ⟨List.nodup_nil, by simp⟩ hh2
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨⟨sy, v7⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst7, hx7, hrSY⟩ := v_succ hst6 hW6 hrY hsy
  have hW7 := hst6.vworld_mono hW6 hx7
  have hpy7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hplt hx7.nextLe
  obtain ⟨⟨lhs1, v8⟩, happ1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst8, hx8, hrL1⟩ := v_app hst7 hW7 (VRead.wk (D := P.N) (hrP.mono (((hx4.trans hx5).trans hx6).trans hx7)) (by simp) hpy7 (ctxOK_nil L))
    (by exact .cons hrSY .nil) happ1
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨⟨o2, v9⟩, hh3, hcall⟩ := bind_eq_ok hcall
  cases o2 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  have hpy8 : py.val < v8.next.val := Nat.lt_of_lt_of_le hplt (hx7.trans hx8).nextLe
  obtain ⟨G9, hst9, hx9, hPS⟩ := holds_closedCheck (Γ := tele1 P.N) (T := P.N)
    (lhsE := .app (Model.Native.w hPred) (P.S (Model.Native.v (k := 1) 0))) (rhsE := Model.Native.v (k := 1) 0)
    hst8 hW8 (by exact VTeles.snoc VTeles.nil (by simp) hpy8 (hrN.mono ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8)))
    (by exact VRead.wk (hrN.mono ((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8)) (by simp) hpy8 (ctxOK_nil L)) (by exact hrL1) (by exact hrY.mono (hx7.trans hx8)) hh3
  have hW9 := hst8.vworld_mono hW8 hx9
  obtain ⟨⟨⟨px, x⟩, v10⟩, hh4, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst10, hx10, -, -, hplt', hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst9 hW9 ⟨List.nodup_nil, by simp⟩ hh4
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨⟨e1, v11⟩, happ2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst11, hx11, hrE⟩ := v_app hst10 hW10 (VRead.wk (D := P.N) (hrP.mono ((((((hx4.trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)) (by simp) hplt' (ctxOK_nil L))
    (by exact .cons hrX .nil) happ2
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨⟨o3, v12⟩, htyped, hcall⟩ := bind_eq_ok hcall
  cases o3 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  have hpx11 : px.val < v11.next.val := Nat.lt_of_lt_of_le hplt' hx11.nextLe
  obtain ⟨G12, hst12, hx12, hPC⟩ := typed_closedCheck (Γ := tele1 P.N) (T := P.N)
    (eE := .app (Model.Native.w hPred) (Model.Native.v (k := 1) 0)) hst11 hW11
    (by exact VTeles.snoc VTeles.nil (by simp) hpx11 (hrN.mono (((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11)))
    (by exact VRead.wk (hrN.mono (((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11)) (by simp) hpx11 (ctxOK_nil L)) (by exact hrE) htyped
  have hW12 := hst11.vworld_mono hW11 hx12
  obtain ⟨⟨o4, v13⟩, hbase, hcall⟩ := bind_eq_ok hcall
  cases o4 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨G13, hst13, hx13, hB⟩ := verifier_base_sound (rhs := none) hst12 hW12 (cfootprint_of_vext hfoot (((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12)) hhead hbase
  have hW13 := hst12.vworld_mono hW12 hx13
  obtain ⟨⟨⟨qx, x1⟩, v14⟩, hh5, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨qy, y1⟩, v15⟩, hh6, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sy1, v16⟩, hsy1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst14, hx14, -, -, hqlt, hrX1⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst13 hW13 ⟨List.nodup_nil, by simp⟩ hh5
  have hW14 := hst13.vworld_mono hW13 hx14
  obtain ⟨hst15, hx15, -, hqy, hqlt2, hrY1⟩ :=
    v_hole (ps := ([qx] : List U32)) (Γ := tele1 P.N) (D := P.N) hst14 hW14 ⟨by simp, by simpa using hqlt⟩ hh6
  have hW15 := hst14.vworld_mono hW14 hx15
  have hrX15 : VRead L v15 g K₀ ([qx, qy] : List U32) (tele2 P.N P.N) x1 (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX1.mono hx15) hqy hqlt2 (ctxOK_tele1 L P)
  obtain ⟨hst16, hx16, hrSY1⟩ := v_succ hst15 hW15 hrY1 hsy1
  have hW16 := hst15.vworld_mono hW15 hx16
  obtain ⟨⟨lhs2, v17⟩, hl2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst17, hx17, hrL2⟩ := v_app2 hst16 hW16 (cfootprint_of_vext hfoot (((((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16)) hhead (hrX15.mono hx16) hrSY1 hl2
  have hW17 := hst16.vworld_mono hW16 hx17
  obtain ⟨⟨xy, v18⟩, hxy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst18, hx18, hrXY⟩ := v_app2 hst17 hW17 (cfootprint_of_vext hfoot ((((((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17)) hhead (hrX15.mono (hx16.trans hx17)) (hrY1.mono (hx16.trans hx17)) hxy
  have hW18 := hst17.vworld_mono hW17 hx18
  have hqx18 : qx.val < v18.next.val := Nat.lt_of_lt_of_le hqlt (((hx15.trans hx16).trans hx17).trans hx18).nextLe
  have hqy18 : qy.val < v18.next.val := Nat.lt_of_lt_of_le hqlt2 ((hx16.trans hx17).trans hx18).nextLe
  have hrP18 : VRead L v18 g K₀ ([qx, qy] : List U32) (tele2 P.N P.N) pp (Model.Native.w hPred) :=
    VRead.wk (VRead.wk (hrP.mono ((((((((((((((hx4.trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17).trans hx18)) (by simp) hqx18 (ctxOK_nil L)) (by simpa using hqy) hqy18 (ctxOK_tele1 L P)
  obtain ⟨⟨rhs, v19⟩, hr, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst19, hx19, hrR⟩ := v_app hst18 hW18 hrP18 (by exact .cons hrXY .nil) hr
  have hW19 := hst18.vworld_mono hW18 hx19
  obtain ⟨⟨o5, v20⟩, hh7, hcall⟩ := bind_eq_ok hcall
  cases o5 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  have hqx19 : qx.val < v19.next.val := Nat.lt_of_lt_of_le hqlt ((((hx15.trans hx16).trans hx17).trans hx18).trans hx19).nextLe
  have hqy19 : qy.val < v19.next.val := Nat.lt_of_lt_of_le hqlt2 (((hx16.trans hx17).trans hx18).trans hx19).nextLe
  have hrN19 := hrN.mono (((((((((((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17).trans hx18).trans hx19)
  have htele19 : VTeles L v19 g K₀ ([(qx, nat), (qy, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hqx19 hrN19) (by simpa using hqy) hqy19
      (VRead.wk hrN19 (by simp) hqx19 (ctxOK_nil L))
  have hty19 : VRead L v19 g K₀ ([qx, qy] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrN19 (by simp) hqx19 (ctxOK_nil L)) (by simpa using hqy) hqy19 (ctxOK_tele1 L P)
  obtain ⟨G20, hst20, hx20, hStep⟩ := holds_closedCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := .app (Model.Native.w hPred) (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0)
      (Model.Native.v (k := 2) 1)))
    hst19 hW19 (by exact htele19) (by exact hty19)
    (by exact hrL2.mono (hx18.trans hx19)) (by exact hrR) hh7
  have hW20 := hst19.vworld_mono hW19 hx20
  obtain ⟨G21, hst21, hx21, hCong⟩ := congruence_closedCheck hst20 hW20 (cfootprint_of_vext hfoot (((((((((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17).trans hx18).trans hx19).trans hx20)) hhead
    (hrN.mono ((((((((((((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17).trans hx18).trans hx19).trans hx20)) hcall
  exact ⟨G21, hPred, hst21, ((((((((((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17).trans hx18).trans hx19).trans hx20).trans hx21), ⟨hPB, hPS, hPC, hB, hStep, hCong⟩⟩

/-- `Verifier.beq` (`native.rs:671-689`) yields `∃ B, Bl = some B ∧ BeqSchC P B hOp`. -/
theorem verifier_beq_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.beq v op = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ BeqSchC P B hOp := by
  unfold native.Verifier.beq at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨o, hbt, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some bty =>
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW1 hbt
  obtain ⟨⟨b, v2⟩, hc, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst2, hx2, hrB⟩ := v_c (ps := List.nil) (Γ := .nil) hst1 hW1 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.bool hc
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨o1, v3⟩, hlt, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨B1, hB1, hst3, hx3, hrT⟩ := v_bool_lit (ps := List.nil) (Γ := .nil) hst2 hW2 ⟨List.nodup_nil, by simp⟩ hlt
  rw [Option.some.inj (hB1.symm.trans hBl)] at hrT
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨⟨o2, v4⟩, hlf, hcall⟩ := bind_eq_ok hcall
  cases o2 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨B2, hB2, hst4, hx4, hrF⟩ := v_bool_lit (ps := List.nil) (Γ := .nil) hst3 hW3 ⟨List.nodup_nil, by simp⟩ hlf
  rw [Option.some.inj (hB2.symm.trans hBl)] at hrF
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨⟨zero, v5⟩, hz, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst5, hx5, hrZ⟩ := v_zero (ps := List.nil) (Γ := .nil) hst4 hW4 ⟨List.nodup_nil, by simp⟩ hz
  have hW5 := hst4.vworld_mono hW4 hx5
  obtain ⟨⟨lhs, v6⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst6, hx6, hrL⟩ := v_app2 hst5 hW5 (cfootprint_of_vext hfoot ((((hx1.trans hx2).trans hx3).trans hx4).trans hx5)) hhead hrZ hrZ hl
  have hW6 := hst5.vworld_mono hW5 hx6
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨o3, v7⟩, hh0, hcall⟩ := bind_eq_ok hcall
  cases o3 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨G7, hst7, hx7, hZZ⟩ := holds_closedCheck (Γ := tele0) (T := B.bool)
    (lhsE := ap₂ (Model.Native.w hOp) P.Z P.Z) (rhsE := B.BL true) hst6 hW6 (by exact VTeles.nil)
    (by exact hrB.mono (((hx3.trans hx4).trans hx5).trans hx6)) (by exact hrL) (by exact hrT.mono ((hx4.trans hx5).trans hx6)) hh0
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨⟨⟨py, y⟩, v8⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst8, hx8, -, -, hplt, hrY⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst7 hW7 ⟨List.nodup_nil, by simp⟩ hh1
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨⟨sy, v9⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst9, hx9, hrSY⟩ := v_succ hst8 hW8 hrY hsy
  have hW9 := hst8.vworld_mono hW8 hx9
  obtain ⟨⟨lhs1, v10⟩, hl1, hcall⟩ := bind_eq_ok hcall
  have hpy9 : py.val < v9.next.val := Nat.lt_of_lt_of_le hplt hx9.nextLe
  have hrZ9 : VRead L v9 g K₀ ([py] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono (((hx6.trans hx7).trans hx8).trans hx9)) (by simp) hpy9 (ctxOK_nil L)
  obtain ⟨hst10, hx10, hrL1⟩ := v_app2 hst9 hW9 (cfootprint_of_vext hfoot ((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9)) hhead hrZ9 hrSY hl1
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨⟨o4, v11⟩, hh2, hcall⟩ := bind_eq_ok hcall
  cases o4 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  have hpy10 : py.val < v10.next.val := Nat.lt_of_lt_of_le hplt (hx9.trans hx10).nextLe
  obtain ⟨G11, hst11, hx11, hZS⟩ := holds_closedCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) P.Z (P.S (Model.Native.v (k := 1) 0))) (rhsE := B.BL false) hst10 hW10
    (by exact VTeles.snoc VTeles.nil (by simp) hpy10 (hrN.mono ((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)))
    (by exact VRead.wk (hrB.mono (((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)) (by simp) hpy10 (ctxOK_nil L)) (by exact hrL1)
    (by exact VRead.wk (hrF.mono (((((hx5.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)) (by simp) hpy10 (ctxOK_nil L)) hh2
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨⟨⟨px, x⟩, v12⟩, hh3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst12, hx12, -, -, hplt', hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst11 hW11 ⟨List.nodup_nil, by simp⟩ hh3
  have hW12 := hst11.vworld_mono hW11 hx12
  obtain ⟨⟨sx, v13⟩, hsx, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst13, hx13, hrSX⟩ := v_succ hst12 hW12 hrX hsx
  have hW13 := hst12.vworld_mono hW12 hx13
  obtain ⟨⟨lhs2, v14⟩, hl2, hcall⟩ := bind_eq_ok hcall
  have hpx13 : px.val < v13.next.val := Nat.lt_of_lt_of_le hplt' hx13.nextLe
  have hrZ13 : VRead L v13 g K₀ ([px] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono (((((((hx6.trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13)) (by simp) hpx13 (ctxOK_nil L)
  obtain ⟨hst14, hx14, hrL2⟩ := v_app2 hst13 hW13 (cfootprint_of_vext hfoot ((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13)) hhead hrSX hrZ13 hl2
  have hW14 := hst13.vworld_mono hW13 hx14
  obtain ⟨⟨o5, v15⟩, hh4, hcall⟩ := bind_eq_ok hcall
  cases o5 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  have hpx14 : px.val < v14.next.val := Nat.lt_of_lt_of_le hplt' (hx13.trans hx14).nextLe
  obtain ⟨G15, hst15, hx15, hSZ⟩ := holds_closedCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) (P.S (Model.Native.v (k := 1) 0)) P.Z) (rhsE := B.BL false) hst14 hW14
    (by exact VTeles.snoc VTeles.nil (by simp) hpx14 (hrN.mono ((((((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14)))
    (by exact VRead.wk (hrB.mono (((((((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14)) (by simp) hpx14 (ctxOK_nil L)) (by exact hrL2)
    (by exact VRead.wk (hrF.mono (((((((((hx5.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14)) (by simp) hpx14 (ctxOK_nil L)) hh4
  have hW15 := hst14.vworld_mono hW14 hx15
  obtain ⟨⟨o6, v16⟩, hss, hcall⟩ := bind_eq_ok hcall
  cases o6 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨G16, hst16, hx16, hSS⟩ := verifier_succ_succ_sound hst15 hW15 (cfootprint_of_vext hfoot ((((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15)) hhead (hrB.mono ((((((((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15)) hss
  have hW16 := hst15.vworld_mono hW15 hx16
  obtain ⟨G17, hst17, hx17, hCong⟩ := congruence_closedCheck hst16 hW16 (cfootprint_of_vext hfoot (((((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16)) hhead
    (hrB.mono (((((((((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16)) hcall
  exact ⟨G17, B, hBl, hst17, ((((((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14).trans hx15).trans hx16).trans hx17), ⟨hZZ, hZS, hSZ, hSS, hCong⟩⟩

/-- `Verifier.ble` (`native.rs:692-707`) yields `∃ B, Bl = some B ∧ BleSchC P B hOp`. -/
theorem verifier_ble_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hhead : DenotesHead L op 0 hOp)
    (hcall : native.Verifier.ble v op = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ BleSchC P B hOp := by
  unfold native.Verifier.ble at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨o, hbt, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some bty =>
  obtain ⟨B, ff, tt, hBl, -, hBM⟩ := v_bool_type hW1 hbt
  obtain ⟨⟨b, v2⟩, hc, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst2, hx2, hrB⟩ := v_c (ps := List.nil) (Γ := .nil) hst1 hW1 ⟨List.nodup_nil, by simp⟩ hBM.footBool hBM.bool hc
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨o1, v3⟩, hlt, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨B1, hB1, hst3, hx3, hrT⟩ := v_bool_lit (ps := List.nil) (Γ := .nil) hst2 hW2 ⟨List.nodup_nil, by simp⟩ hlt
  rw [Option.some.inj (hB1.symm.trans hBl)] at hrT
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨⟨o2, v4⟩, hlf, hcall⟩ := bind_eq_ok hcall
  cases o2 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨B2, hB2, hst4, hx4, hrF⟩ := v_bool_lit (ps := List.nil) (Γ := .nil) hst3 hW3 ⟨List.nodup_nil, by simp⟩ hlf
  rw [Option.some.inj (hB2.symm.trans hBl)] at hrF
  have hW4 := hst3.vworld_mono hW3 hx4
  obtain ⟨⟨zero, v5⟩, hz, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst5, hx5, hrZ⟩ := v_zero (ps := List.nil) (Γ := .nil) hst4 hW4 ⟨List.nodup_nil, by simp⟩ hz
  have hW5 := hst4.vworld_mono hW4 hx5
  obtain ⟨⟨⟨py, y⟩, v6⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst6, hx6, -, -, hplt, hrY⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst5 hW5 ⟨List.nodup_nil, by simp⟩ hh1
  have hW6 := hst5.vworld_mono hW5 hx6
  have hrZ6 : VRead L v6 g K₀ ([py] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono hx6) (by simp) hplt (ctxOK_nil L)
  obtain ⟨⟨lhs, v7⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst7, hx7, hrL⟩ := v_app2 hst6 hW6 (cfootprint_of_vext hfoot (((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6)) hhead hrZ6 hrY hl
  have hW7 := hst6.vworld_mono hW6 hx7
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨o3, v8⟩, hh0, hcall⟩ := bind_eq_ok hcall
  cases o3 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  have hpy7 : py.val < v7.next.val := Nat.lt_of_lt_of_le hplt hx7.nextLe
  obtain ⟨G8, hst8, hx8, hZ⟩ := holds_closedCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) P.Z (Model.Native.v (k := 1) 0)) (rhsE := B.BL true) hst7 hW7
    (by exact VTeles.snoc VTeles.nil (by simp) hpy7 (hrN.mono (((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7)))
    (by exact VRead.wk (hrB.mono ((((hx3.trans hx4).trans hx5).trans hx6).trans hx7)) (by simp) hpy7 (ctxOK_nil L)) (by exact hrL)
    (by exact VRead.wk (hrT.mono (((hx4.trans hx5).trans hx6).trans hx7)) (by simp) hpy7 (ctxOK_nil L)) hh0
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨⟨⟨px, x⟩, v9⟩, hh3, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst9, hx9, -, -, hplt', hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst8 hW8 ⟨List.nodup_nil, by simp⟩ hh3
  have hW9 := hst8.vworld_mono hW8 hx9
  obtain ⟨⟨sx, v10⟩, hsx, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst10, hx10, hrSX⟩ := v_succ hst9 hW9 hrX hsx
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨⟨lhs1, v11⟩, hl1, hcall⟩ := bind_eq_ok hcall
  have hpx10 : px.val < v10.next.val := Nat.lt_of_lt_of_le hplt' hx10.nextLe
  have hrZ10 : VRead L v10 g K₀ ([px] : List U32) (tele1 P.N) zero P.Z :=
    VRead.wk (hrZ.mono ((((hx6.trans hx7).trans hx8).trans hx9).trans hx10)) (by simp) hpx10 (ctxOK_nil L)
  obtain ⟨hst11, hx11, hrL1⟩ := v_app2 hst10 hW10 (cfootprint_of_vext hfoot (((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)) hhead hrSX hrZ10 hl1
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨⟨o4, v12⟩, hh4, hcall⟩ := bind_eq_ok hcall
  cases o4 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  have hpx11 : px.val < v11.next.val := Nat.lt_of_lt_of_le hplt' (hx10.trans hx11).nextLe
  obtain ⟨G12, hst12, hx12, hSZ⟩ := holds_closedCheck (Γ := tele1 P.N) (T := B.B)
    (lhsE := ap₂ (Model.Native.w hOp) (P.S (Model.Native.v (k := 1) 0)) P.Z) (rhsE := B.BL false) hst11 hW11
    (by exact VTeles.snoc VTeles.nil (by simp) hpx11 (hrN.mono (((((((((hx2.trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11)))
    (by exact VRead.wk (hrB.mono ((((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11)) (by simp) hpx11 (ctxOK_nil L)) (by exact hrL1)
    (by exact VRead.wk (hrF.mono ((((((hx5.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11)) (by simp) hpx11 (ctxOK_nil L)) hh4
  have hW12 := hst11.vworld_mono hW11 hx12
  obtain ⟨⟨o5, v13⟩, hss, hcall⟩ := bind_eq_ok hcall
  cases o5 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some _ =>
  obtain ⟨G13, hst13, hx13, hSS⟩ := verifier_succ_succ_sound hst12 hW12 (cfootprint_of_vext hfoot (((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12)) hhead (hrB.mono (((((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12)) hss
  have hW13 := hst12.vworld_mono hW12 hx13
  obtain ⟨G14, hst14, hx14, hCong⟩ := congruence_closedCheck hst13 hW13 (cfootprint_of_vext hfoot ((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13)) hhead
    (hrB.mono ((((((((((hx3.trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13)) hcall
  exact ⟨G14, B, hBl, hst14, (((((((((((((hx1.trans hx2).trans hx3).trans hx4).trans hx5).trans hx6).trans hx7).trans hx8).trans hx9).trans hx10).trans hx11).trans hx12).trans hx13).trans hx14), ⟨hZ, hSZ, hSS, hCong⟩⟩

/-- `Verifier.power` (`native.rs:625-637`) yields `PowerSchC P hOp hStep unit.val`
(`unit = 0` for `Mul` over `Add`, `unit = 1` for `Pow` over `Mul`). -/
theorem verifier_power_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op step unit : U32} {hOp hStep : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hfootStep : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ step)
    (hheadOp : DenotesHead L op 0 hOp) (hheadStep : DenotesHead L step 0 hStep)
    (hcall : native.Verifier.power v op step unit = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ PowerSchC P hOp hStep unit.val := by
  unfold native.Verifier.power at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨o, v2⟩, hbase, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u =>
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hB⟩ := verifier_base_sound (rhs := some unit) hst1 hW1 (cfootprint_of_vext hfootOp hx1) hheadOp
    hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, hh2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sy, v5⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst3, hx3, -, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst2 hW2 ⟨List.nodup_nil, by simp⟩ hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hplt2, hrY⟩ :=
    v_hole (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 hW3 ⟨by simp, by simpa using hplt⟩ hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2 (ctxOK_tele1 L P)
  obtain ⟨hst5, hx5, hrSY⟩ := v_succ hst4 hW4 hrY hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨⟨lhs, v6⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨xy, v7⟩, hxy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨rhs, v8⟩, hr, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨o1, v9⟩, hholds, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u1 =>
  obtain ⟨⟨o2, v10⟩, hcong, hcall⟩ := bind_eq_ok hcall
  cases o2 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u2 =>
  obtain ⟨hst6, hx6, hrL⟩ := v_app2 hst5 hW5 (cfootprint_of_vext hfootOp hx15) hheadOp (hrX4.mono hx5) hrSY hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hrXY⟩ := v_app2 hst6 hW6 (cfootprint_of_vext hfootOp (hx15.trans hx6)) hheadOp
    (hrX4.mono (hx5.trans hx6)) (hrY.mono (hx5.trans hx6)) hxy
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hrR⟩ := v_app2 hst7 hW7 (cfootprint_of_vext hfootStep ((hx15.trans hx6).trans hx7))
    hheadStep hrXY (hrX4.mono ((hx5.trans hx6).trans hx7)) hr
  have hW8 := hst7.vworld_mono hW7 hx8
  have hx4n := ((hx5.trans hx6).trans hx7).trans hx8
  have hx3n := hx4.trans hx4n
  have hpxn : px.val < v8.next.val := Nat.lt_of_lt_of_le hplt hx3n.nextLe
  have hpyn : py.val < v8.next.val := Nat.lt_of_lt_of_le hplt2 hx4n.nextLe
  have hrNn := hrN.mono ((hx2.trans hx3).trans hx3n)
  have htele : VTeles L v8 g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpxn hrNn) (by simpa using hpy) hpyn
      (VRead.wk hrNn (by simp) hpxn (ctxOK_nil L))
  have hty2 : VRead L v8 g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrNn (by simp) hpxn (ctxOK_nil L)) (by simpa using hpy) hpyn (ctxOK_tele1 L P)
  obtain ⟨G9, hst9, hx9, hStep⟩ := holds_closedCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hStep) (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0)
      (Model.Native.v (k := 2) 1)) (Model.Native.v (k := 2) 0))
    hst8 hW8 (by exact htele) (by exact hty2) (by exact hrL.mono (hx7.trans hx8)) (by exact hrR) hholds
  have hW9 := hst8.vworld_mono hW8 hx9
  have hx19 := (((hx15.trans hx6).trans hx7).trans hx8).trans hx9
  obtain ⟨G10, hst10, hx10, hCong⟩ := congruence_closedCheck hst9 hW9 (cfootprint_of_vext hfootOp hx19) hheadOp
    (hrN.mono ((hx2.trans hx3).trans (hx4.trans (hx4n.trans hx9)))) hcong
  have hW10 := hst9.vworld_mono hW9 hx10
  obtain ⟨G11, hst11, hx11, hStepCong⟩ := congruence_closedCheck hst10 hW10
    (cfootprint_of_vext hfootStep (hx19.trans hx10)) hheadStep
    (hrN.mono ((hx2.trans hx3).trans (hx4.trans ((hx4n.trans hx9).trans hx10)))) hcall
  exact ⟨G11, hst11, ((hx19.trans hx10).trans hx11), ⟨hB, hStep, hCong, hStepCong⟩⟩

/-- `Verifier.shift_left` (`native.rs:640-652`) yields `ShlSchC P hOp hMul`. -/
theorem verifier_shift_left_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op mul : U32} {hOp hMul : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hfootMul : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ mul)
    (hheadOp : DenotesHead L op 0 hOp) (hheadMul : DenotesHead L mul 0 hMul)
    (hcall : native.Verifier.shift_left v op mul = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ ShlSchC P hOp hMul := by
  unfold native.Verifier.shift_left at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨o, v2⟩, hbase, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u =>
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hB⟩ := verifier_base_sound (rhs := none) hst1 hW1 (cfootprint_of_vext hfootOp hx1) hheadOp
    hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, hh2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sy, v5⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst3, hx3, -, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst2 hW2 ⟨List.nodup_nil, by simp⟩ hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hplt2, hrY⟩ :=
    v_hole (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 hW3 ⟨by simp, by simpa using hplt⟩ hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2 (ctxOK_tele1 L P)
  obtain ⟨hst5, hx5, hrSY⟩ := v_succ hst4 hW4 hrY hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨⟨lhs, v6⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨two, v7⟩, hlit, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨dbl, v8⟩, hdbl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨rhs, v9⟩, hr, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨o1, v10⟩, hholds, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u1 =>
  obtain ⟨hst6, hx6, hrL⟩ := v_app2 hst5 hW5 (cfootprint_of_vext hfootOp hx15) hheadOp (hrX4.mono hx5) hrSY hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hrTwo⟩ := v_lit (ps := ([px, py] : List U32)) (Γ := tele2 P.N P.N) hst6 hW6
    ⟨List.nodup_cons.mpr ⟨by simpa [eq_comm] using hpy, List.nodup_singleton _⟩, by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Nat.lt_of_lt_of_le hplt (hx4.trans (hx5.trans hx6)).nextLe
      · exact Nat.lt_of_lt_of_le hplt2 (hx5.trans hx6).nextLe⟩ hlit
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hrD⟩ := v_app2 hst7 hW7 (cfootprint_of_vext hfootMul ((hx15.trans hx6).trans hx7)) hheadMul
    hrTwo (hrX4.mono ((hx5.trans hx6).trans hx7)) hdbl
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨hst9, hx9, hrR⟩ := v_app2 hst8 hW8 (cfootprint_of_vext hfootOp (((hx15.trans hx6).trans hx7).trans hx8))
    hheadOp hrD (hrY.mono (((hx5.trans hx6).trans hx7).trans hx8)) hr
  have hW9 := hst8.vworld_mono hW8 hx9
  have hx4n := (((hx5.trans hx6).trans hx7).trans hx8).trans hx9
  have hx3n := hx4.trans hx4n
  have hpxn : px.val < v9.next.val := Nat.lt_of_lt_of_le hplt hx3n.nextLe
  have hpyn : py.val < v9.next.val := Nat.lt_of_lt_of_le hplt2 hx4n.nextLe
  have hrNn := hrN.mono ((hx2.trans hx3).trans hx3n)
  have htele : VTeles L v9 g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpxn hrNn) (by simpa using hpy) hpyn
      (VRead.wk hrNn (by simp) hpxn (ctxOK_nil L))
  have hty2 : VRead L v9 g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrNn (by simp) hpxn (ctxOK_nil L)) (by simpa using hpy) hpyn (ctxOK_tele1 L P)
  obtain ⟨G10, hst10, hx10, hStep⟩ := holds_closedCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hOp) (ap₂ (Model.Native.w hMul) (P.L 2) (Model.Native.v (k := 2) 0))
      (Model.Native.v (k := 2) 1))
    hst9 hW9 (by exact htele) (by exact hty2) (by exact hrL.mono ((hx7.trans hx8).trans hx9)) (by exact hrR) hholds
  have hW10 := hst9.vworld_mono hW9 hx10
  have hx1_10 := (((((hx15.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)
  obtain ⟨G11, hst11, hx11, hCong⟩ := congruence_closedCheck hst10 hW10 (cfootprint_of_vext hfootOp hx1_10) hheadOp
    (hrN.mono ((hx2.trans hx3).trans (hx4.trans (hx4n.trans hx10)))) hcall
  exact ⟨G11, hst11, hx1_10.trans hx11, ⟨hB, hStep, hCong⟩⟩

/-- `Verifier.shift_right` (`native.rs:655-668`) yields `ShrSchC P hOp hDiv`. -/
theorem verifier_shift_right_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op div : U32} {hOp hDiv : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hfootDiv : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ div)
    (hheadOp : DenotesHead L op 0 hOp) (hheadDiv : DenotesHead L div 0 hDiv)
    (hcall : native.Verifier.shift_right v op div = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ ShrSchC P hOp hDiv := by
  unfold native.Verifier.shift_right at hcall
  obtain ⟨⟨nat, v1⟩, hnat, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨o, v2⟩, hbase, hcall⟩ := bind_eq_ok hcall
  cases o with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u =>
  obtain ⟨hst1, hx1, hrN⟩ := v_nat (ps := List.nil) (Γ := .nil) hst hW ⟨List.nodup_nil, by simp⟩ hnat
  have hW1 := hst.vworld_mono hW hx1
  obtain ⟨G2, hst2, hx2, hB⟩ := verifier_base_sound (rhs := none) hst1 hW1 (cfootprint_of_vext hfootOp hx1) hheadOp
    hbase
  have hW2 := hst1.vworld_mono hW1 hx2
  obtain ⟨⟨⟨px, x⟩, v3⟩, hh1, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨⟨py, y⟩, v4⟩, hh2, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨sy, v5⟩, hsy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨hst3, hx3, -, -, hplt, hrX⟩ :=
    v_hole (ps := List.nil) (Γ := .nil) (D := P.N) hst2 hW2 ⟨List.nodup_nil, by simp⟩ hh1
  have hW3 := hst2.vworld_mono hW2 hx3
  obtain ⟨hst4, hx4, -, hpy, hplt2, hrY⟩ :=
    v_hole (ps := ([px] : List U32)) (Γ := tele1 P.N) (D := P.N) hst3 hW3 ⟨by simp, by simpa using hplt⟩ hh2
  have hW4 := hst3.vworld_mono hW3 hx4
  have hrX4 : VRead L v4 g K₀ ([px, py] : List U32) (tele2 P.N P.N) x (Model.Native.v (k := 2) 0) :=
    VRead.wk (hrX.mono hx4) hpy hplt2 (ctxOK_tele1 L P)
  obtain ⟨hst5, hx5, hrSY⟩ := v_succ hst4 hW4 hrY hsy
  have hW5 := hst4.vworld_mono hW4 hx5
  have hx15 := (((hx1.trans hx2).trans hx3).trans hx4).trans hx5
  obtain ⟨⟨lhs, v6⟩, hl, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨xy, v7⟩, hxy, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨two, v8⟩, hlit, hcall⟩ := bind_eq_ok hcall
  obtain ⟨⟨rhs, v9⟩, hr, hcall⟩ := bind_eq_ok hcall
  simp only [lift, bind_ok] at hcall
  obtain ⟨⟨o1, v10⟩, hholds, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u1 =>
  obtain ⟨⟨o2, v11⟩, hcong, hcall⟩ := bind_eq_ok hcall
  cases o2 with
  | none => cases (Prod.mk.inj (Result.ok_injective hcall)).1
  | some u2 =>
  obtain ⟨hst6, hx6, hrL⟩ := v_app2 hst5 hW5 (cfootprint_of_vext hfootOp hx15) hheadOp (hrX4.mono hx5) hrSY hl
  have hW6 := hst5.vworld_mono hW5 hx6
  obtain ⟨hst7, hx7, hrXY⟩ := v_app2 hst6 hW6 (cfootprint_of_vext hfootOp (hx15.trans hx6)) hheadOp
    (hrX4.mono (hx5.trans hx6)) (hrY.mono (hx5.trans hx6)) hxy
  have hW7 := hst6.vworld_mono hW6 hx7
  obtain ⟨hst8, hx8, hrTwo⟩ := v_lit (ps := ([px, py] : List U32)) (Γ := tele2 P.N P.N) hst7 hW7
    ⟨List.nodup_cons.mpr ⟨by simpa [eq_comm] using hpy, List.nodup_singleton _⟩, by
      intro q hq; simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact Nat.lt_of_lt_of_le hplt (hx4.trans ((hx5.trans hx6).trans hx7)).nextLe
      · exact Nat.lt_of_lt_of_le hplt2 ((hx5.trans hx6).trans hx7).nextLe⟩ hlit
  have hW8 := hst7.vworld_mono hW7 hx8
  obtain ⟨hst9, hx9, hrR⟩ := v_app2 hst8 hW8 (cfootprint_of_vext hfootDiv (((hx15.trans hx6).trans hx7).trans hx8))
    hheadDiv (hrXY.mono hx8) hrTwo hr
  have hW9 := hst8.vworld_mono hW8 hx9
  have hx4n := (((hx5.trans hx6).trans hx7).trans hx8).trans hx9
  have hx3n := hx4.trans hx4n
  have hpxn : px.val < v9.next.val := Nat.lt_of_lt_of_le hplt hx3n.nextLe
  have hpyn : py.val < v9.next.val := Nat.lt_of_lt_of_le hplt2 hx4n.nextLe
  have hrNn := hrN.mono ((hx2.trans hx3).trans hx3n)
  have htele : VTeles L v9 g K₀ ([(px, nat), (py, nat)] : List (U32 × U32)) (tele2 P.N P.N) :=
    VTeles.snoc (VTeles.snoc VTeles.nil (by simp) hpxn hrNn) (by simpa using hpy) hpyn
      (VRead.wk hrNn (by simp) hpxn (ctxOK_nil L))
  have hty2 : VRead L v9 g K₀ ([px, py] : List U32) (tele2 P.N P.N) nat P.N :=
    VRead.wk (VRead.wk hrNn (by simp) hpxn (ctxOK_nil L)) (by simpa using hpy) hpyn (ctxOK_tele1 L P)
  obtain ⟨G10, hst10, hx10, hStep⟩ := holds_closedCheck (Γ := tele2 P.N P.N) (T := P.N)
    (lhsE := ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0) (P.S (Model.Native.v (k := 2) 1)))
    (rhsE := ap₂ (Model.Native.w hDiv) (ap₂ (Model.Native.w hOp) (Model.Native.v (k := 2) 0)
      (Model.Native.v (k := 2) 1)) (P.L 2))
    hst9 hW9 (by exact htele) (by exact hty2) (by exact hrL.mono ((hx7.trans hx8).trans hx9)) (by exact hrR) hholds
  have hW10 := hst9.vworld_mono hW9 hx10
  have hx1_10 := (((((hx15.trans hx6).trans hx7).trans hx8).trans hx9).trans hx10)
  obtain ⟨G11, hst11, hx11, hCong⟩ := congruence_closedCheck hst10 hW10 (cfootprint_of_vext hfootOp hx1_10) hheadOp
    (hrN.mono ((hx2.trans hx3).trans (hx4.trans (hx4n.trans hx10)))) hcong
  have hW11 := hst10.vworld_mono hW10 hx11
  obtain ⟨G12, hst12, hx12, hDivCong⟩ := congruence_closedCheck hst11 hW11
    (cfootprint_of_vext hfootDiv (hx1_10.trans hx11)) hheadDiv
    (hrN.mono ((hx2.trans hx3).trans (hx4.trans ((hx4n.trans hx10).trans hx11)))) hcall
  exact ⟨G12, hst12, (hx1_10.trans hx11).trans hx12, ⟨hB, hStep, hCong, hDivCong⟩⟩

end Layered.Stateful.Native
