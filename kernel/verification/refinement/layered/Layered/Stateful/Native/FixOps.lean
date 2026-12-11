import Layered.Stateful.Native.DecideFuel

/-!
# Native Arithmetic Verifier Bridge — `WellFounded.Nat.fix`, `gcd`, and Bitwise Operations

Mechanical builder, operand-reading, and schema-verifier soundness lemmas connecting:
- `native.Fix` / `Verifier.{fix_recursion_schemas, fix_measure_schemas, fix_logic_schemas,
  fix_step_schemas, fix_schemas, fix_common, unfolds_to_fix}` to `Model.Native.{FixHeads,
  FixSchC, UnfoldSchC}` (`theory/Model/Native/NatFix.lean`);
- `native.fix_functional` and `native.bitwise_function` (packed-store `termCell` operand readers);
- `Verifier.{euclid_schemas, gcd, bits_schemas, bits_function_schemas, bitwise}` to
  `Model.Native.{EuclidSchC, BitsHeads, BitsSchC}` (`theory/Model/Native/Ops.lean`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

/-! ### 1. Head-coupling structures (`FixMatch`, `BitsMatch`) -/

/-- Coupling of `native.Fix` handles to `Model.Native.FixHeads L.E` (`sigma`/`mk`/`go` at level
arity `2`, `cases` at `3`, `descent`/`eq` at `1`, remaining 4 heads at `0`), all in `CFootprint`. -/
structure FixMatch (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (x : native.Fix) (Xh : FixHeads L.E) : Prop where
  build ::
  footSigma : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.sigma
  footMk : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.mk
  footCases : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.cases
  footGo : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.go
  footEager : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.eager
  footDescent : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.descent
  footEq : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.eq
  footDecEqNat : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.dec_eq_nat
  footDecEqBool : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.dec_eq_bool
  footBeq : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ x.beq
  sigma : DenotesHead L x.sigma 2 Xh.sigma
  mk : DenotesHead L x.mk 2 Xh.mk
  cases : DenotesHead L x.cases 3 Xh.cases
  go : DenotesHead L x.go 2 Xh.go
  eager : DenotesHead L x.eager 0 Xh.eager
  descent : DenotesHead L x.descent 1 Xh.descent
  eq : DenotesHead L x.eq 1 Xh.eq
  decEqNat : DenotesHead L x.dec_eq_nat 0 Xh.decEqNat
  decEqBool : DenotesHead L x.dec_eq_bool 0 Xh.decEqBool
  beq : DenotesHead L x.beq 0 Xh.beq

/-- Coupling of `native.Bits`'s five extra handles to `Model.Native.BitsHeads L.E` (all at level `0`). -/
structure BitsMatch (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (b : native.Bits) (Bh : BitsHeads L.E) : Prop where
  footMod : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ b.modulo
  footDiv : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ b.div
  footAdd : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ b.add
  footDecide : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ b.decide
  footProof : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ b.proof
  mod : DenotesHead L b.modulo 0 Bh.mod
  div : DenotesHead L b.div 0 Bh.div
  add : DenotesHead L b.add 0 Bh.add
  decide : DenotesHead L b.decide 0 Bh.decide
  proof : DenotesHead L b.proof 0 Bh.proof

theorem FixMatch.of_vext {v w : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {x : native.Fix} {Xh : FixHeads L.E}
    (h : FixMatch v g K₀ L x Xh) (hext : VExt v w) : FixMatch w g K₀ L x Xh :=
  .build (cfootprint_of_vext h.footSigma hext) (cfootprint_of_vext h.footMk hext)
    (cfootprint_of_vext h.footCases hext) (cfootprint_of_vext h.footGo hext)
    (cfootprint_of_vext h.footEager hext) (cfootprint_of_vext h.footDescent hext)
    (cfootprint_of_vext h.footEq hext) (cfootprint_of_vext h.footDecEqNat hext)
    (cfootprint_of_vext h.footDecEqBool hext) (cfootprint_of_vext h.footBeq hext)
    h.sigma h.mk h.cases h.go h.eager h.descent h.eq h.decEqNat h.decEqBool h.beq

/-! ### 2. `WellFounded.Nat.fix` builders and schema verifiers -/

theorem v_fix_builders {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {x : native.Fix} {Xh : FixHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hX : FixMatch v g K₀ L x Xh)
    (hps : ps.Nodup ∧ ∀ p ∈ ps, p.val < v.next.val) :
    (∀ i, native.Verifier.sig v x = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.sig P)) ∧
    (∀ m n i mE nE, VRead L v g K₀ ps Γ m mE → VRead L v g K₀ ps Γ n nE →
      native.Verifier.pair v x m n = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.pair P mE nE)) ∧
    (∀ s i sE, VRead L v g K₀ ps Γ s sE →
      native.Verifier.mu v x s = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.mu P sE)) ∧
    (∀ s i sE, VRead L v g K₀ ps Γ s sE →
      native.Verifier.rec_ty v x f s = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.recTy P Fh sE)) ∧
    (∀ i, native.Verifier.fun_ty v x f = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.funTy P Fh)) ∧
    (∀ e i eE, VRead L v g K₀ ps Γ e eE →
      native.Verifier.eager v x e = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.eagerApp eE)) ∧
    (∀ m n i mE nE, VRead L v g K₀ ps Γ m mE → VRead L v g K₀ ps Γ n nE →
      native.Verifier.eq_nat v x m n = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.eqNat P mE nE)) ∧
    (∀ t a b i tE aE bE, VRead L v g K₀ ps Γ t tE → VRead L v g K₀ ps Γ a aE →
      VRead L v g K₀ ps Γ b bE → native.Verifier.if_true v l x t a b = Result.ok (some i, w) →
      ∃ B, Bl = some B ∧ VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.ifTrue P B Lh tE aE bE)) ∧
    (∀ m i mE, VRead L v g K₀ ps Γ m mE →
      native.Verifier.start v x f m = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.start P Fh mE)) ∧
    (∀ op i opH, CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op →
      DenotesHead L op 0 opH → native.Verifier.op_lam v x f op = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.opLam P Fh opH)) ∧
    (∀ gv i gE, VRead L v g K₀ ps Γ gv gE →
      native.Verifier.go_lam v x f gv = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.goLam P Fh gE)) ∧
    (∀ gv i gE, VRead L v g K₀ ps Γ gv gE →
      native.Verifier.step_lam v x f gv = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Xh.stepLam P Fh gE)) := by
  sorry

/-- `Verifier.fix_recursion_schemas` (`native.rs:1470-1519`, 5 schemas). -/
theorem verifier_fix_recursion_schemas_sound {v w : native.Verifier} {G : Ghost}
    {Δ : Layered.Nbe.Ctx} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hF : FuelMatch v g K₀ L f Fh) (hX : FixMatch v g K₀ L x Xh)
    (hcall : native.Verifier.fix_recursion_schemas v f x = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (Xh.fixTele P Fh) P.N
        (Xh.fixGo P (Model.Native.v 0) (P.S (Model.Native.v 1)) (Model.Native.v 2) (Model.Native.v 3))
        (Model.Native.ap (Model.Native.v 0)
          ([Model.Native.v 2, Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)])) ∧
      ClosedCheck L.E (Xh.fixTele P Fh) (Xh.recTy P Fh (Model.Native.v 2))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (((Xh.fixTele P Fh).snoc (Xh.sig P)).snoc
        (Fh.ltApp P (Xh.mu P (Model.Native.v 4)) (Xh.mu P (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.recursion P Fh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
          ([Model.Native.v 4, Model.Native.v 5]))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 4)
          (Xh.descentApp P (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4) (Model.Native.v 5))) ∧
      ClosedCheck L.E (tele5 P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 1)) (P.S (Model.Native.v 0)))
        (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Xh.mu P (Model.Native.v 1))))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 3)) (Model.Native.v 0))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Xh.descentApp P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N (Xh.sig P) (Fh.ltApp P (Xh.mu P (Model.Native.v 2)) (Model.Native.v 1))) P.N
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Xh.fixGo P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) := by
  sorry

/-- `Verifier.fix_measure_schemas` (`native.rs:1522-1557`, 5 schemas). -/
theorem verifier_fix_measure_schemas_sound {v w : native.Verifier} {G : Ghost}
    {Δ : Layered.Nbe.Ctx} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {x : native.Fix} {Xh : FixHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hX : FixMatch v g K₀ L x Xh)
    (hcall : native.Verifier.fix_measure_schemas v l f x = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele2 P.N P.N) (Xh.sig P)
        (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))
        (Xh.pair P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 (Xh.sig P) P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1))
        (Fh.ltApp P (Xh.mu P (Model.Native.v 0)) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N P.N) Model.Native.prop
        (Fh.ltApp P (Xh.mu P (Xh.pair P (Model.Native.v 0) (Model.Native.v 1))) (Model.Native.v 2))
        (Fh.ltApp P (Model.Native.v 0) (Model.Native.v 2)) ∧
      ClosedCheck L.E (tele1 P.N) P.N
        (Xh.eagerApp (Model.Native.v 0))
        (Xh.ifTrue P B Lh (Model.Native.ap₂ (Model.Native.w Xh.beq) (Model.Native.v 0) (Model.Native.v 0))
          (Model.Native.v 0) (Model.Native.v 0)) ∧
      ClosedCheck L.E (tele1 P.N) P.N
        (Xh.eagerApp (Model.Native.v 0)) (Xh.eagerApp (Model.Native.v 0)) := by
  sorry

/-- `Verifier.fix_logic_schemas` (`native.rs:1560-1610`, 8 schemas). -/
theorem verifier_fix_logic_schemas_sound {v w : native.Verifier} {G : Ghost}
    {Δ : Layered.Nbe.Ctx} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hX : FixMatch v g K₀ L x Xh)
    (hcall : native.Verifier.fix_logic_schemas v l x = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele4 Model.Native.prop (Lh.dec (Model.Native.v 0)) P.N P.N) P.N
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3))
        (Lh.cditeNat P (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele2 Model.Native.prop P.N) (Model.Native.arrow (Model.Native.v 0) P.N)
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 Model.Native.prop P.N (Model.Native.v 0)) P.N
        (.app (Model.Native.konst (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Model.Native.v 1) ∧
      ClosedCheck L.E (tele1 Model.Native.prop) Model.Native.prop
        (Lh.not (Model.Native.v 0)) (Lh.not (Model.Native.v 0)) ∧
      ClosedCheck L.E (tele2 P.N P.N) Model.Native.prop
        (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1))
        (Xh.eqNat P (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) Model.Native.prop
        (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1))
        (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 B.B B.B) (Lh.dec (Xh.eqApp B.B (Model.Native.v 0) (Model.Native.v 1)))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1))
        (Model.Native.ap₂ (Model.Native.w Xh.decEqBool) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E tele0 B.bool B.tt B.tt := by
  sorry

/-- `Verifier.fix_step_schemas` (`native.rs:1613-1660`, 4 schemas). -/
theorem verifier_fix_step_schemas_sound {v w : native.Verifier} {G : Ghost}
    {Δ : Layered.Nbe.Ctx} {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld}
    {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hF : FuelMatch v g K₀ L f Fh) (hX : FixMatch v g K₀ L x Xh)
    (hcall : native.Verifier.fix_step_schemas v f x = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Xh.stepLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Xh.pair P (Model.Native.v 1) (Model.Native.v 2), Model.Native.v 3])) ∧
      ClosedCheck L.E (tele4 (Xh.stepTy P Fh) P.N P.N (Xh.recTy P Fh (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) ∧
      ClosedCheck L.E (tele4 (Xh.funTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Xh.goLam P Fh (Model.Native.v 0)) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Xh.fixGo P (Model.Native.v 0) (Xh.eagerApp (P.S (Model.Native.v 1)))
          (Xh.pair P (Model.Native.v 1) (Model.Native.v 2)) (Model.Native.v 3)) ∧
      ClosedCheck L.E (tele4 (Xh.fuelTy P Fh) P.N P.N (Xh.start P Fh (Model.Native.v 1))) P.N
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3]))
        (Model.Native.ap (Model.Native.v 0) ([Model.Native.v 1, Model.Native.v 2, Model.Native.v 3])) := by
  sorry

/-- `Verifier.fix_schemas` (`native.rs:1665-1670`, 0 sorry assembly of its four sub-verifiers)
yields `FixSchC P B Lh Fh Xh`. -/
theorem verifier_fix_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {x : native.Fix} {Xh : FixHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hX : FixMatch v g K₀ L x Xh)
    (hcall : native.Verifier.fix_schemas v l f x = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ FixSchC P B Lh Fh Xh := by
  unfold native.Verifier.fix_schemas at hcall
  obtain ⟨⟨o1, v1⟩, hr1, hcall⟩ := bind_eq_ok hcall
  cases o1 with
  | none => exact nomatch Result.ok_injective hcall
  | some _ =>
    obtain ⟨G1, hst1, hext1, hgoStep, hrecTy, hrecBeta, hrecPrf, hgoCongr⟩ :=
      verifier_fix_recursion_schemas_sound hst hW hF hX hr1
    have hW1 := hst.vworld_mono hW hext1
    obtain ⟨⟨o2, v2⟩, hr2, hcall⟩ := bind_eq_ok hcall
    cases o2 with
    | none => exact nomatch Result.ok_injective hcall
    | some _ =>
      obtain ⟨G2, B, hB, hst2, hext2, hpairCongr, hltCongr, hltMeas, heagerUnf, heagerCongr⟩ :=
        verifier_fix_measure_schemas_sound hst1 hW1 (hL.of_vext hext1) (hF.of_vext hext1) (hX.of_vext hext1) hr2
      have hW2 := hst1.vworld_mono hW1 hext2
      have hext12 := hext1.trans hext2
      obtain ⟨⟨o3, v3⟩, hr3, hcall⟩ := bind_eq_ok hcall
      cases o3 with
      | none => exact nomatch Result.ok_injective hcall
      | some _ =>
        obtain ⟨G3, B', hB', hst3, hext3, hcdite, hconstLam, hconstBeta, hnotTy, heqNat, heqBool, hdecEqBool, htrueTy⟩ :=
          verifier_fix_logic_schemas_sound hst2 hW2 (hL.of_vext hext12) (hX.of_vext hext12) hr3
        rw [hB] at hB'; cases hB'
        have hW3 := hst2.vworld_mono hW2 hext3
        have hext13 := hext12.trans hext3
        obtain ⟨G4, hst4, hext4, hstepBeta, hstepCongr, hgoLamBeta, hfuelCongr⟩ :=
          verifier_fix_step_schemas_sound hst3 hW3 (hF.of_vext hext13) (hX.of_vext hext13) hcall
        exact ⟨G4, B, hB, hst4, hext13.trans hext4,
          ⟨hgoStep, hrecTy, hrecBeta, hrecPrf, hgoCongr,
           hpairCongr, hltCongr, hltMeas, heagerUnf, heagerCongr,
           hcdite, hconstLam, hconstBeta, hnotTy, heqNat, heqBool, hdecEqBool, htrueTy,
           hstepBeta, hstepCongr, hgoLamBeta, hfuelCongr⟩⟩

/-- `Verifier.fix_common` (`native.rs:1693-1718`) extracts `(l, f, x)` from `c` and establishes
`FuelSchC`, `FixSchC`, `DecSchC` (on `eqNat`/`decEqNat`/`beq`), `DiteSchC`, and `DecBoolSchC`. -/
theorem verifier_fix_common_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {c : native.Closure} {l : native.Logic} {f : native.Fuel} {x : native.Fix}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hclos : ClosureInFootprint v g K₀ c)
    (hcall : native.Verifier.fix_common v c = Result.ok (some (l, f, x), w)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E),
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      LogicMatch w g K₀ L l Lh ∧ FuelMatch w g K₀ L f Fh ∧ FixMatch w g K₀ L x Xh ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some x.beq) ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool := by
  sorry

/-- `Verifier.unfolds_to_fix` (`native.rs:1671-1690`): takes an untrusted closed/free-free/in-footprint
hint handle `gv` (from `fix_functional`, whose source row need not be checked monomorphic in advance)
and derives `∃ gE, UnfoldSchC P Fh Xh hOp gE bodyE` directly from the successful `Verifier.holds`
check at empty universe parameters `[]`. -/
theorem verifier_unfolds_to_fix_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {x : native.Fix} {Xh : FixHeads L.E}
    {op gv body : U32} {hOp bodyE : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hF : FuelMatch v g K₀ L f Fh) (hX : FixMatch v g K₀ L x Xh)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hheadOp : DenotesHead L op 0 hOp)
    (hgAv : ∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) gv i)
    (hgNF : ¬ HasFree (natFreeWorld v.en.t v.en.env v.en.known) gv)
    (hgFoot : ∀ c, CTermNames (natFreeWorld v.en.t v.en.env v.en.known).node gv c →
      CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ c)
    (hbody : VRead L v g K₀ List.nil .nil body bodyE)
    (hcall : native.Verifier.unfolds_to_fix v x f op gv body = Result.ok (some (), w)) :
    ∃ (G' : Ghost) (gE : Expr L.ζ 0 0), VState G' Δ w ∧ VExt v w ∧ UnfoldSchC P Fh Xh hOp gE bodyE := by
  sorry

/-! ### 3. Packed-store operand readers (`fix_functional`, `bitwise_function`) -/

/-- Packed-store reading of `native.fix_functional` when `over_function = false` (`gcd`):
given `DeclsMapAgree` and safety of `unary`, extracts a closed, free-variable-free, in-footprint
hint handle `gv` (without claiming `unary` is monomorphic; empty universe parameters are checked
by `verifier_unfolds_to_fix_sound`). -/
theorem fix_functional_closed_read {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {unary gv : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hmap : DeclsMapAgree v.en.env)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ unary)
    (hsafe : ∀ d, (natFreeWorld v.en.t v.en.env v.en.known).decl unary = some d → d.Safe)
    (hcall : native.fix_functional v.en.t v.en.env unary false = Result.ok (some (none, gv))) :
    (∀ i, Avoids (natFreeWorld v.en.t v.en.env v.en.known) gv i) ∧
    ¬ HasFree (natFreeWorld v.en.t v.en.env v.en.known) gv ∧
    (∀ c, CTermNames (natFreeWorld v.en.t v.en.env v.en.known).node gv c →
      CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ c) := by
  sorry

/-- Packed-store reading of `native.fix_functional` when `over_function = true` (`bitwise`)
followed by wrapping `Node.Lam dom functional`: given `DeclsMapAgree` and safety of `unary`,
produces a closed, free-variable-free, in-footprint hint handle `wrapped` (monomorphicity checked
by `verifier_unfolds_to_fix_sound`). -/
theorem fix_functional_wrapped_read {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {unary dom functional wrapped : U32} {t' : term.Terms}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hmap : DeclsMapAgree v.en.env)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ unary)
    (hsafe : ∀ d, (natFreeWorld v.en.t v.en.env v.en.known).decl unary = some d → d.Safe)
    (hcall : native.fix_functional v.en.t v.en.env unary true = Result.ok (some (some dom, functional)))
    (hlam : term.Terms.node v.en.t (.Lam dom functional) = Result.ok (wrapped, t')) :
    let w := { v with en := { v.en with t := t' } }
    VState G Δ w ∧ VExt v w ∧
    (∀ i, Avoids (natFreeWorld w.en.t w.en.env w.en.known) wrapped i) ∧
    ¬ HasFree (natFreeWorld w.en.t w.en.env w.en.known) wrapped ∧
    (∀ c, CTermNames (natFreeWorld w.en.t w.en.env w.en.known).node wrapped c →
      CFootprint (natFreeWorld w.en.t w.en.env w.en.known) g K₀ c) := by
  sorry

/-- Packed-store reading of `native.bitwise_function` (`bitwise`): given `DeclsMapAgree`, safety,
and empty universe parameters of the verified root `op` (checked by `native.verify`), extracts
the closed `Bool → Bool → Bool` operand `fnE : Expr L.ζ 0 0` from `op`'s definition body. -/
theorem bitwise_function_closed_read {v : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op bitwise fn : U32}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hmap : DeclsMapAgree v.en.env)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hsafe : ∀ d, (natFreeWorld v.en.t v.en.env v.en.known).decl op = some d → d.Safe)
    (hparams : ∀ d, (natFreeWorld v.en.t v.en.env v.en.known).decl op = some d → d.params = [])
    (hcall : native.bitwise_function v.en.t v.en.env op bitwise = Result.ok (some fn)) :
    ∃ fnE : Expr L.ζ 0 0, VRead L v g K₀ List.nil .nil fn fnE := by
  sorry

/-! ### 4. `gcd` and `bitwise` (`land`, `lor`, `xor`) schema verifiers -/

/-- `Verifier.euclid_lam` + `Verifier.euclid_schemas` (`native.rs:1750-1800`) yield
`EuclidSchC P Lh Fh Xh hMod hPrf`. -/
theorem verifier_euclid_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {e : native.Euclid} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {hMod hPrf : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L e.l Lh) (hF : FuelMatch v g K₀ L e.f Fh) (hX : FixMatch v g K₀ L e.x Xh)
    (hfootMod : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ e.modulo)
    (hfootPrf : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ e.proof)
    (hModH : DenotesHead L e.modulo 0 hMod) (hPrfH : DenotesHead L e.proof 0 hPrf)
    (hcall : native.Verifier.euclid_schemas v e = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ EuclidSchC P Lh Fh Xh hMod hPrf := by
  sorry

/-- `Verifier.gcd` (`native.rs:1803-1820`) produces all `VerifiedClosed.gcd` schema premises. -/
theorem verifier_gcd_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hmap : DeclsMapAgree v.en.env)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v g K₀ c)
    (hcall : native.Verifier.gcd v op v.en.env c = Result.ok (some (), w)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E),
      ∃ modId beqId hMod hPrf hG,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      native.Closure.get c (toStr "Nat.mod") = Result.ok (some modId) ∧ DenotesHead L modId 0 hMod ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some beqId) ∧ DenotesHead L beqId 0 Xh.beq ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool ∧
      UnfoldSchC P Fh Xh hOp hG (EuclidHeads.lam P Lh Fh Xh hMod hPrf) ∧
      EuclidSchC P Lh Fh Xh hMod hPrf := by
  sorry

/-- Truth table function read from a 4-element `Bool` array (`[f ff ff, f ff tt, f tt ff, f tt tt]`). -/
def tableFn (values : Array Bool 4#usize) (u v : Bool) : Bool :=
  match u, v with
  | false, false => values.val[0]'(by rw [values.property]; decide)
  | false, true  => values.val[1]'(by rw [values.property]; decide)
  | true,  false => values.val[2]'(by rw [values.property]; decide)
  | true,  true  => values.val[3]'(by rw [values.property]; decide)

/-- `Verifier.bits_schemas` + `Verifier.bits_function_schemas` (`native.rs:1890-1975`) yield
`BitsSchC P B Lh Fh Xh Bh fnE (tableFn values)`. -/
theorem verifier_bits_schemas_sound {v v1 w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {b : native.Bits} {Lh : LogicHeads L.E} {Fh : FuelHeads L.E} {Xh : FixHeads L.E}
    {Bh : BitsHeads L.E} {fn : U32} {fnE : Expr L.ζ 0 0} {values : Array Bool 4#usize}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L b.l Lh) (hF : FuelMatch v g K₀ L b.f Fh)
    (hX : FixMatch v g K₀ L b.x Xh) (hB : BitsMatch v g K₀ L b Bh)
    (hfn : VRead L v g K₀ List.nil .nil fn fnE)
    (hsch : native.Verifier.bits_schemas v b = Result.ok (some (), v1))
    (hfnSch : native.Verifier.bits_function_schemas v1 b fn values = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      BitsSchC P B Lh Fh Xh Bh fnE (tableFn values) := by
  sorry

/-- `Verifier.bitwise` (`native.rs:1979-2015`) produces all `VerifiedClosed.bits` schema premises. -/
theorem verifier_bitwise_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {values : Array Bool 4#usize} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hmap : DeclsMapAgree v.en.env)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v g K₀ c)
    (hcall : native.Verifier.bitwise v op v.en.env c values = Result.ok (some (), w)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E) (Xh : FixHeads L.E) (Bh : BitsHeads L.E),
      ∃ beqId modId divId addId fnE hG,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      native.Closure.get c (toStr "Nat.beq") = Result.ok (some beqId) ∧ DenotesHead L beqId 0 Xh.beq ∧
      native.Closure.get c (toStr "Nat.mod") = Result.ok (some modId) ∧ DenotesHead L modId 0 Bh.mod ∧
      native.Closure.get c (toStr "Nat.div") = Result.ok (some divId) ∧ DenotesHead L divId 0 Bh.div ∧
      native.Closure.get c (toStr "Nat.add") = Result.ok (some addId) ∧ DenotesHead L addId 0 Bh.add ∧
      FuelSchC P Fh ∧ FixSchC P B Lh Fh Xh ∧
      DecSchC P Lh (fun a b => Xh.eqNat P a b) Xh.decEqNat Xh.beq ∧
      DiteSchC P B Lh ∧ DecBoolSchC B Lh Xh.eq Xh.decEqBool ∧
      UnfoldSchC P Fh Xh hOp hG (Bh.lam P B Lh Fh Xh fnE) ∧
      BitsSchC P B Lh Fh Xh Bh fnE (tableFn values) := by
  sorry

end Layered.Stateful.Native
