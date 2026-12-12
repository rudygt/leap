import Layered.Stateful.Native.PrimRec

/-!
# Native Arithmetic Verifier Bridge — Decidability, `dite`, Fuel Recursion, `div`, and `mod`

Mechanical builder and schema-verifier soundness lemmas connecting:
- `native.Logic` / `Verifier.{dite_schemas, decides, decides_bool, decides_le}` to
  `Model.Native.{LogicHeads, DiteSchC, DecSchC, DecBoolSchC}` (`theory/Model/Native/Decide.lean`);
- `native.Fuel` / `native.Recursion` / `Verifier.{fuel_schemas, fuel_entry_branch_schemas,
  fuel_entry_schemas, fuel_step_branch_schemas, fuel_step_schemas, fuel_recursion,
  mod_branch_schemas, mod_unfold_schemas, modulo}` to `Model.Native.{FuelHeads, RecHeads,
  FuelSchC, RecSchC, ModSchC}` (`theory/Model/Native/FuelRec.lean`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

/-! ### 1. Head-coupling structures (`LogicMatch`, `FuelMatch`, `RecMatch`) -/

/-- Coupling of `native.Logic` handles to `Model.Native.LogicHeads L.E` (`dite` at level `1`,
the remaining 5 heads at level `0`), all inside `CFootprint`. -/
structure LogicMatch (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (l : native.Logic) (Lh : LogicHeads L.E) : Prop where
  footDite : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ l.dite
  footDecidable : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ l.decidable
  footIntro : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ l.intro
  footFalse : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ l.false_
  footReflects : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ l.reflects
  footReflDec : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ l.reflects_decide
  dite : DenotesHead L l.dite 1 Lh.dite
  decidable : DenotesHead L l.decidable 0 Lh.decidable
  intro : DenotesHead L l.intro 0 Lh.intro
  false_ : DenotesHead L l.false_ 0 Lh.false_
  reflects : DenotesHead L l.reflects 0 Lh.reflects
  reflectsDecide : DenotesHead L l.reflects_decide 0 Lh.reflectsDecide

/-- Coupling of `native.Fuel` handles to `Model.Native.FuelHeads L.E` (all at level `0`). -/
structure FuelMatch (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (f : native.Fuel) (Fh : FuelHeads L.E) : Prop where
  footLe : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ f.le
  footDecLe : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ f.dec_le
  footSub : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ f.sub
  footLtSucc : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ f.lt_succ_self
  footLemma : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ f.«lemma»
  le : DenotesHead L f.le 0 Fh.le
  decLe : DenotesHead L f.dec_le 0 Fh.decLe
  sub : DenotesHead L f.sub 0 Fh.sub
  ltSuccSelf : DenotesHead L f.lt_succ_self 0 Fh.ltSuccSelf
  «lemma» : DenotesHead L f.«lemma» 0 Fh.«lemma»

/-- Coupling of `native.Recursion` handles to `Model.Native.RecHeads L.E`. -/
structure RecMatch (v : native.Verifier) (g : GenContextC) (K₀ : U32 → Prop)
    (L : LogicalWorld) (r : native.Recursion) (Rh : RecHeads L.E) : Prop where
  footGo : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ r.go
  footEntry : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ r.entry
  go : DenotesHead L r.go 0 Rh.go
  entry : DenotesHead L r.entry 0 Rh.entry
  divEq : Rh.division = r.division

theorem LogicMatch.of_vext {v w : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {l : native.Logic} {Lh : LogicHeads L.E}
    (h : LogicMatch v g K₀ L l Lh) (hext : VExt v w) : LogicMatch w g K₀ L l Lh :=
  ⟨cfootprint_of_vext h.footDite hext, cfootprint_of_vext h.footDecidable hext,
   cfootprint_of_vext h.footIntro hext, cfootprint_of_vext h.footFalse hext,
   cfootprint_of_vext h.footReflects hext, cfootprint_of_vext h.footReflDec hext,
   h.dite, h.decidable, h.intro, h.false_, h.reflects, h.reflectsDecide⟩

theorem FuelMatch.of_vext {v w : native.Verifier} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {f : native.Fuel} {Fh : FuelHeads L.E}
    (h : FuelMatch v g K₀ L f Fh) (hext : VExt v w) : FuelMatch w g K₀ L f Fh :=
  ⟨cfootprint_of_vext h.footLe hext, cfootprint_of_vext h.footDecLe hext,
   cfootprint_of_vext h.footSub hext, cfootprint_of_vext h.footLtSucc hext,
   cfootprint_of_vext h.footLemma hext,
   h.le, h.decLe, h.sub, h.ltSuccSelf, h.«lemma»⟩

/-! ### 2. Logic / decidability builders and schema verifiers -/

theorem v_not {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p i : U32} {pE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh)
    (hp : VRead L v g K₀ ps Γ p pE)
    (hcall : native.Verifier.not v l p = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Lh.not pE) := by
  sorry

theorem v_decidable {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p i : U32} {pE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh)
    (hp : VRead L v g K₀ ps Γ p pE)
    (hcall : native.Verifier.decidable v l p = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Lh.dec pE) := by
  sorry

theorem v_dite {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p d t e i : U32} {pE dE tE eE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh)
    (hp : VRead L v g K₀ ps Γ p pE) (hd : VRead L v g K₀ ps Γ d dE)
    (ht : VRead L v g K₀ ps Γ t tE) (he : VRead L v g K₀ ps Γ e eE)
    (hcall : native.Verifier.dite v l p d t e = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Lh.diteNat P pE dE tE eE) := by
  sorry

theorem v_cdite {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {p d x y i : U32} {pE dE xE yE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh)
    (hp : VRead L v g K₀ ps Γ p pE) (hd : VRead L v g K₀ ps Γ d dE)
    (hx : VRead L v g K₀ ps Γ x xE) (hy : VRead L v g K₀ ps Γ y yE)
    (hcall : native.Verifier.cdite v l p d x y = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Lh.cditeNat P pE dE xE yE) := by
  sorry

theorem v_intro_refl {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh) :
    (∀ p b r i pE bE rE, VRead L v g K₀ ps Γ p pE → VRead L v g K₀ ps Γ b bE →
      VRead L v g K₀ ps Γ r rE → native.Verifier.intro v l p b r = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Lh.introApp pE bE rE)) ∧
    (∀ b p i bE pE, VRead L v g K₀ ps Γ b bE → VRead L v g K₀ ps Γ p pE →
      native.Verifier.reflects v l b p = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Lh.reflApp bE pE)) ∧
    (∀ p d i pE dE, VRead L v g K₀ ps Γ p pE → VRead L v g K₀ ps Γ d dE →
      native.Verifier.reflects_decide v l p d = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Lh.reflDecApp pE dE)) := by
  sorry

theorem v_eq {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    {eq α x y i : U32} {eqH : Expr L.ζ 0 0} {αE xE yE : Expr L.ζ 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ eq)
    (hhead : DenotesHead L eq 1 eqH)
    (hα : VRead L v g K₀ ps Γ α αE) (hx : VRead L v g K₀ ps Γ x xE) (hy : VRead L v g K₀ ps Γ y yE)
    (hcall : native.Verifier.eq v eq α x y = Result.ok (i, w)) :
    VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (ap (Model.Native.w eqH) ([αE, xE, yE])) := by
  sorry

/-- `Verifier.dite_schemas` (`native.rs:766-825`) yields `DiteSchC P B Lh`. -/
theorem verifier_dite_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh)
    (hcall : native.Verifier.dite_schemas v l = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ DiteSchC P B Lh := by
  sorry

/-- `Verifier.decides` (`native.rs:829-853`) yields `DecSchC P Lh rel decH opH` for either
`Relation.Le f` (`F.leApp`) or `Relation.Eq x` (`X.eqNat P`). -/
theorem verifier_decides_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {rel : native.Relation} {d op : U32}
    {relE : ∀ {n}, Expr L.ζ 0 n → Expr L.ζ 0 n → Expr L.ζ 0 n} {dH opH : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh)
    (hrel : ∀ {G₀ : Ghost} {v' w' ps Γ a b i aE bE}, VExt v v' → VState G₀ Δ v' →
      VRead L v' g K₀ ps Γ a aE → VRead L v' g K₀ ps Γ b bE →
      native.Verifier.relation v' rel a b = Result.ok (i, w') →
      VState G₀ Δ w' ∧ VExt v' w' ∧ VRead L w' g K₀ ps Γ i (relE aE bE))
    (hfootD : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ d)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hheadD : DenotesHead L d 0 dH) (hheadOp : DenotesHead L op 0 opH)
    (hcall : native.Verifier.decides v l rel d op = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ DecSchC P Lh relE dH opH := by
  sorry

/-- `Verifier.decides_bool` (`native.rs:869-895`) yields `DecBoolSchC B Lh eqH decEqBoolH`. -/
theorem verifier_decides_bool_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {eq decEqBool : U32} {eqH decH : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hL : LogicMatch v g K₀ L l Lh)
    (hfootEq : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ eq)
    (hfootDec : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ decEqBool)
    (hheadEq : DenotesHead L eq 1 eqH) (hheadDec : DenotesHead L decEqBool 0 decH)
    (hcall : native.Verifier.decides_bool v l eq decEqBool = Result.ok (some (), w)) :
    ∃ G' B, Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧ DecBoolSchC B Lh eqH decH := by
  sorry

/-- `Verifier.decides_le` (`native.rs:960-965`): looks up `"Nat.ble"` in `c` and combines
`dite_schemas` + `decides` for `Relation.Le f`. -/
theorem verifier_decides_le_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {c : native.Closure}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh)
    (hclos : ClosureInFootprint v g K₀ c)
    (hcall : native.Verifier.decides_le v l f c = Result.ok (some (), w)) :
    ∃ G' B ble bleH,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      native.Closure.get c (toStr "Nat.ble") = Result.ok (some ble) ∧
      DenotesHead L ble 0 bleH ∧
      DiteSchC P B Lh ∧ DecSchC P Lh (fun a b => Fh.leApp a b) Fh.decLe bleH := by
  sorry

/-! ### 3. Fuel builders and `div` / `mod` schema verifiers -/

theorem v_fuel_builders {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E} {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hF : FuelMatch v g K₀ L f Fh) :
    (∀ a b i aE bE, VRead L v g K₀ ps Γ a aE → VRead L v g K₀ ps Γ b bE →
      native.Verifier.le v f a b = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Fh.leApp aE bE)) ∧
    (∀ a b i aE bE, VRead L v g K₀ ps Γ a aE → VRead L v g K₀ ps Γ b bE →
      native.Verifier.lt v f a b = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Fh.ltApp P aE bE)) ∧
    (∀ x i xE, VRead L v g K₀ ps Γ x xE →
      native.Verifier.lt_succ_self v f x = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Fh.ltSuccApp xE)) ∧
    (∀ (args : Array U32 6#usize) i xE yE fuE hyE hleE hE,
      VRead L v g K₀ ps Γ (args.val[0]'(by rw [args.property]; decide)) xE →
      VRead L v g K₀ ps Γ (args.val[1]'(by rw [args.property]; decide)) yE →
      VRead L v g K₀ ps Γ (args.val[2]'(by rw [args.property]; decide)) fuE →
      VRead L v g K₀ ps Γ (args.val[3]'(by rw [args.property]; decide)) hyE →
      VRead L v g K₀ ps Γ (args.val[4]'(by rw [args.property]; decide)) hleE →
      VRead L v g K₀ ps Γ (args.val[5]'(by rw [args.property]; decide)) hE →
      native.Verifier.fuel_lemma v f args = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Fh.lemmaApp xE yE fuE hyE hleE hE)) := by
  sorry

theorem v_rec_builders {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    {ps : List U32} {Γ : Metalean.Ctx L.ζ 0 0 ps.length}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hR : RecMatch v g K₀ L r Rh) :
    (∀ x i xE, VRead L v g K₀ ps Γ x xE → native.Verifier.base_case v r x = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Rh.baseApp P xE)) ∧
    (∀ e i eE, VRead L v g K₀ ps Γ e eE → native.Verifier.step v r e = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Rh.stepApp P eE)) ∧
    (∀ x y i xE yE, VRead L v g K₀ ps Γ x xE → VRead L v g K₀ ps Γ y yE →
      native.Verifier.on_positive v f r x y = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Fh.onPositive P Rh xE yE)) ∧
    (∀ x y i xE yE, VRead L v g K₀ ps Γ x xE → VRead L v g K₀ ps Γ y yE →
      native.Verifier.on_zero v f l r x y = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Fh.onZero P Lh Rh xE yE)) ∧
    (∀ y x i yE xE, VRead L v g K₀ ps Γ y yE → VRead L v g K₀ ps Γ x xE →
      native.Verifier.on_short v f l r y x = Result.ok (i, w) →
      VState G Δ w ∧ VExt v w ∧ VRead L w g K₀ ps Γ i (Fh.onShort P Lh Rh yE xE)) := by
  sorry

/-- `Verifier.fuel_schemas` (`native.rs:926-957`) yields `FuelSchC P Fh`. -/
theorem verifier_fuel_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {f : native.Fuel} {Fh : FuelHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl) (hF : FuelMatch v g K₀ L f Fh)
    (hcall : native.Verifier.fuel_schemas v f = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ FuelSchC P Fh := by
  sorry

/-- `Verifier.fuel_entry_schemas` (`native.rs:1030-1058`) checks the 3 entry unfold/branch-type schemas. -/
theorem verifier_fuel_entry_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hR : RecMatch v g K₀ L r Rh)
    (hcall : native.Verifier.fuel_entry_schemas v f l r = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N (ap₂ (Model.Native.w Rh.entry) (Model.Native.v 0) (Model.Native.v 1))
        (Lh.diteNat P (Fh.leApp (P.L 1) (Model.Native.v 1)) (ap₂ (Model.Native.w Fh.decLe) (P.L 1) (Model.Native.v 1))
          (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1))
          (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1))) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Fh.leApp (P.L 1) (Model.Native.v 1)) P.N)
        (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1))
        (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (P.L 1) (Model.Native.v 1))) P.N)
        (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1))
        (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) := by
  sorry

/-- `Verifier.fuel_entry_branch_schemas` (`native.rs:1061-1086`) checks the 2 entry branch-beta schemas. -/
theorem verifier_fuel_entry_branch_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hR : RecMatch v g K₀ L r Rh)
    (hcall : native.Verifier.fuel_entry_branch_schemas v f l r = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele3 P.N P.N (Fh.leApp (P.L 1) (Model.Native.v 1))) P.N
        (.app (Fh.onPositive P Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Rh.goApp (Model.Native.v 1) (Model.Native.v 2) (P.S (Model.Native.v 0)) (Model.Native.v 0)
          (Fh.ltSuccApp (Model.Native.v 0))) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (P.L 1) (Model.Native.v 1)))) P.N
        (.app (Fh.onZero P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Rh.baseApp P (Model.Native.v 0)) := by
  sorry

/-- `Verifier.fuel_step_schemas` (`native.rs:1089-1116`) checks the 3 step unfold/branch-type schemas. -/
theorem verifier_fuel_step_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hR : RecMatch v g K₀ L r Rh)
    (hcall : native.Verifier.fuel_step_schemas v f l r = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (Fh.stepTele P) P.N
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (P.S (Model.Native.v 2)) (Model.Native.v 3) (Model.Native.v 4))
        (Lh.diteNat P (Fh.leApp (Model.Native.v 0) (Model.Native.v 3))
          (ap₂ (Model.Native.w Fh.decLe) (Model.Native.v 0) (Model.Native.v 3))
          (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
          (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 3))) ∧
      ClosedCheck L.E (Fh.stepTele P) (arrow (Fh.leApp (Model.Native.v 0) (Model.Native.v 3)) P.N)
        (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (Model.Native.v 0) (Model.Native.v 1))) P.N)
        (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1))
        (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) := by
  sorry

/-- `Verifier.fuel_step_branch_schemas` (`native.rs:1119-1159`) checks the 4 step branch-beta and
`go`/`step` congruence schemas. -/
theorem verifier_fuel_step_branch_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {r : native.Recursion} {Rh : RecHeads L.E}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh) (hR : RecMatch v g K₀ L r Rh)
    (hcall : native.Verifier.fuel_step_branch_schemas v f l r = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E ((Fh.stepTele P).snoc (Fh.leApp (Model.Native.v 0) (Model.Native.v 3))) P.N
        (.app (Fh.onFits P Rh (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
          (Model.Native.v 5))
        (Rh.stepApp P (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2)
          (ap₂ (Model.Native.w Fh.sub) (Model.Native.v 3) (Model.Native.v 0))
          (Fh.lemmaApp (Model.Native.v 3) (Model.Native.v 0) (Model.Native.v 2) (Model.Native.v 1)
            (Model.Native.v 5) (Model.Native.v 4)))) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 0) (Model.Native.v 1)))) P.N
        (.app (Fh.onShort P Lh Rh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Rh.baseApp P (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele5 P.N (Fh.leApp (P.L 1) (Model.Native.v 0)) P.N P.N
        (Fh.ltApp P (Model.Native.v 3) (Model.Native.v 2))) P.N
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4))
        (Rh.goApp (Model.Native.v 0) (Model.Native.v 1) (Model.Native.v 2) (Model.Native.v 3) (Model.Native.v 4)) ∧
      ClosedCheck L.E (tele1 P.N) P.N (Rh.stepApp P (Model.Native.v 0)) (Rh.stepApp P (Model.Native.v 0)) := by
  sorry

/-- `Verifier.fuel_recursion` (`native.rs:1163-1172`) produces `FuelSchC`, `DiteSchC`, `DecSchC`,
and `RecSchC` with `"Nat.sub"` and `"Nat.ble"` extracted from `c`. -/
theorem verifier_fuel_recursion_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {c : native.Closure} {r : native.Recursion} {hEntry : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hclos : ClosureInFootprint v g K₀ c)
    (hfootGo : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ r.go)
    (hfootEntry : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ r.entry)
    (hheadEntry : DenotesHead L r.entry 0 hEntry)
    (hcall : native.Verifier.fuel_recursion v c r = Result.ok (some (), w)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E), ∃ hGo sub ble bleH,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      native.Closure.get c (toStr "Nat.sub") = Result.ok (some sub) ∧ DenotesHead L sub 0 Fh.sub ∧
      native.Closure.get c (toStr "Nat.ble") = Result.ok (some ble) ∧ DenotesHead L ble 0 bleH ∧
      FuelSchC P Fh ∧ DiteSchC P B Lh ∧
      DecSchC P Lh (fun a b => Fh.leApp a b) Fh.decLe bleH ∧
      RecSchC P Lh Fh ⟨hGo, hEntry, r.division⟩ := by
  sorry

/-- `Verifier.mod_unfold_schemas` (`native.rs:1196-1216`) checks `zeroUnfold`, `succUnfold`,
and `diteCongr` of `ModSchC`. -/
theorem verifier_mod_unfold_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {core1 op : U32} {hCore hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh)
    (hfootCore : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ core1)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hheadCore : DenotesHead L core1 0 hCore) (hheadOp : DenotesHead L op 0 hOp)
    (hunf : native.Verifier.mod_unfold_schemas v f l core1 op = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele1 P.N) P.N (ap₂ (Model.Native.w hOp) P.Z (Model.Native.v 0)) P.Z ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N (ap₂ (Model.Native.w hOp) (P.S (Model.Native.v 0)) (Model.Native.v 1))
        (ModHeads.modBranch P Lh Fh hCore (P.S (Model.Native.v 0)) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) P.N
        (ModHeads.modBranch P Lh Fh hCore (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modBranch P Lh Fh hCore (Model.Native.v 0) (Model.Native.v 1)) := by
  sorry

/-- `Verifier.mod_branch_schemas` (`native.rs:1219-1253`) checks `onTrueType`, `onFalseType`,
`onTrueBeta`, and `onFalseBeta` of `ModSchC`. -/
theorem verifier_mod_branch_schemas_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {l : native.Logic} {Lh : LogicHeads L.E} {f : native.Fuel} {Fh : FuelHeads L.E}
    {core1 : U32} {hCore : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hL : LogicMatch v g K₀ L l Lh) (hF : FuelMatch v g K₀ L f Fh)
    (hfootCore : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ core1)
    (hheadCore : DenotesHead L core1 0 hCore)
    (hbr : native.Verifier.mod_branch_schemas v f l core1 = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Fh.leApp (Model.Native.v 1) (Model.Native.v 0)) P.N)
        (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele2 P.N P.N) (arrow (Lh.not (Fh.leApp (Model.Native.v 1) (Model.Native.v 0))) P.N)
        (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1))
        (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Fh.leApp (Model.Native.v 1) (Model.Native.v 0))) P.N
        (.app (ModHeads.modFits Fh hCore (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (ap₂ (Model.Native.w hCore) (Model.Native.v 0) (Model.Native.v 1)) ∧
      ClosedCheck L.E (tele3 P.N P.N (Lh.not (Fh.leApp (Model.Native.v 1) (Model.Native.v 0)))) P.N
        (.app (ModHeads.modShort Lh Fh (Model.Native.v 0) (Model.Native.v 1)) (Model.Native.v 2))
        (Model.Native.v 0) := by
  sorry

/-- `Verifier.modulo` (`native.rs:1256-1266`) combines `fuel_recursion`, `congruence`,
`mod_unfold_schemas`, and `mod_branch_schemas` into all `VerifiedClosed.mod` premises. -/
theorem verifier_modulo_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hfootOp : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ op)
    (hheadOp : DenotesHead L op 0 hOp)
    (hclos : ClosureInFootprint v g K₀ c)
    (hcall : native.Verifier.modulo v op c = Result.ok (some (), w)) :
    ∃ G' B, ∃ (Lh : LogicHeads L.E) (Fh : FuelHeads L.E), ∃ hGo hCore sub ble bleH,
      Bl = some B ∧ VState G' Δ w ∧ VExt v w ∧
      native.Closure.get c (toStr "Nat.sub") = Result.ok (some sub) ∧ DenotesHead L sub 0 Fh.sub ∧
      native.Closure.get c (toStr "Nat.ble") = Result.ok (some ble) ∧ DenotesHead L ble 0 bleH ∧
      FuelSchC P Fh ∧ DiteSchC P B Lh ∧
      DecSchC P Lh (fun a b => Fh.leApp a b) Fh.decLe bleH ∧
      RecSchC P Lh Fh ⟨hGo, hCore, false⟩ ∧
      ModSchC P Lh Fh hOp hCore := by
  sorry

end Layered.Stateful.Native
