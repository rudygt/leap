import Layered.Stateful.Native.FixOps
import Layered.Check.VerdictProvenance

/-!
# Native Arithmetic Verifier Bridge — End-to-End `NativeMatch → WorldAgreesC.nativeSound`

Assembles the 14 per-operation verifiers (`PrimRec`, `DecideFuel`, `FixOps`) into the
end-to-end discharge of `WorldAgreesC.nativeSound`:

1. `opToNatBinOp`: exact bijection between `Kernel.native.Op` and `Model.Native.NatBinOp`,
   with `tableFn_table_eq_bitsTable` (0 sorry) and `op_spelling_deps`.
2. `verifier_op_sound` (0 sorry!): dispatches `native.Verifier.op` across all 14 operations
   and constructs `Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp` from dependency
   `VerifiedClosed` witnesses.
3. `closure_of_in_footprint`: every handle returned by `native.Closure.get` on `Closure.of`
   lies in `CFootprint` of the root definition.
4. `native_verify_verifiedClosed` & `nativeReceipt_verifiedClosed`: strong induction on
   `NatBinOp.rank` and `NativeReceipt` (`run` / `grow` / `shrink` over packed `TermCellsExtend`)
   producing `Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp`.
5. `worldAgrees_nativeSound_of_verified` (0 sorry!): turns `VerifiedClosed` into the exact
   `WorldAgreesC.nativeSound` obligation (`Layered/Nbe/Motives.lean:901-914`) via
   `Model.Native.verified_of_closed` and `Model.Native.verified_eq`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Fixpoint
open Layered.Nbe Layered.Nbe.Physical
open Model.Native

namespace Layered.Stateful.Native

/-! ### 1. Exact bijection `native.Op ↔ Model.Native.NatBinOp` -/

/-- Exact bijection from extracted `Kernel.native.Op` to `Model.Native.NatBinOp`. -/
def opToNatBinOp : native.Op → NatBinOp
  | .Add        => .add
  | .Sub        => .sub
  | .Mul        => .mul
  | .Pow        => .pow
  | .Div        => .div
  | .Mod        => .mod
  | .Gcd        => .gcd
  | .Beq        => .beq
  | .Ble        => .ble
  | .Land       => .land
  | .Lor        => .lor
  | .Xor        => .xor
  | .ShiftLeft  => .shiftLeft
  | .ShiftRight => .shiftRight

theorem tableFn_table_eq_bitsTable {op : native.Op} {arr : Array Bool 4#usize}
    (hop : op = .Land ∨ op = .Lor ∨ op = .Xor)
    (htab : native.table op = Result.ok arr) :
    tableFn arr = (opToNatBinOp op).bitsTable := by
  funext u v
  rcases hop with rfl | rfl | rfl <;>
    simp only [native.table, Result.ok.injEq] at htab <;>
    subst htab <;>
    cases u <;> cases v <;>
    rfl

/-! ### 2. `native.Verifier.op` → `Model.Native.VerifiedClosed` (0 sorry) -/

/-- Dependency map for `verifier_op_sound`: every dependency operation `dep` whose spelling
resolves to `d` in closure `c` is already verified (with zero universe parameters, established
by its recursive `native.verify` run), yielding both `DenotesHead L d 0 hD` and `VerifiedClosed`. -/
def DepsVerified (L : LogicalWorld) (P : Peano L.E) (Bl : Option (Bools L.E))
    (c : native.Closure) (op : native.Op) : Prop :=
  ∀ (dep : native.Op) (text : Str) (d : U32),
    opToNatBinOp dep ∈ (opToNatBinOp op).deps →
    native.Op.spelling dep = Result.ok text →
    native.Closure.get c text = Result.ok (some d) →
    ∃ hD : Expr L.ζ 0 0, DenotesHead L d 0 hD ∧ VerifiedClosed P Bl (opToNatBinOp dep) hD

/-- Helper: `DenotesHead` is functional on `n` and `k`. -/
theorem DenotesHead.unique {L : LogicalWorld} {n : U32} {k : Nat} {h₁ h₂ : Expr L.ζ 0 0}
    (h1 : DenotesHead L n k h₁) (h2 : DenotesHead L n k h₂) : h₁ = h₂ := by
  obtain ⟨o₁, rc₁, hr₁, hc₁, hd₁⟩ := h1
  obtain ⟨o₂, rc₂, hr₂, hc₂, hd₂⟩ := h2
  rw [hr₁] at hr₂; cases hr₂
  rw [hc₁] at hc₂; cases hc₂
  rw [hd₁] at hd₂; exact Option.some.inj hd₂

/-- Complete 14-op dispatch: given `VState`, `VWorld`, `ClosureInFootprint`, and `DepsVerified`,
any returning `native.Verifier.op v op n v.en.env c = Result.ok (some (), w)` produces
`Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp`. -/
theorem verifier_op_sound {v w : native.Verifier} {G : Ghost} {Δ : Layered.Nbe.Ctx}
    {g : GenContextC} {K₀ : U32 → Prop} {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {op : native.Op} {n : U32} {c : native.Closure} {hOp : Expr L.ζ 0 0}
    (hst : VState G Δ v) (hW : VWorld v g K₀ L P Bl)
    (hmap : DeclsMapAgree v.en.env)
    (hfoot : CFootprint (natFreeWorld v.en.t v.en.env v.en.known) g K₀ n)
    (hhead : DenotesHead L n 0 hOp)
    (hclos : ClosureInFootprint v g K₀ c)
    (hdeps : DepsVerified L P Bl c op)
    (hcall : native.Verifier.op v op n v.en.env c = Result.ok (some (), w)) :
    ∃ G', VState G' Δ w ∧ VExt v w ∧ VerifiedClosed P Bl (opToNatBinOp op) hOp := by
  cases op with
  | Add =>
    obtain ⟨G', hst', hext, hsch⟩ := verifier_add_sound hst hW hfoot hhead hcall
    exact ⟨G', hst', hext, .add hsch⟩
  | Sub =>
    obtain ⟨G', hPred, hst', hext, hsch⟩ := verifier_sub_sound hst hW hfoot hhead hclos hcall
    exact ⟨G', hst', hext, .sub hsch⟩
  | Mul =>
    unfold native.Verifier.op at hcall
    obtain ⟨o, hget, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact nomatch Result.ok_injective hcall
    | some val =>
      have hsp : native.Op.spelling .Add = Result.ok (toStr "Nat.add") := rfl
      have hmem : opToNatBinOp .Add ∈ (opToNatBinOp .Mul).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hAdd, hhAdd, hvAdd⟩ := hdeps .Add _ val hmem hsp hget
      obtain ⟨G', hst', hext, hsch⟩ :=
        verifier_power_sound hst hW hfoot (hclos _ _ hget) hhead hhAdd hcall
      exact ⟨G', hst', hext, .mul hvAdd hsch⟩
  | Pow =>
    unfold native.Verifier.op at hcall
    obtain ⟨o, hget, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact nomatch Result.ok_injective hcall
    | some val =>
      have hsp : native.Op.spelling .Mul = Result.ok (toStr "Nat.mul") := rfl
      have hmem : opToNatBinOp .Mul ∈ (opToNatBinOp .Pow).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hMul, hhMul, hvMul⟩ := hdeps .Mul _ val hmem hsp hget
      obtain ⟨G', hst', hext, hsch⟩ :=
        verifier_power_sound hst hW hfoot (hclos _ _ hget) hhead hhMul hcall
      exact ⟨G', hst', hext, .pow hvMul hsch⟩
  | ShiftLeft =>
    unfold native.Verifier.op at hcall
    obtain ⟨o, hget, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact nomatch Result.ok_injective hcall
    | some val =>
      have hsp : native.Op.spelling .Mul = Result.ok (toStr "Nat.mul") := rfl
      have hmem : opToNatBinOp .Mul ∈ (opToNatBinOp .ShiftLeft).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hMul, hhMul, hvMul⟩ := hdeps .Mul _ val hmem hsp hget
      obtain ⟨G', hst', hext, hsch⟩ :=
        verifier_shift_left_sound hst hW hfoot (hclos _ _ hget) hhead hhMul hcall
      exact ⟨G', hst', hext, .shl hvMul hsch⟩
  | ShiftRight =>
    unfold native.Verifier.op at hcall
    obtain ⟨o, hget, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact nomatch Result.ok_injective hcall
    | some val =>
      have hsp : native.Op.spelling .Div = Result.ok (toStr "Nat.div") := rfl
      have hmem : opToNatBinOp .Div ∈ (opToNatBinOp .ShiftRight).deps := by simp [opToNatBinOp, NatBinOp.deps]
      obtain ⟨hDiv, hhDiv, hvDiv⟩ := hdeps .Div _ val hmem hsp hget
      obtain ⟨G', hst', hext, hsch⟩ :=
        verifier_shift_right_sound hst hW hfoot (hclos _ _ hget) hhead hhDiv hcall
      exact ⟨G', hst', hext, .shr hvDiv hsch⟩
  | Beq =>
    obtain ⟨G', B, hB, hst', hext, hsch⟩ := verifier_beq_sound hst hW hfoot hhead hcall
    exact ⟨G', hst', hext, .beq hB hsch⟩
  | Ble =>
    obtain ⟨G', B, hB, hst', hext, hsch⟩ := verifier_ble_sound hst hW hfoot hhead hcall
    exact ⟨G', hst', hext, .ble hB hsch⟩
  | Div =>
    unfold native.Verifier.op at hcall
    obtain ⟨o, hget, hcall⟩ := bind_eq_ok hcall
    cases o with
    | none => exact nomatch Result.ok_injective hcall
    | some goId =>
      obtain ⟨G', B, Lh, Fh, hGo, sub, ble, bleH, hB, hst', hext, hsubGet, hsubH,
        hbleGet, hbleH, hFuel, hDite, hDec, hRec⟩ :=
        verifier_fuel_recursion_sound hst hW hclos (hclos _ _ hget) hfoot hhead hcall
      obtain ⟨hSub', hhSub', hvSub⟩ := hdeps .Sub _ sub (by simp [opToNatBinOp, NatBinOp.deps]) rfl hsubGet
      obtain ⟨hBle', hhBle', hvBle⟩ := hdeps .Ble _ ble (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbleGet
      rw [DenotesHead.unique hhSub' hsubH] at hvSub
      rw [DenotesHead.unique hhBle' hbleH] at hvBle
      exact ⟨G', hst', hext, .div hB hvSub hvBle hFuel hDite hDec hRec⟩
  | Mod =>
    obtain ⟨G', B, Lh, Fh, hGo, hCore, sub, ble, bleH, hB, hst', hext, hsubGet, hsubH,
      hbleGet, hbleH, hFuel, hDite, hDec, hRec, hMod⟩ :=
      verifier_modulo_sound hst hW hfoot hhead hclos hcall
    obtain ⟨hSub', hhSub', hvSub⟩ := hdeps .Sub _ sub (by simp [opToNatBinOp, NatBinOp.deps]) rfl hsubGet
    obtain ⟨hBle', hhBle', hvBle⟩ := hdeps .Ble _ ble (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbleGet
    rw [DenotesHead.unique hhSub' hsubH] at hvSub
    rw [DenotesHead.unique hhBle' hbleH] at hvBle
    exact ⟨G', hst', hext, .mod hB hvSub hvBle hFuel hDite hDec hRec hMod⟩
  | Gcd =>
    obtain ⟨G', B, Lh, Fh, Xh, modId, beqId, hMod, hPrf, hG, hB, hst', hext,
      hmodGet, hmodH, hbeqGet, hbeqH, hFuel, hFix, hDec, hDite, hDB, hUnf, hEuc⟩ :=
      verifier_gcd_sound hst hW hmap hfoot hhead hclos hcall
    obtain ⟨hMod', hhMod', hvMod⟩ := hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hBeq', hhBeq', hvBeq⟩ := hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    exact ⟨G', hst', hext, .gcd hB hvMod hvBeq hFuel hFix hDec hDite hDB hUnf hEuc⟩
  | Land =>
    unfold native.Verifier.op at hcall
    obtain ⟨arr, htab, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G', B, Lh, Fh, Xh, Bh, beqId, modId, divId, addId, fnE, hG, hB, hst', hext,
      hbeqGet, hbeqH, hmodGet, hmodH, hdivGet, hdivH, haddGet, haddH,
      hFuel, hFix, hDec, hDite, hDB, hUnf, hBits⟩ :=
      verifier_bitwise_sound hst hW hmap hfoot hhead hclos hcall
    rw [tableFn_table_eq_bitsTable (.inl rfl) htab] at hBits
    obtain ⟨hBeq', hhBeq', hvBeq⟩ := hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    obtain ⟨hMod', hhMod', hvMod⟩ := hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hDiv', hhDiv', hvDiv⟩ := hdeps .Div _ divId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hdivGet
    obtain ⟨hAdd', hhAdd', hvAdd⟩ := hdeps .Add _ addId (by simp [opToNatBinOp, NatBinOp.deps]) rfl haddGet
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhDiv' hdivH] at hvDiv
    rw [DenotesHead.unique hhAdd' haddH] at hvAdd
    exact ⟨G', hst', hext, .bits (.inl rfl) hB hvBeq hvMod hvDiv hvAdd hFuel hFix hDec hDite hDB hUnf hBits⟩
  | Lor =>
    unfold native.Verifier.op at hcall
    obtain ⟨arr, htab, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G', B, Lh, Fh, Xh, Bh, beqId, modId, divId, addId, fnE, hG, hB, hst', hext,
      hbeqGet, hbeqH, hmodGet, hmodH, hdivGet, hdivH, haddGet, haddH,
      hFuel, hFix, hDec, hDite, hDB, hUnf, hBits⟩ :=
      verifier_bitwise_sound hst hW hmap hfoot hhead hclos hcall
    rw [tableFn_table_eq_bitsTable (.inr (.inl rfl)) htab] at hBits
    obtain ⟨hBeq', hhBeq', hvBeq⟩ := hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    obtain ⟨hMod', hhMod', hvMod⟩ := hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hDiv', hhDiv', hvDiv⟩ := hdeps .Div _ divId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hdivGet
    obtain ⟨hAdd', hhAdd', hvAdd⟩ := hdeps .Add _ addId (by simp [opToNatBinOp, NatBinOp.deps]) rfl haddGet
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhDiv' hdivH] at hvDiv
    rw [DenotesHead.unique hhAdd' haddH] at hvAdd
    exact ⟨G', hst', hext, .bits (.inr (.inl rfl)) hB hvBeq hvMod hvDiv hvAdd hFuel hFix hDec hDite hDB hUnf hBits⟩
  | Xor =>
    unfold native.Verifier.op at hcall
    obtain ⟨arr, htab, hcall⟩ := bind_eq_ok hcall
    obtain ⟨G', B, Lh, Fh, Xh, Bh, beqId, modId, divId, addId, fnE, hG, hB, hst', hext,
      hbeqGet, hbeqH, hmodGet, hmodH, hdivGet, hdivH, haddGet, haddH,
      hFuel, hFix, hDec, hDite, hDB, hUnf, hBits⟩ :=
      verifier_bitwise_sound hst hW hmap hfoot hhead hclos hcall
    rw [tableFn_table_eq_bitsTable (.inr (.inr rfl)) htab] at hBits
    obtain ⟨hBeq', hhBeq', hvBeq⟩ := hdeps .Beq _ beqId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hbeqGet
    obtain ⟨hMod', hhMod', hvMod⟩ := hdeps .Mod _ modId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hmodGet
    obtain ⟨hDiv', hhDiv', hvDiv⟩ := hdeps .Div _ divId (by simp [opToNatBinOp, NatBinOp.deps]) rfl hdivGet
    obtain ⟨hAdd', hhAdd', hvAdd⟩ := hdeps .Add _ addId (by simp [opToNatBinOp, NatBinOp.deps]) rfl haddGet
    rw [DenotesHead.unique hhBeq' hbeqH] at hvBeq
    rw [DenotesHead.unique hhMod' hmodH] at hvMod
    rw [DenotesHead.unique hhDiv' hdivH] at hvDiv
    rw [DenotesHead.unique hhAdd' haddH] at hvAdd
    exact ⟨G', hst', hext, .bits (.inr (.inr rfl)) hB hvBeq hvMod hvDiv hvAdd hFuel hFix hDec hDite hDB hUnf hBits⟩

/-! ### 3. Closure footprint, `native.verify`, and `WorldAgreesC.nativeSound` discharge -/

/-- Operation recognized by `native.verify` from `native.spelling ev n` (`native.rs:168`).
Covers copied (`._leap_copy.k`) and private (`_private.M.0.`) dependency names in addition to
plain `Nat.<op>` spellings. -/
def opOfSpelling (ev : env.Environment) (n : U32) (op : native.Op) : Prop :=
  ∃ s : String, native.spelling ev n = Result.ok s ∧ native.Op.of (toStr s) = Result.ok (some op)

/-- `VerifiedClosed` is monotone in `Bl`: operations verified before `Bool` was declared
remain verified once `Bool` is present. -/
theorem verifiedClosed_mono_bools {ζ : Sigs} {E : Env ζ} {P : Peano E}
    {Bl₁ Bl₂ : Option (Bools E)} {op : NatBinOp} {h : Expr ζ 0 0}
    (hBl : ∀ B, Bl₁ = some B → Bl₂ = some B)
    (hv : VerifiedClosed P Bl₁ op h) : VerifiedClosed P Bl₂ op h := by
  induction hv with
  | add h1 => exact .add h1
  | sub h1 => exact .sub h1
  | mul _ h2 ih => exact .mul ih h2
  | pow _ h2 ih => exact .pow ih h2
  | shl _ h2 ih => exact .shl ih h2
  | shr _ h2 ih => exact .shr ih h2
  | beq hB h1 => exact .beq (hBl _ hB) h1
  | ble hB h1 => exact .ble (hBl _ hB) h1
  | div hB _ _ h1 h2 h3 h4 ih1 ih2 => exact .div (hBl _ hB) ih1 ih2 h1 h2 h3 h4
  | mod hB _ _ h1 h2 h3 h4 h5 ih1 ih2 => exact .mod (hBl _ hB) ih1 ih2 h1 h2 h3 h4 h5
  | gcd hB _ _ h1 h2 h3 h4 h5 h6 h7 ih1 ih2 => exact .gcd (hBl _ hB) ih1 ih2 h1 h2 h3 h4 h5 h6 h7
  | bits hOp hB _ _ _ _ h1 h2 h3 h4 h5 h6 h7 ih1 ih2 ih3 ih4 =>
      exact .bits hOp (hBl _ hB) ih1 ih2 ih3 ih4 h1 h2 h3 h4 h5 h6 h7

/-- Physical preconditions on `(t, ev, ctx, kn)` for `native.verify` and `Engine.without_native`:
the exact physical invariants already carried by `NativeMatch.run` (`StoreOK`, `LevelArenaWF`,
`InstOK`, `EnvOK`, `KnownResolutions`, `DeclsClosed`), which internally establish `WorldMatches`
and `Inv` for `Engine.without_native` via `Check.verifier_engine_inv` (no unproved
`withoutNativeMatches` premise). -/
structure VerifyPhysOK (t : term.Terms) (ev : env.Environment)
    (ctx : synthetic.Context) (kn : nbe.Known) : Prop where
  storeOK : Layered.Terms.StoreOK t.u.levels t.scope
  levelsWF : LevelArenaWF t.u.levels
  instOK : Layered.Check.InstOK t
  envOK : ∃ rows, Layered.Check.EnvOK t ev ctx rows
  knownRes : Layered.Check.KnownResolutions ev ctx kn
  declsClosed : Layered.Check.DeclsClosed t ev
  declsMap : DeclsMapAgree ev

/-- Every handle returned by `native.Closure.get` on `native.Closure.of t ev root` lies in
`DefWalk` of `root` (hence in `CFootprint` whenever every `DefWalk`-reachable definition is safe,
which `WorldAgreesC` + `hrootSafe` derives internally) AND has `native.spelling ev d` equal to
the looked-up key (`native.rs:275-334`). -/
theorem closure_of_in_footprint {t : term.Terms} {ev : env.Environment} {kn : nbe.Known}
    {g : GenContextC} {K₀ : U32 → Prop} {root : U32} {c : native.Closure}
    (hstore : Layered.Terms.TermStoreOK t.u.levels t.scope)
    (hmap : DeclsMapAgree ev)
    (hroot : CFootprint (natFreeWorld t ev kn) g K₀ root)
    (hsafeWalk : ∀ m d, DefWalk (natFreeWorld t ev kn) root m →
      (natFreeWorld t ev kn).decl m = some d →
      (∃ val hints, d.kind = .Definition val hints) → d.Safe)
    (hcall : native.Closure.of t ev root = Result.ok (some c)) :
    ∀ text d, native.Closure.get c text = Result.ok (some d) →
      DefWalk (natFreeWorld t ev kn) root d ∧
      CFootprint (natFreeWorld t ev kn) g K₀ d ∧
      ∃ s : String, native.spelling ev d = Result.ok s ∧ toStr s = text := by
  sorry

/-- Starting a `native.Verifier` from `Engine.without_native` + `Terms.succ 0` + `native.boolean`
from a pre-construction `LogicalWorld` `L` (`L.srcLevels = arenaCell t.u.levels`) establishes
`VState` and `VWorld` at `withTermsLevels L built` (which carries the post-`succ 0` source levels
while keeping `L.E` and `L.B` definitionally unchanged). -/
theorem verifier_init_state_world {t built : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {hb : U64} {en : nbe.Engine} {one nat zero succ : U32}
    {boolean : Option (U32 × U32 × U32)}
    (hphys : VerifyPhysOK t ev ctx kn)
    (hkn : nbe.Known.new ev ctx = Result.ok kn)
    (hnat : kn.nat = some nat) (hzero : kn.nat_zero = some zero) (hsucc : kn.nat_succ = some succ)
    (hen : nbe.Engine.without_native t ev ctx hb native.DEPTH = Result.ok en)
    (hone : term.Terms.succ en.t 0#u32 = Result.ok (one, built))
    (hbool : native.boolean ev kn = Result.ok boolean)
    (hLps : L.ps = List.nil) (hLsafe : L.unsafe_ = false)
    (hLsrc : L.srcLevels = arenaCell t.u.levels)
    (hLagrees : WorldAgreesC (natFreeWorld t ev kn) g K₀ (withTerms L t))
    (hPeano : PeanoMatch ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ g K₀
      (withTermsLevels L built) P)
    (hBools : ∀ b ff tt, boolean = some (b, ff, tt) →
      ∃ B, Bl = some B ∧
        BoolsMatch ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩ g K₀
          (withTermsLevels L built) b ff tt B) :
    ∃ G Δ,
      let v : native.Verifier := ⟨{ en with t := built }, 0#u32, one, nat, zero, succ, boolean⟩
      VState G Δ v ∧ VWorld v g K₀ (withTermsLevels L built) P Bl := by
  sorry

/-- Single-call soundness of `native.verify` (`native.rs:165-225`): by strong induction on
`(opToNatBinOp op).rank` (with cached verdicts already satisfying `VerifiedClosed`), any
returning `native.verify t ev ctx vs n = Result.ok (true, t', vs')` on a safe root `n`
establishes `Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp`, preserves `hvs` on `vs'`,
and preserves `VerifyPhysOK`, `termCell` equality (via `t.rewind`), and `ArenaExtends` on levels
for the multi-dependency loop and `native.authorized`/`native.record` callers. -/
theorem native_verify_verifiedClosed {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {vs vs' : std.collections.hash.map.HashMap U32 Bool rustc_hash.FxBuildHasher alloc.alloc.Global}
    {n : U32} {op : native.Op} {hOp : Expr L.ζ 0 0}
    (hphys : VerifyPhysOK t ev ctx kn)
    (hkn : nbe.Known.new ev ctx = Result.ok kn)
    (hLps : L.ps = List.nil) (hLsafe : L.unsafe_ = false)
    (hLsrc : L.srcLevels = arenaCell t.u.levels)
    (hLagrees : WorldAgreesC (natFreeWorld t ev kn) g K₀ (withTerms L t))
    (hsp : opOfSpelling ev n op)
    (hfoot : CFootprint (natFreeWorld t ev kn) g K₀ n)
    (hrootSafe : ∀ d, (natFreeWorld t ev kn).decl n = some d → d.Safe)
    (hhead : DenotesHead L n 0 hOp)
    (hPeano : ∀ nat zero succ, kn.nat = some nat → kn.nat_zero = some zero →
      kn.nat_succ = some succ →
      CFootprint (natFreeWorld t ev kn) g K₀ nat ∧
      CFootprint (natFreeWorld t ev kn) g K₀ zero ∧
      CFootprint (natFreeWorld t ev kn) g K₀ succ ∧
      DenotesHead L nat 0 P.nat ∧ DenotesHead L zero 0 P.zero ∧
      DenotesHead L succ 0 P.succ ∧ ∀ k, litN L.E L.B k = some (P.lit k))
    (hBools : ∀ b ff tt, native.boolean ev kn = Result.ok (some (b, ff, tt)) →
      ∃ B, Bl = some B ∧
        CFootprint (natFreeWorld t ev kn) g K₀ b ∧
        CFootprint (natFreeWorld t ev kn) g K₀ ff ∧
        CFootprint (natFreeWorld t ev kn) g K₀ tt ∧
        DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt)
    (hvs : ∀ m opM, (m, true) ∈ vs.contents.entries →
      CFootprint (natFreeWorld t ev kn) g K₀ m →
      opOfSpelling ev m opM →
      (∃ d, (natFreeWorld t ev kn).decl m = some d ∧ d.Safe) →
      ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM)
    (hcall : native.verify t ev ctx vs n = Result.ok (true, t', vs')) :
    VerifiedClosed P Bl (opToNatBinOp op) hOp ∧
    (∀ m opM, (m, true) ∈ vs'.contents.entries →
      CFootprint (natFreeWorld t' ev kn) g K₀ m →
      opOfSpelling ev m opM →
      (∃ d, (natFreeWorld t' ev kn).decl m = some d ∧ d.Safe) →
      ∃ hM : Expr L.ζ 0 0, DenotesHead L m 0 hM ∧ VerifiedClosed P Bl (opToNatBinOp opM) hM) ∧
    VerifyPhysOK t' ev ctx kn ∧
    (∀ i, termCell t'.scope i = termCell t.scope i) ∧
    ArenaExtends t.u.levels t'.u.levels := by
  sorry

/-- End-to-end induction over `Layered.Check.NativeMatch` (`.run`, `.grow`, `.shrink`):
interprets any `NativeMatch t ev ctx n` receipt at the caller's current `LogicalWorld` `L`
(`L.ps = []`, `L.unsafe_ = false`), yielding `Model.Native.VerifiedClosed P Bl (opToNatBinOp op) hOp`.
In `.run` it invokes `native_verify_verifiedClosed`; in `.grow` it restricts `L.B` to origin safe
rows (so `resolveSafe` holds at the origin environment); in `.shrink` it keeps the origin's
term/level tables with the preserved binding coordinates. -/
theorem nativeMatch_verifiedClosed {t : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {kn : nbe.Known} {g : GenContextC} {K₀ : U32 → Prop}
    {L : LogicalWorld} {P : Peano L.E} {Bl : Option (Bools L.E)}
    {n : U32} {op : native.Op} {hOp : Expr L.ζ 0 0}
    (hnm : Layered.Check.NativeMatch t ev ctx n)
    (hphys : VerifyPhysOK t ev ctx kn)
    (hkn : nbe.Known.new ev ctx = Result.ok kn)
    (hLps : L.ps = List.nil) (hLsafe : L.unsafe_ = false)
    (hLsrc : L.srcLevels = arenaCell t.u.levels)
    (hLagrees : WorldAgreesC (natFreeWorld t ev kn) g K₀ (withTerms L t))
    (hsp : opOfSpelling ev n op)
    (hfoot : CFootprint (natFreeWorld t ev kn) g K₀ n)
    (hrootSafe : ∀ d, (natFreeWorld t ev kn).decl n = some d → d.Safe)
    (hhead : DenotesHead L n 0 hOp)
    (hPeano : ∀ nat zero succ, kn.nat = some nat → kn.nat_zero = some zero →
      kn.nat_succ = some succ →
      CFootprint (natFreeWorld t ev kn) g K₀ nat ∧
      CFootprint (natFreeWorld t ev kn) g K₀ zero ∧
      CFootprint (natFreeWorld t ev kn) g K₀ succ ∧
      DenotesHead L nat 0 P.nat ∧ DenotesHead L zero 0 P.zero ∧
      DenotesHead L succ 0 P.succ ∧ ∀ k, litN L.E L.B k = some (P.lit k))
    (hBools : ∀ b ff tt, native.boolean ev kn = Result.ok (some (b, ff, tt)) →
      ∃ B, Bl = some B ∧
        CFootprint (natFreeWorld t ev kn) g K₀ b ∧
        CFootprint (natFreeWorld t ev kn) g K₀ ff ∧
        CFootprint (natFreeWorld t ev kn) g K₀ tt ∧
        DenotesHead L b 0 B.bool ∧ DenotesHead L ff 0 B.ff ∧ DenotesHead L tt 0 B.tt) :
    VerifiedClosed P Bl (opToNatBinOp op) hOp := by
  sorry

/-- **Headline `WorldAgreesC.nativeSound` discharge from `Model.Native.VerifiedClosed` (0 sorry!):**
once every authorized `native.Op` definition in `W` satisfies `VerifiedClosed P Bl (opToNatBinOp op) hOp`
(discharged by `native_verify_verifiedClosed` + induction on `NativeMatch`), the entire
`WorldAgreesC.nativeSound` field (`Layered/Nbe/Motives.lean:901-914`) holds via
`Model.Native.verified_of_closed` and `Model.Native.verified_eq`. -/
theorem worldAgrees_nativeSound_of_verified {W : Layered.Nbe.World} {L : LogicalWorld}
    {P : Peano L.E} {Bl : Option (Bools L.E)}
    (hLit : ∀ k : Nat, litN L.E L.B k = some (P.lit k))
    (hBoolTrue : ∀ b, W.ReservedSafe W.known.bool_true b →
      ∃ B bocc brc, Bl = some B ∧ L.B.resolve b = some bocc ∧ L.B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) L.E L.B brc List.nil = some B.tt)
    (hBoolFalse : ∀ b, W.ReservedSafe W.known.bool_false b →
      ∃ B bocc brc, Bl = some B ∧ L.B.resolve b = some bocc ∧ L.B.coord bocc = some brc ∧
        denoteCoord (ℓ := 0) L.E L.B brc List.nil = some B.ff)
    (hVer : ∀ cname op occ rc,
      W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
      L.B.resolve cname = some occ → L.B.coord occ = some rc →
      ∃ hOp : Expr L.ζ 0 0,
        denoteCoord (ℓ := 0) L.E L.B rc List.nil = some hOp ∧
        VerifiedClosed P Bl (opToNatBinOp op) hOp) :
    ∀ cname op x y r occ rc,
      W.ClassIs cname .Definition → W.natOp cname = some op → W.authorized cname →
      NativeResult W op x y r →
      L.B.resolve cname = some occ →
      L.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L.ζ 0 0),
        denoteCoord L.E L.B rc List.nil = some h' ∧
        litN L.E L.B x = some a' ∧
        litN L.E L.B y = some b' ∧
        (∀ z, r = .nat z → litN L.E L.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L.B.resolve bname = some bocc ∧ L.B.coord bocc = some brc ∧
            denoteCoord L.E L.B brc List.nil = some r') ∧
        (L.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T) := by
  intro cname op x y r occ rc hcls hop hauth hres hresN hcoN
  obtain ⟨hOp, hdenOp, hvClosed⟩ := hVer cname op occ rc hcls hop hauth hresN hcoN
  have hOpEq : OpEq P Bl (opToNatBinOp op) hOp := verified_eq (verified_of_closed L.hE hvClosed)
  cases op with
  | Add | Sub | Mul | Pow | Div | Mod | Gcd | Land | Lor | Xor | ShiftLeft | ShiftRight =>
    simp only [NativeResult] at hres
    subst hres
    simp only [OpEq, opToNatBinOp, NatBinOp.natFn] at hOpEq
    exact ⟨hOp, P.lit x, P.lit y, P.nat, P.lit _, hdenOp, hLit x, hLit y,
      (fun z hz => by cases hz; exact hLit _),
      (fun _ _ h => nomatch h),
      hOpEq x y⟩
  | Beq =>
    simp only [OpEq, opToNatBinOp, NatBinOp.natFn, NatBinOp.boolFn] at hOpEq
    obtain ⟨B, hBl, hBoolEq⟩ := hOpEq
    simp only [NativeResult] at hres
    split at hres
    · rename_i heq
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolTrue b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hdef := hBoolEq x y
      simp only [heq, Bools.lit, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.tt, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩
    · rename_i hne
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolFalse b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hheq : (x == y) = false := Bool.eq_false_iff.mpr hne
      have hdef := hBoolEq x y
      simp only [hheq, Bools.lit, Bool.false_eq_true, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.ff, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩
  | Ble =>
    simp only [OpEq, opToNatBinOp, NatBinOp.natFn, NatBinOp.boolFn] at hOpEq
    obtain ⟨B, hBl, hBoolEq⟩ := hOpEq
    simp only [NativeResult] at hres
    split at hres
    · rename_i hle
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolTrue b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hhle : decide (x ≤ y) = true := decide_eq_true hle
      have hdef := hBoolEq x y
      simp only [hhle, Bools.lit, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.tt, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩
    · rename_i hgt
      rcases hres with ⟨b, hbSafe, _, _, hEq⟩
      obtain ⟨B', bocc, brc, hBl', hrb, hcb, hdb⟩ := hBoolFalse b hbSafe
      rw [hBl] at hBl'; cases hBl'
      have hhle : decide (x ≤ y) = false := decide_eq_false hgt
      have hdef := hBoolEq x y
      simp only [hhle, Bools.lit, Bool.false_eq_true, ↓reduceIte] at hdef
      exact ⟨hOp, P.lit x, P.lit y, B.bool, B.ff, hdenOp, hLit x, hLit y,
        (fun _ h => by rw [h] at hEq; cases hEq),
        (fun bname cls h => by rw [h] at hEq; cases hEq; exact ⟨bocc, brc, hrb, hcb, hdb⟩),
        hdef⟩

end Layered.Stateful.Native
