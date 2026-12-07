import Layered.Check.InputShape
import Layered.Check.MapSpec
import Layered.Check.EnvInsert
import Layered.Check.NativeFrame
import LeapRefinement.EndStatement.Statement

/-!
# Structural fingerprints of an input

The structural fingerprint of each name, universe, constant identity and expression of an input (`NameFp`, `LevelFp`, `ConstantFp`, `ExprFp`), the validity of a fingerprint cache (`FingerprintsValidFor`), its transport along inputs that agree on the cells a fingerprint reads (`FingerprintsAgree`), and the soundness of the fingerprint loops: `fingerprint_of` writes only the caches and keeps them valid on either verdict, and `forget_fingerprints` resets them to valid empty caches.
-/

set_option autoImplicit false

open CategoryTheory
open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels Leap.Refinement.Models
open Leap.EndStatement (arenaCell arenaLen)
open Layered.Terms Layered.Check

namespace Layered.Check

/-! #### Structural Fingerprint Specifications (`ConstantFp`, `NameFp`, `LevelFp`, `ExprFp`) -/

/-- Exact structural fingerprint of a constant's `declaration_identity`
(`declaration/identical.rs:201-215`). -/
def ConstantFp (inp : parse.Input) (n : U32) (h : U128) : Prop :=
  ∃ di : parse.DeclarationIdentity,
    parse.views.Input.declaration_identity inp n = Result.ok (some di) ∧
    match di.module with
    | .Native module =>
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 40#u64
        let s ← core.str.Str.as_bytes module
        let h0 ← declaration.identical.absorb_bytes i s
        let i1 ← lift (UScalar.cast .U64 di.row)
        declaration.identical.absorb h0 i1) = Result.ok h
    | .Local slot =>
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 41#u64
        let i1 ← lift (UScalar.cast .U64 slot)
        let h0 ← declaration.identical.absorb i i1
        let i2 ← lift (UScalar.cast .U64 di.row)
        declaration.identical.absorb h0 i2) = Result.ok h

/-- Exact structural fingerprint of a universe-parameter `Name` by its `NameKey` components
(`declaration/identical.rs:217-243`). -/
inductive NameFp (ev : env.Environment) : U32 → U128 → Prop where
  | root {n h} :
      env.Environment.name_key ev n = Result.ok .Root →
      declaration.identical.absorb declaration.identical.SEED 30#u64 = Result.ok h →
      NameFp ev n h
  | str {n p s hp h} :
      env.Environment.name_key ev n = Result.ok (.Str p s) →
      NameFp ev p hp →
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 31#u64
        let i2 ← declaration.identical.absorb_wide i hp
        let s3 ← lift (alloc.sync.Arc.deref s)
        let s4 ← core.str.Str.as_bytes s3
        declaration.identical.absorb_bytes i2 s4) = Result.ok h →
      NameFp ev n h
  | num {n p k hp h} :
      env.Environment.name_key ev n = Result.ok (.Num p k) →
      NameFp ev p hp →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 32#u64
        let i3 ← declaration.identical.absorb_wide i1 hp
        declaration.identical.absorb_nat i3 k) = Result.ok h →
      NameFp ev n h

/-- Exact structural fingerprint of a universe level handle (`declaration/identical.rs:244-272`). -/
inductive LevelFp (t : term.Terms) (ev : env.Environment) : U32 → U128 → Prop where
  | zero {l h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok .Zero →
      declaration.identical.absorb declaration.identical.SEED 0#u64 = Result.ok h →
      LevelFp t ev l h
  | param {l p hp h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Param p) →
      NameFp ev p hp →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 1#u64
        declaration.identical.absorb_wide i1 hp) = Result.ok h →
      LevelFp t ev l h
  | succ {l a ha h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Succ a) →
      LevelFp t ev a ha →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 2#u64
        declaration.identical.absorb_wide i1 ha) = Result.ok h →
      LevelFp t ev l h
  | max {l a b ha hb h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.Max a b) →
      LevelFp t ev a ha → LevelFp t ev b hb →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 3#u64
        let i3 ← declaration.identical.absorb_wide i1 ha
        declaration.identical.absorb_wide i3 hb) = Result.ok h →
      LevelFp t ev l h
  | imax {l a b ha hb h} :
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t.u.levels (UScalar.cast .Usize l) =
        Result.ok (.IMax a b) →
      LevelFp t ev a ha → LevelFp t ev b hb →
      (do
        let i1 ← declaration.identical.absorb declaration.identical.SEED 4#u64
        let i3 ← declaration.identical.absorb_wide i1 ha
        declaration.identical.absorb_wide i3 hb) = Result.ok h →
      LevelFp t ev l h

/-- Exact structural fold of a `Const`'s universe arguments (`declaration/identical.rs:277-281`). -/
inductive ConstArgsFp (t : term.Terms) (ev : env.Environment) : List U32 → U128 → U128 → Prop where
  | nil {h} : ConstArgsFp t ev List.nil h h
  | cons {u us h₀ hu h₁ h₂} :
      LevelFp t ev u hu →
      declaration.identical.absorb_wide h₀ hu = Result.ok h₁ →
      ConstArgsFp t ev us h₁ h₂ →
      ConstArgsFp t ev (u :: us) h₀ h₂

/-- Exact structural fingerprint of an expression handle (`declaration/identical.rs:283-331`). -/
inductive ExprFp (inp : parse.Input) : U32 → U128 → Prop where
  | bound {e idx h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Bound idx)) →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 10#u64
        let i4 ← lift (UScalar.cast .U64 idx)
        declaration.identical.absorb i3 i4) = Result.ok h →
      ExprFp inp e h
  | free {e idx h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Free idx)) →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 11#u64
        let i4 ← lift (UScalar.cast .U64 idx)
        declaration.identical.absorb i3 i4) = Result.ok h →
      ExprFp inp e h
  | sort {e l hl h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Sort l)) →
      LevelFp inp.t inp.env l hl →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 12#u64
        declaration.identical.absorb_wide i2 hl) = Result.ok h →
      ExprFp inp e h
  | const {e n us sl hc h₀ h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Const n us)) →
      expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok sl →
      ConstantFp inp n hc →
      (do
        let i ← declaration.identical.absorb declaration.identical.SEED 13#u64
        let i1 ← declaration.identical.absorb_wide i hc
        let i3 ← lift (UScalar.cast .U64 (Slice.len sl))
        declaration.identical.absorb i1 i3) = Result.ok h₀ →
      ConstArgsFp inp.t inp.env sl.val h₀ h →
      ExprFp inp e h
  | app {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.App a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 14#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | lam {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Lam a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 15#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | pi {e a b ha hb h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Pi a b)) →
      ExprFp inp a ha → ExprFp inp b hb →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 16#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        declaration.identical.absorb_wide i4 hb) = Result.ok h →
      ExprFp inp e h
  | letE {e a b c ha hb hc h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Let a b c)) →
      ExprFp inp a ha → ExprFp inp b hb → ExprFp inp c hc →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 17#u64
        let i4 ← declaration.identical.absorb_wide i2 ha
        let i6 ← declaration.identical.absorb_wide i4 hb
        declaration.identical.absorb_wide i6 hc) = Result.ok h →
      ExprFp inp e h
  | proj {e n idx a hn ha h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Proj n idx a)) →
      ConstantFp inp n hn → ExprFp inp a ha →
      (do
        let i3 ← declaration.identical.absorb declaration.identical.SEED 18#u64
        let i4 ← declaration.identical.absorb_wide i3 hn
        let i5 ← lift (UScalar.cast .U64 idx)
        let i6 ← declaration.identical.absorb i4 i5
        declaration.identical.absorb_wide i6 ha) = Result.ok h →
      ExprFp inp e h
  | nat {e n h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Nat n)) →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 19#u64
        let bu ← lift (alloc.sync.Arc.deref n)
        declaration.identical.absorb_nat i2 bu) = Result.ok h →
      ExprFp inp e h
  | str {e s h} :
      verified_arena.Arena.try_get inp.t.scope.nodes (UScalar.cast .Usize e) =
        Result.ok (some (.Str s)) →
      (do
        let i2 ← declaration.identical.absorb declaration.identical.SEED 20#u64
        let s4 ← lift (alloc.sync.Arc.deref s)
        let s5 ← alloc.string.String.as_str s4
        let s6 ← core.str.Str.as_bytes s5
        declaration.identical.absorb_bytes i2 s6) = Result.ok h →
      ExprFp inp e h

/-- Determinism of `ConstantFp`. -/
theorem ConstantFp.det {inp : parse.Input} {n : U32} {h₁ h₂ : U128}
    (h1 : ConstantFp inp n h₁) (h2 : ConstantFp inp n h₂) : h₁ = h₂ := by
  obtain ⟨di1, hd1, hf1⟩ := h1
  obtain ⟨di2, hd2, hf2⟩ := h2
  have hdi : di1 = di2 := Option.some.inj (Result.ok_injective (hd1.symm.trans hd2))
  subst hdi
  cases hm : di1.module with
  | Native m =>
    simp only [hm] at hf1 hf2
    exact Result.ok_injective (hf1.symm.trans hf2)
  | Local s =>
    simp only [hm] at hf1 hf2
    exact Result.ok_injective (hf1.symm.trans hf2)

/-- Determinism of `NameFp`. -/
theorem NameFp.det {ev : env.Environment} {n : U32} {h₁ h₂ : U128}
    (h1 : NameFp ev n h₁) (h2 : NameFp ev n h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | root hk hf =>
    cases h2 with
    | root _ hf2 => exact Result.ok_injective (hf.symm.trans hf2)
    | str hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
    | num hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
  | str hk _ hf ih =>
    cases h2 with
    | root hk2 _ => cases Result.ok_injective (hk.symm.trans hk2)
    | str hk2 hp2 hf2 =>
      cases Result.ok_injective (hk.symm.trans hk2)
      rw [ih hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | num hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
  | num hk _ hf ih =>
    cases h2 with
    | root hk2 _ => cases Result.ok_injective (hk.symm.trans hk2)
    | str hk2 _ _ => cases Result.ok_injective (hk.symm.trans hk2)
    | num hk2 hp2 hf2 =>
      cases Result.ok_injective (hk.symm.trans hk2)
      rw [ih hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)

/-- Determinism of `LevelFp`. -/
theorem LevelFp.det {t : term.Terms} {ev : env.Environment} {l : U32} {h₁ h₂ : U128}
    (h1 : LevelFp t ev l h₁) (h2 : LevelFp t ev l h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | zero hl hf =>
    cases h2 with
    | zero _ hf2 => exact Result.ok_injective (hf.symm.trans hf2)
    | param hl2 _ _ | succ hl2 _ _ | max hl2 _ _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | param hl hp hf =>
    cases h2 with
    | param hl2 hp2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [NameFp.det hp hp2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | succ hl2 _ _ | max hl2 _ _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | succ hl _ hf ih =>
    cases h2 with
    | succ hl2 ha2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [ih ha2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | param hl2 _ _ | max hl2 _ _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | max hl _ _ hf iha ihb =>
    cases h2 with
    | max hl2 ha2 hb2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | param hl2 _ _ | succ hl2 _ _ | imax hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)
  | imax hl _ _ hf iha ihb =>
    cases h2 with
    | imax hl2 ha2 hb2 hf2 =>
      cases Result.ok_injective (hl.symm.trans hl2)
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | zero hl2 _ | param hl2 _ _ | succ hl2 _ _ | max hl2 _ _ _ =>
      cases Result.ok_injective (hl.symm.trans hl2)

/-- Determinism of `ConstArgsFp`. -/
theorem ConstArgsFp.det {t : term.Terms} {ev : env.Environment} {us : List U32} {h₀ h₁ h₂ : U128}
    (h1 : ConstArgsFp t ev us h₀ h₁) (h2 : ConstArgsFp t ev us h₀ h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | nil => cases h2; rfl
  | cons hl hab _ ih =>
    cases h2 with
    | cons hl2 hab2 hrest2 =>
      rw [LevelFp.det hl hl2] at hab
      cases Result.ok_injective (hab.symm.trans hab2)
      exact ih hrest2

/-- Determinism of `ExprFp`. -/
theorem ExprFp.det {inp : parse.Input} {e : U32} {h₁ h₂ : U128}
    (h1 : ExprFp inp e h₁) (h2 : ExprFp inp e h₂) : h₁ = h₂ := by
  induction h1 generalizing h₂ with
  | bound hn hf =>
    cases h2 with
    | bound hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | free hn hf =>
    cases h2 with
    | free hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | sort hn hl hf =>
    cases h2 with
    | sort hn2 hl2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [LevelFp.det hl hl2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | const hn2 _ _ _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | const hn hsl hc hf hargs =>
    cases h2 with
    | const hn2 hsl2 hc2 hf2 hargs2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      cases Result.ok_injective (hsl.symm.trans hsl2)
      rw [ConstantFp.det hc hc2] at hf
      cases Result.ok_injective (hf.symm.trans hf2)
      exact ConstArgsFp.det hargs hargs2
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | app hn2 _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | app hn _ _ hf iha ihb =>
    cases h2 with
    | app hn2 ha2 hb2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | lam hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | lam hn _ _ hf iha ihb =>
    cases h2 with
    | lam hn2 ha2 hb2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | pi hn _ _ hf iha ihb =>
    cases h2 with
    | pi hn2 ha2 hb2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | letE hn _ _ _ hf iha ihb ihc =>
    cases h2 with
    | letE hn2 ha2 hb2 hc2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [iha ha2, ihb hb2, ihc hc2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | proj hn2 _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | proj hn hcn _ hf iha =>
    cases h2 with
    | proj hn2 hcn2 ha2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      rw [ConstantFp.det hcn hcn2, iha ha2] at hf
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | letE hn2 _ _ _ _ | nat hn2 _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | nat hn hf =>
    cases h2 with
    | nat hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | str hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
  | str hn hf =>
    cases h2 with
    | str hn2 hf2 =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))
      exact Result.ok_injective (hf.symm.trans hf2)
    | bound hn2 _ | free hn2 _ | sort hn2 _ _ | const hn2 _ _ _ _ | app hn2 _ _ _
    | lam hn2 _ _ _ | pi hn2 _ _ _ | letE hn2 _ _ _ _ | proj hn2 _ _ _ | nat hn2 _ =>
      cases Option.some.inj (Result.ok_injective (hn.symm.trans hn2))

/-- Structural fingerprint agreement (works for both unpacked and mapped inputs): `inp₂` agrees
with `inp₁` on every occupied node/level/name-key read and every defined `declaration_identity`. -/
def FingerprintsAgree (inp₁ inp₂ : parse.Input) : Prop :=
  (∀ (e : U32) nd, verified_arena.Arena.try_get inp₁.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd) →
    verified_arena.Arena.try_get inp₂.t.scope.nodes (UScalar.cast .Usize e) = Result.ok (some nd)) ∧
  (∀ (l : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp₁.t.u.levels (UScalar.cast .Usize l) = Result.ok u →
    verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index inp₂.t.u.levels (UScalar.cast .Usize l) = Result.ok u) ∧
  (∀ n k, env.Environment.name_key inp₁.env n = Result.ok k →
    env.Environment.name_key inp₂.env n = Result.ok k) ∧
  (∀ n d, parse.views.Input.declaration_identity inp₁ n = Result.ok (some d) →
    parse.views.Input.declaration_identity inp₂ n = Result.ok (some d))

theorem FingerprintsAgree.refl (inp : parse.Input) : FingerprintsAgree inp inp :=
  ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem FingerprintsAgree.trans {a b c : parse.Input}
    (h1 : FingerprintsAgree a b) (h2 : FingerprintsAgree b c) : FingerprintsAgree a c :=
  ⟨fun e nd h => h2.1 e nd (h1.1 e nd h),
   fun l u h => h2.2.1 l u (h1.2.1 l u h),
   fun n k h => h2.2.2.1 n k (h1.2.2.1 n k h),
   fun n d h => h2.2.2.2 n d (h1.2.2.2 n d h)⟩

theorem FingerprintsAgree.of_arenaExtends {inp₁ inp₂ : parse.Input}
    (hN : ArenaExtends inp₁.t.scope.nodes inp₂.t.scope.nodes)
    (hL : ArenaExtends inp₁.t.u.levels inp₂.t.u.levels)
    (hK : ArenaExtends inp₁.env.name_keys inp₂.env.name_keys)
    (hwN1 : InMemoryArenaWF inp₁.t.scope.nodes) (hwN2 : InMemoryArenaWF inp₂.t.scope.nodes)
    (_hwL1 : InMemoryArenaWF inp₁.t.u.levels) (_hwL2 : InMemoryArenaWF inp₂.t.u.levels)
    (_hwK1 : InMemoryArenaWF inp₁.env.name_keys) (_hwK2 : InMemoryArenaWF inp₂.env.name_keys)
    (hId : ∀ n d, parse.views.Input.declaration_identity inp₁ n = Result.ok (some d) →
      parse.views.Input.declaration_identity inp₂ n = Result.ok (some d)) :
    FingerprintsAgree inp₁ inp₂ := by
  refine ⟨fun e nd h => ?_, fun l u h => ?_, fun n k h => ?_, hId⟩
  · rw [arena_try_get_eq_append _ hwN1, ← arenaCell_eq_append hwN1] at h
    rw [arena_try_get_eq_append _ hwN2, ← arenaCell_eq_append hwN2]
    exact congrArg Result.ok (hN _ nd (Result.ok_injective h))
  · exact IndexExtends.of_extends hL (UScalar.cast .Usize l) u h
  · unfold env.Environment.name_key at h ⊢
    simp only [lift, bind_ok] at h ⊢
    exact IndexExtends.of_extends hK (UScalar.cast .Usize n) k h

theorem ConstantFp.mono {inp₁ inp₂ : parse.Input} {n : U32} {h : U128}
    (ha : FingerprintsAgree inp₁ inp₂) (hc : ConstantFp inp₁ n h) : ConstantFp inp₂ n h := by
  obtain ⟨di, hdi, hf⟩ := hc
  exact ⟨di, ha.2.2.2 n di hdi, hf⟩

theorem NameFp.mono {ev₁ ev₂ : env.Environment} {n : U32} {h : U128}
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (hn : NameFp ev₁ n h) : NameFp ev₂ n h := by
  induction hn with
  | root hk hf => exact .root (hK _ _ hk) hf
  | str hk _ hf ih => exact .str (hK _ _ hk) ih hf
  | num hk _ hf ih => exact .num (hK _ _ hk) ih hf

theorem LevelFp.mono {t₁ t₂ : term.Terms} {ev₁ ev₂ : env.Environment} {l : U32} {h : U128}
    (hL : ∀ (m : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₁.u.levels (UScalar.cast .Usize m) = Result.ok u →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₂.u.levels (UScalar.cast .Usize m) = Result.ok u)
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (hl : LevelFp t₁ ev₁ l h) : LevelFp t₂ ev₂ l h := by
  induction hl with
  | zero hi hf => exact .zero (hL _ _ hi) hf
  | param hi hp hf => exact .param (hL _ _ hi) (hp.mono hK) hf
  | succ hi _ hf ih => exact .succ (hL _ _ hi) ih hf
  | max hi _ _ hf iha ihb => exact .max (hL _ _ hi) iha ihb hf
  | imax hi _ _ hf iha ihb => exact .imax (hL _ _ hi) iha ihb hf

theorem ConstArgsFp.mono {t₁ t₂ : term.Terms} {ev₁ ev₂ : env.Environment} {us : List U32} {h₀ h : U128}
    (hL : ∀ (m : U32) u, verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₁.u.levels (UScalar.cast .Usize m) = Result.ok u →
      verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index t₂.u.levels (UScalar.cast .Usize m) = Result.ok u)
    (hK : ∀ m k, env.Environment.name_key ev₁ m = Result.ok k → env.Environment.name_key ev₂ m = Result.ok k)
    (ha : ConstArgsFp t₁ ev₁ us h₀ h) : ConstArgsFp t₂ ev₂ us h₀ h := by
  induction ha with
  | nil => exact .nil
  | cons hl hab _ ih => exact .cons (hl.mono hL hK) hab ih

theorem ExprFp.mono {inp₁ inp₂ : parse.Input} {e : U32} {h : U128}
    (ha : FingerprintsAgree inp₁ inp₂) (he : ExprFp inp₁ e h) : ExprFp inp₂ e h := by
  induction he with
  | bound hn hf => exact .bound (ha.1 _ _ hn) hf
  | free hn hf => exact .free (ha.1 _ _ hn) hf
  | sort hn hl hf => exact .sort (ha.1 _ _ hn) (hl.mono ha.2.1 ha.2.2.1) hf
  | const hn hsl hc hf hargs =>
    exact .const (ha.1 _ _ hn) hsl (hc.mono ha) hf (hargs.mono ha.2.1 ha.2.2.1)
  | app hn _ _ hf iha ihb => exact .app (ha.1 _ _ hn) iha ihb hf
  | lam hn _ _ hf iha ihb => exact .lam (ha.1 _ _ hn) iha ihb hf
  | pi hn _ _ hf iha ihb => exact .pi (ha.1 _ _ hn) iha ihb hf
  | letE hn _ _ _ hf iha ihb ihc => exact .letE (ha.1 _ _ hn) iha ihb ihc hf
  | proj hn hcn _ hf iha => exact .proj (ha.1 _ _ hn) (hcn.mono ha) iha hf
  | nat hn hf => exact .nat (ha.1 _ _ hn) hf
  | str hn hf => exact .str (ha.1 _ _ hn) hf

/-- **Real Structural Cache Validity (`FingerprintsValidFor`):**
every cached entry in `f.{constants, names, levels, exprs}` equals the genuine structural
128-bit fingerprint (`ConstantFp` / `NameFp` / `LevelFp` / `ExprFp`) of its handle in `inp`. -/
def FingerprintsValidFor (inp : parse.Input) (f : declaration.identical.Fingerprints) : Prop :=
  (∀ n h, fxGetU32 f.constants n = some h → ConstantFp inp n h) ∧
  (∀ n h, fxGetU32 f.names n = some h → NameFp inp.env n h) ∧
  (∀ l h, fxGetU32 f.levels l = some h → LevelFp inp.t inp.env l h) ∧
  (∀ e h, fxGetU32 f.exprs e = some h → ExprFp inp e h)

theorem FingerprintsValidFor.empty {inp : parse.Input} {f : declaration.identical.Fingerprints}
    (hdef : declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default = Result.ok f) :
    FingerprintsValidFor inp f := by
  unfold declaration.identical.Fingerprints.Insts.CoreDefaultDefault.default at hdef
  obtain ⟨hm, hhm, hdef⟩ := bind_eq_ok hdef
  simp only [hhm, bind_ok] at hdef
  cases Result.ok_injective hdef
  have hEmpty : ∀ k h, fxGetU32 hm k = some h → False := by
    intro k h hk
    unfold std.collections.hash.map.HashMapKVSGlobal.Insts.CoreDefaultDefault.default at hhm
    obtain ⟨_, -, hhm⟩ := bind_eq_ok hhm
    cases Result.ok_injective hhm
    simp [fxGetU32, KernelModel.FiniteMap.empty] at hk
  exact ⟨fun n h hk => (hEmpty n h hk).elim,
    fun n h hk => (hEmpty n h hk).elim,
    fun l h hk => (hEmpty l h hk).elim,
    fun e h hk => (hEmpty e h hk).elim⟩

theorem FingerprintsValidFor.mono {inp₁ inp₂ : parse.Input} {f : declaration.identical.Fingerprints}
    (hf : FingerprintsValidFor inp₁ f) (hagree : FingerprintsAgree inp₁ inp₂) :
    FingerprintsValidFor inp₂ f :=
  ⟨fun n h hk => (hf.1 n h hk).mono hagree,
   fun n h hk => (hf.2.1 n h hk).mono hagree.2.2.1,
   fun l h hk => (hf.2.2.1 l h hk).mono hagree.2.1 hagree.2.2.1,
   fun e h hk => (hf.2.2.2 e h hk).mono hagree⟩

/-- Elimination lemma: any cached expression fingerprint in a valid `Fingerprints` cache
satisfies `ExprFp inp e h`. -/
theorem FingerprintsValidFor.elim_expr {inp : parse.Input} {f : declaration.identical.Fingerprints}
    (hf : FingerprintsValidFor inp f) {e : U32} {h : U128}
    (hk : fxGetU32 f.exprs e = some h) : ExprFp inp e h :=
  hf.2.2.2 e h hk

/-- `declaration_identity` depends only on `env.decls` and `views.{owners, base, identities}`. -/
theorem declaration_identity_congr {a b : parse.Input} (n : U32)
    (hd : a.env.decls = b.env.decls)
    (how : a.views.owners = b.views.owners)
    (hba : a.views.base = b.views.base)
    (hid : a.views.identities = b.views.identities) :
    parse.views.Input.declaration_identity a n = parse.views.Input.declaration_identity b n := by
  unfold parse.views.Input.declaration_identity env.Environment.impl.decls
  rw [hd, how, hba, hid]

/-! ### 5. Structural Fingerprint Soundness (`fingerprint_of` and `forget_fingerprints`) -/

private theorem fx_get_eq (m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global)
    (k : U32) :
    std.collections.hash.map.HashMap.get core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher (core.borrow.Borrow.Blanket U32)
      U32.Insts.CoreHashHash core.cmp.EqU32 m k = Result.ok (fxGetU32 m k) := by
  simpa [fxGetU32] using
    hashmap_get rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher core.cmp.EqU32
      U32.Insts.CoreHashHash (f := id) (fun _ => rfl) U32.Insts.CoreHashHash lawfulEq_u32 m k

private theorem fx_index_some {m : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128}
    (h : std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index
      core.cmp.EqU32 U32.Insts.CoreHashHash (core.borrow.Borrow.Blanket U32)
      core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k = Result.ok v) :
    fxGetU32 m k = some v := by
  unfold std.collections.hash.map.HashMap.Insts.CoreOpsIndexIndexShared0QV.index at h
  rw [fx_get_eq, bind_ok] at h
  cases hfg : fxGetU32 m k with
  | none => rw [hfg] at h; simp at h
  | some w => rw [hfg] at h; cases Result.ok_injective h; rfl

private theorem fx_insert_get {m m' : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128} {old : Option U128}
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) (q : U32) :
    fxGetU32 m' q = if q = k then some v else fxGetU32 m q := by
  have hc := hashmap_insert rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher
    core.cmp.EqU32 U32.Insts.CoreHashHash lawfulEq_u32 h
  unfold fxGetU32
  rw [hc]
  by_cases hqk : q = k
  · subst hqk
    simp [KernelModel.FiniteMap.put]
  · have hfilt : ∀ (pred f : U32 × U128 → Bool) (l : List (U32 × U128)),
        (∀ x, f x = true → pred x = true) →
        (l.filter pred).find? f = l.find? f := by
      intro pred f l hp
      induction l with
      | nil => rfl
      | cons hd tl ih =>
        cases hph : pred hd with
        | true =>
          simp only [List.filter, hph, List.find?]
          cases f hd with
          | true => rfl
          | false => exact ih
        | false =>
          have hfh : f hd = false := by
            cases hf : f hd with
            | false => rfl
            | true => have := hp hd hf; rw [hph] at this; cases this
          simp only [List.filter, hph, List.find?, hfh]
          exact ih
    simp only [KernelModel.FiniteMap.put, KernelModel.FiniteMap.erase, List.find?,
      decide_eq_false (Ne.symm hqk), hqk, ↓reduceIte]
    exact congrArg (Option.map Prod.snd) (hfilt _ _ m.contents.entries (fun x hx => by
      simp only [decide_eq_true_eq] at hx ⊢
      exact fun hxk => hqk (hx.symm.trans hxk)))

private theorem fx_insert_preserves {P : U32 → U128 → Prop}
    {m m' : std.collections.hash.map.HashMap U32 U128 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {k : U32} {v : U128} {old : Option U128}
    (hm : ∀ q w, fxGetU32 m q = some w → P q w)
    (hv : P k v)
    (h : std.collections.hash.map.HashMap.insert core.cmp.EqU32 U32.Insts.CoreHashHash
      rustc_hash.FxBuildHasher.Insts.CoreHashBuildHasherFxHasher m k v = Result.ok (old, m')) :
    ∀ q w, fxGetU32 m' q = some w → P q w := by
  intro q w hq
  rw [fx_insert_get h q] at hq
  by_cases hqk : q = k
  · subst hqk; simp only [↓reduceIte, Option.some.injEq] at hq; subst hq; exact hv
  · simp only [hqk, ↓reduceIte] at hq; exact hm q w hq

private theorem fingerprints_constant_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {n : U32} {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.constant f inp n = Result.ok (r, f')) :
    FingerprintsValidFor inp f' ∧ (∀ hval, r = .Ok hval → ConstantFp inp n hval) := by
  unfold declaration.identical.Fingerprints.constant at h
  rw [fx_get_eq, bind_ok] at h
  cases hget : fxGetU32 f.constants n with
  | some hv =>
    rw [hget] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hf, fun hval heq => by cases core.result.Result.Ok.inj heq; exact hf.1 n hv hget⟩
  | none =>
    rw [hget] at h
    obtain ⟨odi, hodi, h⟩ := bind_eq_ok h
    cases odi with
    | none =>
      iterate 8 obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
      exact ⟨hf, fun _ hc => by cases hc⟩
    | some di =>
      cases hmod : di.module with
      | Native module =>
        simp only [hmod] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨s, hs, h⟩ := bind_eq_ok h
        obtain ⟨h0, hh0, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcfp : ConstantFp inp n h1 :=
          ⟨di, hodi, by simp only [hmod, hi, hs, hh0, hi1, hh1, bind_ok]⟩
        exact ⟨⟨fx_insert_preserves hf.1 hcfp hins, hf.2.1, hf.2.2.1, hf.2.2.2⟩,
          fun hval heq => by cases core.result.Result.Ok.inj heq; exact hcfp⟩
      | Local slot =>
        simp only [hmod] at h
        obtain ⟨i, hi, h⟩ := bind_eq_ok h
        obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
        obtain ⟨h0, hh0, h⟩ := bind_eq_ok h
        obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
        obtain ⟨h1, hh1, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        have hcfp : ConstantFp inp n h1 :=
          ⟨di, hodi, by simp only [hmod, hi, hi1, hh0, hi2, hh1, bind_ok]⟩
        exact ⟨⟨fx_insert_preserves hf.1 hcfp hins, hf.2.1, hf.2.2.1, hf.2.2.2⟩,
          fun hval heq => by cases core.result.Result.Ok.inj heq; exact hcfp⟩

private theorem fingerprints_name_loop_sound {inp : parse.Input} :
    ∀ todo f ev root f',
      ev = inp.env →
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.name_loop todo f ev root = Result.ok f' →
      FingerprintsValidFor inp f' := by
  partial_induct declaration.identical.Fingerprints.name_loop
  intro loop ih todo f ev root f' hev hf h
  subst hev
  dsimp only at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hf
  | some p =>
    rcases p with ⟨n, ready⟩
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsSpec :
        (∀ td, s = Sum.inl td → FingerprintsValidFor inp f) ∧
        (∀ f1 e1 r1 td1, s = Sum.inr (f1, e1, r1, td1) →
          e1 = inp.env ∧ FingerprintsValidFor inp f1) := by
      cases b with
      | true =>
        cases Result.ok_injective hs
        exact ⟨fun _ _ => hf, fun _ _ _ _ hc => by cases hc⟩
      | false =>
        obtain ⟨key, hkey, hs⟩ := bind_eq_ok hs
        obtain ⟨pre, hpre, hs⟩ := bind_eq_ok hs
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases s1 with
        | inr v =>
          cases Result.ok_injective hs
          exact ⟨fun _ _ => hf, fun _ _ _ _ hc => by cases hc⟩
        | inl _ =>
          obtain ⟨hv, hhv, hs⟩ := bind_eq_ok hs
          obtain ⟨⟨_, hm⟩, hins, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          have hnfp : NameFp inp.env n hv := by
            cases key with
            | Root => exact .root hkey hhv
            | Str p1 s2 =>
              obtain ⟨i, hi, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i1, hi1, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i2, hi2, hhv⟩ := bind_eq_ok hhv
              obtain ⟨s3, hs3, hhv⟩ := bind_eq_ok hhv
              obtain ⟨s4, hs4, hhv⟩ := bind_eq_ok hhv
              exact .str hkey (hf.2.1 p1 i1 (fx_index_some hi1))
                (by simp only [hi, hi2, hs3, hs4, hhv, bind_ok])
            | Num p1 k =>
              obtain ⟨i1, hi1, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i2, hi2, hhv⟩ := bind_eq_ok hhv
              obtain ⟨i3, hi3, hhv⟩ := bind_eq_ok hhv
              exact .num hkey (hf.2.1 p1 i2 (fx_index_some hi2))
                (by simp only [hi1, hi3, hhv, bind_ok])
          exact ⟨(fun _ hc => by cases hc), fun _ _ _ _ he => by
            obtain ⟨rfl, hrest⟩ := Prod.mk.inj (Sum.inr.inj he)
            obtain ⟨rfl, _⟩ := Prod.mk.inj hrest
            exact ⟨rfl, ⟨hf.1, fx_insert_preserves hf.2.1 hnfp hins, hf.2.2.1, hf.2.2.2⟩⟩⟩
    cases s with
    | inl td => exact ih td f inp.env root f' rfl (hsSpec.1 td rfl) h
    | inr q =>
      rcases q with ⟨f1, e1, r1, td1⟩
      obtain ⟨he1, hf1⟩ := hsSpec.2 f1 e1 r1 td1 rfl
      exact ih td1 f1 e1 r1 f' he1 hf1 h

private theorem fingerprints_name_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {root : U32} {hv : U128}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.name f inp.env root = Result.ok (hv, f')) :
    FingerprintsValidFor inp f' ∧ NameFp inp.env root hv := by
  unfold declaration.identical.Fingerprints.name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hv1 := fingerprints_name_loop_sound _ f inp.env root f1 rfl hf hf1
  exact ⟨hv1, hv1.2.1 root i (fx_index_some hi)⟩

private theorem fingerprints_level_loop_sound {inp : parse.Input} :
    ∀ todo f f',
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.level_loop todo f inp.t inp.env = Result.ok f' →
      FingerprintsValidFor inp f' := by
  partial_induct declaration.identical.Fingerprints.level_loop
  intro loop ih todo f f' hf h
  dsimp only at h
  obtain ⟨⟨o, todo1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none => cases Result.ok_injective h; exact hf
  | some p =>
    rcases p with ⟨l, ready⟩
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    cases b with
    | true => exact ih todo1 f f' hf h
    | false =>
      obtain ⟨i, hi, h⟩ := bind_eq_ok h
      cases Result.ok_injective hi
      obtain ⟨node, hnode, h⟩ := bind_eq_ok h
      obtain ⟨⟨a, b1⟩, _, h⟩ := bind_eq_ok h
      cases ready with
      | false =>
        obtain ⟨todo2, _, h⟩ := bind_eq_ok h
        obtain ⟨todo3, _, h⟩ := bind_eq_ok h
        cases b1 with
        | none => exact ih todo3 f f' hf h
        | some b2 =>
          obtain ⟨todo4, _, h⟩ := bind_eq_ok h
          exact ih todo4 f f' hf h
      | true =>
        obtain ⟨⟨f1, hv⟩, hcomp, h⟩ := bind_eq_ok h
        obtain ⟨⟨_, hm⟩, hins, h⟩ := bind_eq_ok h
        have hCompSpec : FingerprintsValidFor inp f1 ∧ LevelFp inp.t inp.env l hv := by
          cases node with
          | Zero =>
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .zero hnode hh1⟩
          | Param p1 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨⟨i2, f2⟩, hnm, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            obtain ⟨hf2, hnfp⟩ := fingerprints_name_sound hf hnm
            exact ⟨hf2, .param hnode hnfp (by simp only [hi1, hh1, bind_ok])⟩
          | Succ a1 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i2, hi2, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .succ hnode (hf.2.2.1 a1 i2 (fx_index_some hi2))
              (by simp only [hi1, hh1, bind_ok])⟩
          | Max a1 b2 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i2, hi2, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i3, hi3, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i4, hi4, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .max hnode (hf.2.2.1 a1 i2 (fx_index_some hi2))
              (hf.2.2.1 b2 i4 (fx_index_some hi4)) (by simp only [hi1, hi3, hh1, bind_ok])⟩
          | IMax a1 b2 =>
            obtain ⟨i1, hi1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i2, hi2, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i3, hi3, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨i4, hi4, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨h1, hh1, hcomp⟩ := bind_eq_ok hcomp
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcomp)
            exact ⟨hf, .imax hnode (hf.2.2.1 a1 i2 (fx_index_some hi2))
              (hf.2.2.1 b2 i4 (fx_index_some hi4)) (by simp only [hi1, hi3, hh1, bind_ok])⟩
        obtain ⟨hf1, hlfp⟩ := hCompSpec
        exact ih todo1 { f1 with levels := hm } f'
          ⟨hf1.1, hf1.2.1, fx_insert_preserves hf1.2.2.1 hlfp hins, hf1.2.2.2⟩ h

private theorem fingerprints_level_sound {inp : parse.Input} {f f' : declaration.identical.Fingerprints}
    {root : U32} {hv : U128}
    (hf : FingerprintsValidFor inp f)
    (h : declaration.identical.Fingerprints.level f inp.t inp.env root = Result.ok (hv, f')) :
    FingerprintsValidFor inp f' ∧ LevelFp inp.t inp.env root hv := by
  unfold declaration.identical.Fingerprints.level at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨f1, hf1, h⟩ := bind_eq_ok h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hv1 := fingerprints_level_loop_sound _ f f1 hf hf1
  exact ⟨hv1, hv1.2.2.1 root i (fx_index_some hi)⟩

private theorem fingerprints_constant_expr_loop_sound {args : Slice U32} {inp : parse.Input} :
    ∀ f h0 idx f' h1,
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.constant_expr_loop args f inp h0 idx = Result.ok (f', h1) →
      FingerprintsValidFor inp f' ∧ ConstArgsFp inp.t inp.env (args.val.drop idx.val) h0 h1 := by
  partial_induct declaration.identical.Fingerprints.constant_expr_loop
  intro loop ih f h0 idx f' h1 hf h
  dsimp only at h
  by_cases hlt : idx < Slice.len args
  · simp only [hlt, ↓reduceIte] at h
    have hltNat : idx.val < args.val.length := hlt
    obtain ⟨u, hu, h⟩ := bind_eq_ok h
    obtain ⟨⟨huFp, f1⟩, hlvl, h⟩ := bind_eq_ok h
    obtain ⟨hmid, hhmid, h⟩ := bind_eq_ok h
    obtain ⟨idx1, hidx1, h⟩ := bind_eq_ok h
    obtain ⟨hf1, hlfp⟩ := fingerprints_level_sound hf hlvl
    obtain ⟨hf', hrest⟩ := ih f1 hmid idx1 f' h1 hf1 h
    have huEq : args.val[idx.val] = u := by
      unfold Slice.index_usize at hu
      cases hg : args[idx]? with
      | none => rw [hg] at hu; simp at hu
      | some y =>
        rw [hg] at hu
        cases Result.ok_injective hu
        have hget : args.val[idx.val]? = some u := hg
        rw [List.getElem?_eq_getElem hltNat] at hget
        exact Option.some.inj hget
    have hidx1Val : idx1.val = idx.val + 1 := by
      cases Result.ok_injective hidx1
      exact usize_wrapping_succ_val idx hltNat (by
        change (Slice.len args).val ≤ Usize.max
        scalar_tac)
    have hdrop : args.val.drop idx.val = u :: args.val.drop idx1.val := by
      rw [hidx1Val, ← huEq]
      exact List.drop_eq_getElem_cons hltNat
    rw [hdrop]
    exact ⟨hf', .cons hlfp hhmid hrest⟩
  · simp only [hlt, ↓reduceIte] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    have hge : args.val.length ≤ idx.val := Nat.le_of_not_lt hlt
    rw [List.drop_eq_nil_of_le hge]
    exact ⟨hf, .nil⟩

theorem fingerprints_expr_loop_sound {inp : parse.Input} :
    ∀ todo f i root t ev r f',
      i = inp → t = inp.t → ev = inp.env →
      FingerprintsValidFor inp f →
      declaration.identical.Fingerprints.expr_loop todo f i root t ev = Result.ok (r, f') →
      FingerprintsValidFor inp f' ∧ (∀ hv, r = .Ok hv → ExprFp inp root hv) := by
  partial_induct declaration.identical.Fingerprints.expr_loop
  intro loop ih todo f i root t ev r f' hi ht hev hf h
  cases hi; cases ht; cases hev
  dsimp only at h
  obtain ⟨⟨o, ret1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
    exact ⟨hf, fun hv heq => by cases core.result.Result.Ok.inj heq; exact hf.2.2.2 root i1 (fx_index_some hi1)⟩
  | some p =>
    rcases p with ⟨e, ready⟩
    obtain ⟨b, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    have hsSpec :
        (∀ td, s = Sum.inl td → FingerprintsValidFor inp f) ∧
        (∀ f1 i1 r1 t1 e1 td1, s = Sum.inr (Sum.inl (f1, i1, r1, t1, e1, td1)) →
          i1 = inp ∧ r1 = root ∧ t1 = inp.t ∧ e1 = inp.env ∧ FingerprintsValidFor inp f1) ∧
        (∀ r1 f1, s = Sum.inr (Sum.inr (r1, f1)) →
          FingerprintsValidFor inp f1 ∧ ∀ hv, r1 = .Ok hv → False) := by
      clear h ih
      cases b with
      | true =>
        cases Result.ok_injective hs
        exact ⟨fun _ _ => hf, (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ hc => by cases hc⟩
      | false =>
        obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs1
        obtain ⟨i1, hi1, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hi1
        obtain ⟨o1, ho1, hs⟩ := bind_eq_ok hs
        cases o1 with
        | none =>
          obtain ⟨_, _, hs⟩ := bind_eq_ok hs
          cases Result.ok_injective hs
          exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ he => by
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj he))
            exact ⟨hf, fun _ hc => by cases hc⟩⟩
        | some node =>
          cases ready with
          | false =>
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            obtain ⟨_, _, hs⟩ := bind_eq_ok hs
            cases Result.ok_injective hs
            exact ⟨fun _ _ => hf, (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ hc => by cases hc⟩
          | true =>
            obtain ⟨s2, hs2, hs⟩ := bind_eq_ok hs
            have hs2Spec :
                (∀ f1 td1 hv, s2 = Sum.inl (f1, td1, hv) →
                  FingerprintsValidFor inp f1 ∧ ExprFp inp e hv) ∧
                (∀ r1 f1, s2 = Sum.inr (r1, f1) →
                  FingerprintsValidFor inp f1 ∧ ∀ hv, r1 = .Ok hv → False) := by
              clear hs
              cases node with
              | Bound idx =>
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .bound ho1 (by simp only [hi3, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Free idx =>
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .free ho1 (by simp only [hi3, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | «Sort» l =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨i3, f1⟩, hlvl, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                obtain ⟨hf1, hlfp⟩ := fingerprints_level_sound hf hlvl
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf1, .sort ho1 hlfp (by simp only [hi2, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Const n us =>
                obtain ⟨sl, hsl, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨r1, f1⟩, hce, hs2⟩ := bind_eq_ok hs2
                unfold declaration.identical.Fingerprints.constant_expr at hce
                obtain ⟨⟨rc, fc⟩, hconst, hce⟩ := bind_eq_ok hce
                obtain ⟨hfc, hcfp⟩ := fingerprints_constant_sound hf hconst
                cases rc with
                | Err e0 =>
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hce)
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ _ _ hc => by cases hc), fun _ _ he => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                    exact ⟨hfc, fun _ hc => by cases hc⟩⟩
                | Ok hcVal =>
                  obtain ⟨i0, hi0, hce⟩ := bind_eq_ok hce
                  obtain ⟨i1, hi1, hce⟩ := bind_eq_ok hce
                  obtain ⟨i3, hi3, hce⟩ := bind_eq_ok hce
                  obtain ⟨h0, hh0, hce⟩ := bind_eq_ok hce
                  obtain ⟨⟨f2, h1⟩, hloop, hce⟩ := bind_eq_ok hce
                  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hce)
                  cases Result.ok_injective hs2
                  obtain ⟨hf2, hargs⟩ := fingerprints_constant_expr_loop_sound fc h0 0#usize f2 h1 hfc hloop
                  have h0v : (0#usize).val = 0 := rfl
                  rw [h0v, List.drop_zero] at hargs
                  exact ⟨(fun _ _ _ he => by
                    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                    exact ⟨hf2, .const ho1 hsl (hcfp hcVal rfl)
                      (by simp only [hi0, hi1, hi3, hh0, bind_ok]) hargs⟩),
                    fun _ _ hc => by cases hc⟩
              | App a b1 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .app ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (by simp only [hi2, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Lam a b1 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .lam ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (by simp only [hi2, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Pi a b1 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .pi ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (by simp only [hi2, hi4, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Let a b1 c =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i6, hi6, hs2⟩ := bind_eq_ok hs2
                obtain ⟨i7, hi7, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .letE ho1 (hf.2.2.2 a i3 (fx_index_some hi3))
                    (hf.2.2.2 b1 i5 (fx_index_some hi5)) (hf.2.2.2 c i7 (fx_index_some hi7))
                    (by simp only [hi2, hi4, hi6, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Proj n idx a =>
                obtain ⟨i3, hi3, hs2⟩ := bind_eq_ok hs2
                obtain ⟨⟨rc, fc⟩, hconst, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hfc, hcfp⟩ := fingerprints_constant_sound hf hconst
                cases rc with
                | Err e0 =>
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ _ _ hc => by cases hc), fun _ _ he => by
                    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
                    exact ⟨hfc, fun _ hc => by cases hc⟩⟩
                | Ok val =>
                  obtain ⟨i4, hi4, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨i5, hi5, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨i6, hi6, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨i7, hi7, hs2⟩ := bind_eq_ok hs2
                  obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                  cases Result.ok_injective hs2
                  exact ⟨(fun _ _ _ he => by
                    obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                    exact ⟨hfc, .proj ho1 (hcfp val rfl) (hfc.2.2.2 a i7 (fx_index_some hi7))
                      (by simp only [hi3, hi4, hi5, hi6, hhv, bind_ok])⟩),
                    fun _ _ hc => by cases hc⟩
              | Nat n =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨bu, hbu, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .nat ho1 (by simp only [hi2, hbu, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
              | Str s3 =>
                obtain ⟨i2, hi2, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s4, hs4, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s5, hs5, hs2⟩ := bind_eq_ok hs2
                obtain ⟨s6, hs6, hs2⟩ := bind_eq_ok hs2
                obtain ⟨hv, hhv, hs2⟩ := bind_eq_ok hs2
                cases Result.ok_injective hs2
                exact ⟨(fun _ _ _ he => by
                  obtain ⟨rfl, _, rfl⟩ := Prod.mk.inj (Sum.inl.inj he)
                  exact ⟨hf, .str ho1 (by simp only [hi2, hs4, hs5, hs6, hhv, bind_ok])⟩),
                  fun _ _ hc => by cases hc⟩
            cases s2 with
            | inr p1 =>
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc), (fun _ _ _ _ _ _ hc => by cases hc), fun _ _ he => by
                obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj he))
                exact hs2Spec.2 p1.1 p1.2 rfl⟩
            | inl t1 =>
              rcases t1 with ⟨f1, td1, hv⟩
              obtain ⟨hf1, hefp⟩ := hs2Spec.1 f1 td1 hv rfl
              obtain ⟨⟨_, hm⟩, hins, hs⟩ := bind_eq_ok hs
              cases Result.ok_injective hs
              exact ⟨(fun _ hc => by cases hc), (fun f1' i1' r1' t1' e1' td1' he => by
                have h1 := Prod.mk.inj (Sum.inl.inj (Sum.inr.inj he))
                have h2 := Prod.mk.inj h1.2
                have h3 := Prod.mk.inj h2.2
                have h4 := Prod.mk.inj h3.2
                have h5 := Prod.mk.inj h4.2
                rw [← h1.1, ← h2.1, ← h3.1, ← h4.1, ← h5.1]
                exact ⟨rfl, rfl, rfl, rfl,
                  ⟨hf1.1, hf1.2.1, hf1.2.2.1, fx_insert_preserves hf1.2.2.2 hefp hins⟩⟩),
                fun _ _ hc => by cases hc⟩
    cases s with
    | inl td => exact ih td f inp root inp.t inp.env r f' rfl rfl rfl (hsSpec.1 td rfl) h
    | inr s1 =>
      cases s1 with
      | inl t1 =>
        rcases t1 with ⟨f1, i1, r1, t1', e1, td1⟩
        obtain ⟨hi1, hr1, ht1, he1, hf1⟩ := hsSpec.2.1 f1 i1 r1 t1' e1 td1 rfl
        rw [hr1] at h
        exact ih td1 f1 i1 root t1' e1 r f' hi1 ht1 he1 hf1 h
      | inr p1 =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
        obtain ⟨hf1, hnoOk⟩ := hsSpec.2.2 p1.1 p1.2 rfl
        exact ⟨hf1, fun hv hok => (hnoOk hv hok).elim⟩

/-- `fingerprint_of` writes only the fingerprint caches; from a valid entry cache it returns a valid cache on either verdict, and a returned value is the expression's fingerprint at both inputs. -/
theorem fingerprint_of_valid {inp inp' : parse.Input} {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of inp e = Result.ok (r, inp')) :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧
    (FingerprintsValidFor inp inp.fingerprints →
      FingerprintsValidFor inp' inp'.fingerprints ∧ (∀ fp, r = .Ok fp → ExprFp inp' e fp ∧ ExprFp inp e fp)) := by
  unfold declaration.identical.fingerprint_of core.mem.take at h
  obtain ⟨⟨f0, f1⟩, htake, h⟩ := bind_eq_ok h
  obtain ⟨fdef, _, htake⟩ := bind_eq_ok htake
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective htake)
  obtain ⟨⟨r1, f2⟩, hexpr, h⟩ := bind_eq_ok h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective h)
  have hAgreeToDef : FingerprintsAgree inp { inp with fingerprints := fdef } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact hd⟩
  have hAgreeDefTo2 : FingerprintsAgree { inp with fingerprints := fdef } { inp with fingerprints := f2 } :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact hd⟩
  have hAgreeDefTo0 : FingerprintsAgree { inp with fingerprints := fdef } inp :=
    ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h,
     fun n d hd => by rw [declaration_identity_congr n rfl rfl rfl rfl]; exact hd⟩
  refine ⟨rfl, fun hf => ?_⟩
  unfold declaration.identical.Fingerprints.expr at hexpr
  obtain ⟨_, -, hexpr⟩ := bind_eq_ok hexpr
  obtain ⟨hf2, hres⟩ :=
    fingerprints_expr_loop_sound _ inp.fingerprints { inp with fingerprints := fdef } e inp.t inp.env r1 f2
      rfl rfl rfl (hf.mono hAgreeToDef) hexpr
  exact ⟨hf2.mono hAgreeDefTo2,
    fun fp hok => ⟨(hres fp hok).mono hAgreeDefTo2, (hres fp hok).mono hAgreeDefTo0⟩⟩

/-- `forget_fingerprints` resets the caches to valid empty caches. -/
theorem forget_fingerprints_valid {inp inp' : parse.Input}
    (h : declaration.identical.Input.forget_fingerprints inp = Result.ok inp') :
    inp' = { inp with fingerprints := inp'.fingerprints } ∧ FingerprintsValidFor inp' inp'.fingerprints := by
  unfold declaration.identical.Input.forget_fingerprints at h
  obtain ⟨f, hf, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  exact ⟨rfl, FingerprintsValidFor.empty hf⟩

end Layered.Check
