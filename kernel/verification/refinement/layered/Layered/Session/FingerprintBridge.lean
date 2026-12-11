import Layered.Check.FingerprintSpec
import Layered.Session.Core

/-!
# Structural fingerprints against their independent specification

Each exact structural fingerprint of an input (`NameFp`, `LevelFp`, `ConstantFp`, `ExprFp`) is the end statement's
independent one (`SpecFpName`, `SpecFpLevel`, `SpecFpConstId`, `SpecFpExpr`) at the input's cells, on in-memory arenas
and idle views, where every constant's identity is local to its own row.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms
open Layered.Check Layered.Terms

namespace Layered.Session

theorem specFpAbsorbWide_lt (h w : Nat) : specFpAbsorbWide h w < 2 ^ 128 := specFpAbsorb_lt _ _

theorem absorb_wide_eq (h word : U128) :
    declaration.identical.absorb_wide h word = Result.ok ⟨BitVec.ofNat 128 (specFpAbsorbWide h.val word.val)⟩ := by
  obtain ⟨r, hr, hv⟩ := absorb_wide_val h word
  rw [hr]
  congr 1
  apply UScalar.eq_of_val_eq
  rw [hv, ofNat128_val (specFpAbsorbWide_lt _ _)]

theorem seed_lt : specFpSeed < 2 ^ 128 := by unfold specFpSeed; norm_num

theorem seed_eq : declaration.identical.SEED = ⟨BitVec.ofNat 128 specFpSeed⟩ := by
  apply UScalar.eq_of_val_eq
  rw [seed_val, ofNat128_val seed_lt]

theorem name_key_cell {ev : env.Environment} (hwf : ArenaWF ev.name_keys) {n : U32} {k : env.NameKey}
    (h : env.Environment.name_key ev n = Result.ok k) : arenaCell ev.name_keys n.val = some k := by
  unfold env.Environment.name_key at h
  obtain ⟨i, hi, h⟩ := bind_eq_ok h
  simp only [lift] at hi
  have hiv : i.val = n.val := by rw [← Result.ok_injective hi, cast_usize_val]
  rw [← hiv]
  exact arenaCell_of_index h

theorem nameFp_spec {ev : env.Environment} (hwf : ArenaWF ev.name_keys) {n : U32} {h : U128}
    (hn : NameFp ev n h) : SpecFpName (arenaCell ev.name_keys) n h.val := by
  induction hn with
  | root hk habs =>
    rw [seed_eq, absorb_eq] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .root (name_key_cell hwf hk)
  | str hk hp habs ih =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, lift, bind_ok, alloc.sync.Arc.deref, core.str.Str.as_bytes] at habs
    obtain ⟨s4, hs4, habs⟩ := bind_eq_ok habs
    cases Result.ok_injective hs4
    rw [absorb_bytes_val habs, ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _),
      ofNat128_val seed_lt]
    exact .str (name_key_cell hwf hk) ih
  | num hk hp habs ih =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    rw [absorb_nat_val habs, ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _),
      ofNat128_val seed_lt]
    exact .num (name_key_cell hwf hk) ih

theorem level_cell {t : term.Terms} (hwf : ArenaWF t.u.levels) {l : U32} {x : level_ast.Univ}
    (h : verified_arena.Arena.Insts.CoreOpsIndexIndexUsizeT.index Leap.EndStatement.ArenaRecord.record t.u.levels (UScalar.cast .Usize l) = Result.ok x) :
    arenaCell t.u.levels l.val = some x := by
  rw [← cast_usize_val l]
  exact arenaCell_of_index h

theorem levelFp_spec {t : term.Terms} {ev : env.Environment} (hwfL : ArenaWF t.u.levels)
    (hwfK : ArenaWF ev.name_keys) {l : U32} {h : U128} (hl : LevelFp t ev l h) :
    SpecFpLevel (arenaCell ev.name_keys) (arenaCell t.u.levels) l h.val := by
  induction hl with
  | zero hx habs =>
    rw [seed_eq, absorb_eq] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .zero (level_cell hwfL hx)
  | param hx hp habs =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .param (level_cell hwfL hx) (nameFp_spec hwfK hp)
  | succ hx _ habs ih =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .succ (level_cell hwfL hx) ih
  | max hx _ _ habs iha ihb =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorbWide_lt _ _),
      ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .max (level_cell hwfL hx) iha ihb
  | imax hx _ _ habs iha ihb =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorbWide_lt _ _),
      ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .imax (level_cell hwfL hx) iha ihb

theorem constArgsFp_spec {t : term.Terms} {ev : env.Environment} (hwfL : ArenaWF t.u.levels)
    (hwfK : ArenaWF ev.name_keys) {L : List U32} {h0 h : U128} (hc : ConstArgsFp t ev L h0 h) :
    ∃ hls, List.Forall₂ (SpecFpLevel (arenaCell ev.name_keys) (arenaCell t.u.levels)) L hls ∧
      h.val = hls.foldl specFpAbsorbWide h0.val := by
  induction hc with
  | nil => exact ⟨[], .nil, rfl⟩
  | cons hu habs _ ih =>
    obtain ⟨hls, hf, hv⟩ := ih
    rw [absorb_wide_eq] at habs
    cases Result.ok_injective habs
    refine ⟨_ :: hls, .cons (levelFp_spec hwfL hwfK hu) hf, ?_⟩
    rw [hv, ofNat128_val (specFpAbsorbWide_lt _ _)]
    rfl


theorem node_cell {t : term.Terms} (hwf : TermStoreWF t.scope) {e : U32} {x : expr_ast.Node}
    (h : termCell t.scope e.val = (some x)) :
    termCell t.scope e.val = some x := h

theorem as_slice_val {us : expr_ast.universe_args.UniverseArgs} {sl : Slice U32}
    (h : expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok sl) : sl.val = Leap.EndStatement.UniverseArgs.toList us := by
  unfold expr_ast.universe_args.UniverseArgs.as_slice at h
  cases us with
  | none => cases Result.ok_injective h; rfl
  | some v =>
    simp only [lift, bind_ok, alloc.vec.Vec.as_slice] at h
    cases Result.ok_injective h
    rfl

theorem constantFp_spec {inp : parse.Input} {k : Nat} (hv : ViewsIdle inp k) {n : U32} {h : U128}
    (hc : ConstantFp inp n h) : SpecFpConstId inp n h.val := by
  obtain ⟨di, hdi, hf⟩ := hc
  obtain ⟨rfl, x, hx⟩ := (declaration_identity_idle hv n).mp hdi
  simp only [seed_eq, absorb_eq, lift, bind_ok] at hf
  cases Result.ok_injective hf
  refine ⟨⟨x, hx⟩, ?_⟩
  rw [ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val (specFpAbsorb_lt _ _),
    ofNat128_val seed_lt, show ({ toBitVec := (UScalar.cast UScalarTy.U64 n).bv } : UInt64) = UInt64.ofNat n.val from
      UInt64.toBitVec_inj.mp (cast64_u32 n)]
  rfl

theorem strOfString_bytes {s : String} {x : Str} (h : StdModel.strOfString s = Result.ok x) :
    x.val.map (fun b => b.val.toUInt8) = s.toUTF8.toList := by
  unfold StdModel.strOfString at h
  dsimp only at h
  split at h
  · cases Result.ok_injective h
    rw [show s.toUTF8 = s.toByteArray from rfl]
    simp only [Slice.from_val, List.map_map]
    conv_rhs => rw [← List.map_id s.toByteArray.toList]
    congr 1
    funext b
    simp
  · simp at h

/-- An expression's exact structural fingerprint is its independent one at the input's cells. -/
theorem exprFp_spec {inp : parse.Input} {k : Nat} (hv : ViewsIdle inp k)
    (hwfN : TermStoreWF inp.t.scope) (hwfL : ArenaWF inp.t.u.levels)
    (hwfK : ArenaWF inp.env.name_keys) {e : U32} {h : U128} (he : ExprFp inp e h) :
    SpecFpExpr inp e h.val := by
  induction he with
  | @bound _ idx _ hx habs =>
    simp only [seed_eq, absorb_eq, lift, bind_ok] at habs
    cases Result.ok_injective habs
    have hw : ({ toBitVec := (UScalar.cast UScalarTy.U64 idx).bv } : UInt64) = UInt64.ofNat idx.val :=
      UInt64.toBitVec_inj.mp (cast64_u32 idx)
    rw [ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt, hw]
    exact .bound (node_cell hwfN hx)
  | @free _ idx _ hx habs =>
    simp only [seed_eq, absorb_eq, lift, bind_ok] at habs
    cases Result.ok_injective habs
    have hw : ({ toBitVec := (UScalar.cast UScalarTy.U64 idx).bv } : UInt64) = UInt64.ofNat idx.val :=
      UInt64.toBitVec_inj.mp (cast64_u32 idx)
    rw [ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt, hw]
    exact .free (node_cell hwfN hx)
  | sort hx hl habs =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .sort (node_cell hwfN hx) (levelFp_spec hwfL hwfK hl)
  | @const _ _ us sl _ _ _ hx hsl hc h0 hargs =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, lift, bind_ok] at h0
    cases Result.ok_injective h0
    obtain ⟨hls, hf, hval⟩ := constArgsFp_spec hwfL hwfK hargs
    rw [as_slice_val hsl] at hf
    rw [hval, ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val (specFpAbsorbWide_lt _ _),
      ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    have hlen : ({ toBitVec := (UScalar.cast UScalarTy.U64 (Slice.len sl)).bv } : UInt64) =
        UInt64.ofNat (Leap.EndStatement.UniverseArgs.toList us).length := by
      apply UInt64.toNat_inj.mp
      change (UScalar.cast UScalarTy.U64 (Slice.len sl)).bv.toNat = _
      simp only [UScalar.cast, BitVec.toNat_setWidth]
      rw [show (Slice.len sl).bv.toNat = sl.val.length from Slice.len_val sl, as_slice_val hsl]
      simp [UScalarTy.numBits]
    rw [hlen]
    exact .const (node_cell hwfN hx) (constantFp_spec hv hc) hf
  | app hx _ _ habs iha ihb =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorbWide_lt _ _),
      ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .app (node_cell hwfN hx) iha ihb
  | lam hx _ _ habs iha ihb =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorbWide_lt _ _),
      ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .lam (node_cell hwfN hx) iha ihb
  | pi hx _ _ habs iha ihb =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorbWide_lt _ _),
      ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .pi (node_cell hwfN hx) iha ihb
  | letE hx _ _ _ habs iha ihb ihc =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, bind_ok] at habs
    cases Result.ok_injective habs
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorbWide_lt _ _),
      ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .letE (node_cell hwfN hx) iha ihb ihc
  | @proj _ _ idx _ _ _ _ hx hc _ habs iha =>
    simp only [seed_eq, absorb_eq, absorb_wide_eq, lift, bind_ok] at habs
    cases Result.ok_injective habs
    have hw : ({ toBitVec := (UScalar.cast UScalarTy.U64 idx).bv } : UInt64) = UInt64.ofNat idx.val :=
      UInt64.toBitVec_inj.mp (cast64_u32 idx)
    rw [ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _),
      ofNat128_val (specFpAbsorbWide_lt _ _), ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt, hw]
    exact .proj (node_cell hwfN hx) (constantFp_spec hv hc) iha
  | nat hx habs =>
    simp only [seed_eq, absorb_eq, lift, bind_ok, alloc.sync.Arc.deref] at habs
    rw [absorb_nat_val habs, ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt]
    exact .natLit (node_cell hwfN hx)
  | str hx habs =>
    simp only [seed_eq, absorb_eq, lift, bind_ok, alloc.sync.Arc.deref, alloc.string.String.as_str] at habs
    obtain ⟨s5, hs5, habs⟩ := bind_eq_ok habs
    simp only [core.str.Str.as_bytes] at habs
    obtain ⟨s6, hs6, habs⟩ := bind_eq_ok habs
    cases Result.ok_injective hs6
    rw [absorb_bytes_val habs, ofNat128_val (specFpAbsorb_lt _ _), ofNat128_val seed_lt, strOfString_bytes hs5]
    exact .strLit (node_cell hwfN hx)

/-- A fingerprint `fingerprint_of` returns from a valid cache on an idle input is the end statement's fingerprint of the
expression at that input. -/
theorem fingerprint_of_preInput {inp inp' : parse.Input} {k : Nat} (hv : ViewsIdle inp k)
    (hwfN : TermStoreWF inp.t.scope) (hwfL : ArenaWF inp.t.u.levels)
    (hwfK : ArenaWF inp.env.name_keys) (valid : FingerprintsValidFor inp inp.fingerprints) {e : U32}
    {r : core.result.Result U128 (error_ast.Error error.Diagnostic)}
    (h : declaration.identical.fingerprint_of inp e = Result.ok (r, inp')) :
    ∀ fp, r = .Ok fp → preInputFingerprint inp e fp := fun fp hr =>
  exprFp_spec hv hwfN hwfL hwfK (((fingerprint_of_valid h).2 hwfN valid).2 fp hr).2

#print axioms fingerprint_of_preInput

end Layered.Session
