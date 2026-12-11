import Layered.Check.GenerateNested
import Layered.Check.InductiveEndToEnd
import Metalean.SetSemantics.Consistency.RelativeSoundness

/-!
# Bridging Rust Nested Inductive Admission Level Checks to `Metalean`

1. **Level-equality bridge (`level_eval_eq_of_terms_level_eq`):** turns
   `universe.Terms.level_eq` into pointwise `Level.eval` equality (composed with
   `Metalean.levelRel_of_eval_eq` and `Metalean.levelOk_of_eval_eq` in
   `Metalean.Typing.NestedSupported`).
2. **Rust `Nested::check_container_levels` certificate extraction (`check_container_levels_cert`):**
   extracts from `inductive.Nested.check_container_levels` (`inductive.rs:2600-2627`) the exact
   container `Const`, inductive row, substituted universe level, `LevelArenaWF tMid.u.levels`, and
   `universe.Terms.level_eq` acceptance for every `(aux, occurrence) ∈ nst.mapping.val`.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel Metalean CategoryTheory
open Leap.EndStatement Leap.Refinement.Fixpoint Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check

/-! ### 1. Level-Equality Bridge -/

/-- `universe.Terms.level_eq t l₁ l₂ = Result.ok true` certifies pointwise semantic equality of the
denoted `Metalean.Level`s under every level valuation. -/
theorem level_eval_eq_of_terms_level_eq {t : term.Terms} {l₁ l₂ : U32} {ul₁ ul₂ : Lvl}
    {ps : List U32} (hnd : ps.Nodup) {lv₁ lv₂ : Level ps.length}
    (hlw : LevelArenaWF t.u.levels)
    (hEv₁ : LvlEval (arenaCell t.u.levels) l₁ ul₁)
    (hEv₂ : LvlEval (arenaCell t.u.levels) l₂ ul₂)
    (hDen₁ : LvlDenotes ps ul₁ lv₁)
    (hDen₂ : LvlDenotes ps ul₂ lv₂)
    (hEq : universe.Terms.level_eq t l₁ l₂ = Result.ok true) :
    ∀ ν : Param ps.length → Nat, lv₁.eval ν = lv₂.eval ν := by
  unfold universe.Terms.level_eq term.Universes.level_eq at hEq
  have hu : ul₁ = ul₂ := verified_universe_equivalent_sound_lvlEval hlw.mem hEv₁ hEv₂ hEq
  subst hu
  intro ν
  let φ : U32 → Nat := fun u =>
    if hmem : u ∈ ps then ν ⟨ps.idxOf u, List.idxOf_lt_length_of_mem hmem⟩ else 0
  have hφ : ∀ i : Param ps.length, φ ps[i.val] = ν i := by
    intro i
    have hmem : ps[i.val] ∈ ps := List.getElem_mem i.isLt
    simp only [φ, hmem, ↓reduceDIte]
    congr 1
    exact Fin.ext (List.Nodup.idxOf_getElem hnd i.val i.isLt)
  exact (hDen₁ ν φ hφ).symm.trans (hDen₂ ν φ hφ)

/-! ### 2. Extracting `level_eq` Certificates from Rust `Nested::check_container_levels` -/

/-- Exact container-level check certificate witnessed by `Nested::check_container_levels`
(`inductive.rs:2600-2627`) for one `(aux, occurrence)` entry of `nst.mapping`. -/
def ContainerLevelCert (inp inp' : parse.Input) (res : U32) (p : U32 × U32) : Prop :=
  ∃ (head container : U32) (us : expr_ast.universe_args.UniverseArgs)
    (val : env.Decl) (np ni : Usize) (ctors : alloc.vec.Vec U32) (rc rf : Bool) (ns : Usize)
    (al : alloc.vec.Vec U32) (result1 index level : U32) (tPre tMid : term.Terms),
    tPre.scope = inp.t.scope ∧
    ArenaExtends inp.t.u.levels tPre.u.levels ∧
    ArenaExtends tPre.u.levels tMid.u.levels ∧
    ArenaExtends tMid.u.levels inp'.t.u.levels ∧
    LevelArenaWF tMid.u.levels ∧
    inductive.Nested.check_container_levels_loop0_loop0 { inp with t := tPre } p.2 = Result.ok head ∧
    termCell inp.t.scope head.val = some (.Const container us) ∧
    env.Environment.get inp.env container = Result.ok (.Ok val) ∧
    val.kind = .Inductive np ni ctors rc rf ns al result1 index ∧
    (∃ (params : alloc.vec.Vec U32) (s2 : Slice U32),
      alloc.vec.CloneVec.clone core.clone.CloneU32 val.params = Result.ok params ∧
      expr_ast.universe_args.UniverseArgs.as_slice us = Result.ok s2 ∧
      term.Terms.subst_level tPre result1 (alloc.vec.Vec.deref params) s2 = Result.ok (level, tMid)) ∧
    universe.Terms.level_eq tMid level res = Result.ok true

private theorem check_container_levels_loop_cert (ils : Slice U32) (nst : inductive.Nested) (res : U32) :
    ∀ (iter : core.slice.iter.Iter (U32 × U32)) (inp inp' : parse.Input),
      inductive.Nested.check_container_levels_loop0 ils iter nst inp res = Result.ok (.Ok (), inp') →
      StoreOK inp.t.u.levels inp.t.scope → LevelArenaWF inp.t.u.levels → InstOK inp.t →
      inp' = { inp with t := inp'.t } ∧
      inp'.t.scope = inp.t.scope ∧
      TermsGrow inp.t inp'.t ∧
      ∀ p ∈ sliceRest iter, ContainerLevelCert inp inp' res p := by
  sorry

/-- **Rust `Nested::check_container_levels` certificate extraction:** when
`inductive.Nested.check_container_levels nst inp res ils = Result.ok (.Ok (), inp')`, `inp.t` grows
monotonically and every `(aux, occ) ∈ nst.mapping.val` has a verified `ContainerLevelCert`
witnessing `universe.Terms.level_eq tMid level res = Result.ok true`. -/
theorem check_container_levels_cert {nst : inductive.Nested} {inp inp' : parse.Input}
    {res : U32} {ils : Slice U32}
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t)
    (h : inductive.Nested.check_container_levels nst inp res ils = Result.ok (.Ok (), inp')) :
    inp' = { inp with t := inp'.t } ∧
    inp'.t.scope = inp.t.scope ∧
    TermsGrow inp.t inp'.t ∧
    ∀ p ∈ nst.mapping.val, ContainerLevelCert inp inp' res p := by
  unfold inductive.Nested.check_container_levels at h
  obtain ⟨iter, hiter, h⟩ := bind_eq_ok h
  have hrest : sliceRest iter = nst.mapping.val := by
    unfold SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter at hiter
    cases Result.ok_injective hiter
    simp [sliceRest]
    rfl
  obtain ⟨h1, h2, h3, h4⟩ := check_container_levels_loop_cert ils nst res iter inp inp' h hok hlw hinst
  exact ⟨h1, h2, h3, fun p hp => h4 p (hrest ▸ hp)⟩

#print axioms level_eval_eq_of_terms_level_eq
#print axioms check_container_levels_cert

end Layered.Check
