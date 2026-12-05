import Layered.Check.EnvInvariant
import Layered.Nbe.Motives

/-! The consumer binding table on rows and support names retained at a verifier origin. -/

set_option autoImplicit false

open Aeneas.Std Metalean Metalean.Checker.Value Leap.EndStatement
open Layered.Nbe (GenContextC GenKnownMatch LogicalWorld WorldAgreesC)

namespace Layered.Check

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as}

def restrictTable (B : BindingTable E pre) (safeAt : U32 → Prop) [DecidablePred safeAt]
    (kept : Lean.Name → Prop) [DecidablePred kept] : BindingTable E pre :=
  { B with
    resolve := fun n => if safeAt n then B.resolve n else none
    support := fun sp => if kept sp then B.support sp else none }

variable (B : BindingTable E pre) (safeAt : U32 → Prop) [DecidablePred safeAt]
    (kept : Lean.Name → Prop) [DecidablePred kept]

theorem restrictTable_resolve_some {n occ} :
    (restrictTable B safeAt kept).resolve n = some occ ↔ safeAt n ∧ B.resolve n = some occ := by
  by_cases h : safeAt n <;> simp [restrictTable, h]

theorem restrictTable_support_some {sp occ} :
    (restrictTable B safeAt kept).support sp = some occ ↔ kept sp ∧ B.support sp = some occ := by
  by_cases h : kept sp <;> simp [restrictTable, h]

theorem restrictTable_denoteCoord {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    denoteCoord E (restrictTable B safeAt kept) rc us = denoteCoord E B rc us := by
  cases rc <;> rfl

theorem restrictTable_litC {ℓ : Nat} (sp : Lean.Name) (us : List (Level ℓ)) :
    litC E (restrictTable B safeAt kept) sp us = if kept sp then litC E B sp us else none := by
  simp only [litC, restrictTable_denoteCoord]
  by_cases h : kept sp <;> simp [restrictTable, h]

theorem restrictTable_litN {ℓ : Nat} (zero : kept `Nat.zero) (succ : kept `Nat.succ) (k : Nat) :
    litN E (restrictTable B safeAt kept) (ℓ := ℓ) k = litN E B k := by
  induction k with
  | zero => simp [litN, restrictTable_litC, zero]
  | succ k ih => simp [litN, restrictTable_litC, succ, ih]

theorem verifier_known_spellings :
    (fixedSpellings.take knownTexts.length).map (fun n => n.toString false) = knownTexts := by decide +kernel

/-- The observer retains the consumer slots for the fourteen names queried by Known. -/
def verifierObserver (g : GenContextC) : GenContextC where
  resolve sp := if sp ∈ fixedSpellings.take knownTexts.length then g.resolve sp else none
  domainOnly sp outside := by simp [g.domainOnly sp outside]
  injective := by
    intro a b n ha hb
    split at ha <;> try contradiction
    split at hb <;> try contradiction
    exact g.injective _ _ _ ha hb

theorem verifierObserver_resolve_some (g : GenContextC) {sp n} :
    (verifierObserver g).resolve sp = some n ↔ sp ∈ fixedSpellings.take knownTexts.length ∧ g.resolve sp = some n := by
  by_cases h : sp ∈ fixedSpellings.take knownTexts.length <;> simp [verifierObserver, h]

theorem verifierObserver_known {W : Layered.Nbe.World} {g : GenContextC} (known : GenKnownMatch W g) :
    GenKnownMatch W (verifierObserver g) := by
  rcases known with ⟨hn, hz, hs, hstr, hof, hc, hcn, hl, hnil, hcons, ht, hf, he, hand⟩
  constructor <;> simp only [verifierObserver] <;> split <;> first | assumption | contradiction

theorem verifierObserver_bool (g : GenContextC) : (verifierObserver g).resolve `Bool = none := by
  simp only [verifierObserver]
  split
  · exact False.elim ((by decide : `Bool ∉ fixedSpellings.take knownTexts.length) ‹_›)
  · rfl

def verifierSafeAt (origin : Layered.Nbe.World) (n : U32) : Prop :=
  ∃ d, origin.decl n = some d ∧ d.Safe

open Classical in
noncomputable def verifierOriginTable (B : BindingTable E pre) (origin : Layered.Nbe.World) (g : GenContextC) :
    BindingTable E pre :=
  restrictTable B (verifierSafeAt origin) fun sp =>
    ∃ n, (verifierObserver g).resolve sp = some n ∧ verifierSafeAt origin n

theorem verifierOriginTable_resolve_some (origin : Layered.Nbe.World) (g : GenContextC) {n occ} :
    (verifierOriginTable B origin g).resolve n = some occ ↔ verifierSafeAt origin n ∧ B.resolve n = some occ := by
  classical
  exact restrictTable_resolve_some ..

theorem verifierOriginTable_support_some (origin : Layered.Nbe.World) (g : GenContextC) {sp occ} :
    (verifierOriginTable B origin g).support sp = some occ ↔
      (∃ n, (verifierObserver g).resolve sp = some n ∧ verifierSafeAt origin n) ∧ B.support sp = some occ := by
  classical
  exact restrictTable_support_some ..

open Classical in
/-- The support and row resolution agree at each observed spelling, including absent and flagged origin rows. -/
theorem verifierOriginTable_spellings {origin consumer : Layered.Nbe.World} {g : GenContextC}
    {L : LogicalWorld} {K : U32 → Prop} (agreement : WorldAgreesC consumer g K L)
    (preserve : ∀ n, verifierSafeAt origin n → verifierSafeAt consumer n)
    (sp : Lean.Name) (fixed : sp ∈ fixedSpellings) :
    let table := verifierOriginTable L.B origin g
    match (verifierObserver g).resolve sp with
    | none => table.support sp = none
    | some n =>
      match origin.decl n with
      | none => table.support sp = none
      | some d => if d.Safe then ∃ occ, table.resolve n = some occ ∧ table.support sp = some occ
                  else table.support sp = none := by
  classical
  dsimp only
  cases found : (verifierObserver g).resolve sp with
  | none => simp [verifierOriginTable, restrictTable, found]
  | some n =>
    have consumerSlot := ((verifierObserver_resolve_some g).1 found).2
    cases row : origin.decl n with
    | none => simp [verifierOriginTable, restrictTable, found, verifierSafeAt, row]
    | some d =>
      by_cases good : d.Safe
      · simp only [row, good, ↓reduceIte]
        have safeOrigin : verifierSafeAt origin n := ⟨d, row, good⟩
        obtain ⟨d', row', good'⟩ := preserve n safeOrigin
        have both := agreement.spellingsAgree sp fixed
        simp only [consumerSlot, row', good'.1, good'.2, and_self, ↓reduceIte] at both
        obtain ⟨occ, res, supp⟩ := both
        exact ⟨occ, (verifierOriginTable_resolve_some _ _ _).2 ⟨safeOrigin, res⟩,
          (verifierOriginTable_support_some _ _ _).2 ⟨⟨n, found, safeOrigin⟩, supp⟩⟩
      · simp [good, verifierOriginTable, restrictTable, found, verifierSafeAt, row]

/-- The consumer's Peano typing clause transfers when verification retains all three Nat slots. -/
theorem verifierOriginTable_nat {origin consumer : Layered.Nbe.World} {g : GenContextC}
    {L : LogicalWorld} {K : U32 → Prop} (agreement : WorldAgreesC consumer g K L)
    (preserve : ∀ n, verifierSafeAt origin n → verifierSafeAt consumer n)
    (slots : ∀ sp ∈ [`Nat, `Nat.zero, `Nat.succ],
      ∃ n, (verifierObserver g).resolve sp = some n ∧ verifierSafeAt origin n) :
    let table := verifierOriginTable L.B origin g
    ∃ natT : Expr L.ζ 0 0, litC L.E table `Nat List.nil = some natT ∧
      (∀ k : Nat, ∃ t : Expr L.ζ 0 0, litN L.E table k = some t ∧ (L.E[.nil] ⊢ t : natT)) ∧
      (∃ t : Expr L.ζ 0 0, litC L.E table `Nat.zero List.nil = some t) ∧
      (∃ t : Expr L.ζ 0 0, litC L.E table `Nat.succ List.nil = some t) := by
  classical
  have reserved := agreement.reservedBuiltins
  have slot {sp} (member : sp ∈ [`Nat, `Nat.zero, `Nat.succ]) :
      ∃ n d, g.resolve sp = some n ∧ consumer.decl n = some d ∧ d.Safe := by
    obtain ⟨n, resolved, safe⟩ := slots sp member
    obtain ⟨d, row, good⟩ := preserve n safe
    exact ⟨n, d, ((verifierObserver_resolve_some g).1 resolved).2, row, good⟩
  have nat := slots `Nat (by simp)
  have zero := slots `Nat.zero (by simp)
  have succ := slots `Nat.succ (by simp)
  obtain ⟨n, d, hn, hd, safe⟩ := slot (sp := `Nat) (by simp)
  obtain ⟨natT, ty, literals⟩ := reserved.1 n d hn hd safe
  obtain ⟨z, dz, hz, hdz, safeZ⟩ := slot (sp := `Nat.zero) (by simp)
  obtain ⟨s, ds, hs, hds, safeS⟩ := slot (sp := `Nat.succ) (by simp)
  dsimp only
  simp only [verifierOriginTable, restrictTable_litC, nat, zero, succ, ↓reduceIte,
    restrictTable_litN L.B (verifierSafeAt origin)
      (fun sp => ∃ n, (verifierObserver g).resolve sp = some n ∧ verifierSafeAt origin n) zero succ]
  exact ⟨natT, ty, literals, reserved.2.1 z dz hz hdz safeZ, reserved.2.2.1 s ds hs hds safeS⟩

end Layered.Check
