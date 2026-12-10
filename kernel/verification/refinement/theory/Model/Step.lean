module

public import Model.Host
public import Model.Const
public import Model.Quot
public import Model.Inductive
public import Model.Query

/-!
# Model transition system, invariant, and soundness

Milestone 1a §5: `RowsOf`, `CheckEv`, `Checks`, `Call`, `Outcome`, `K.FlushOK`, `Step`, `Inv`,
`Sound`, `inv_init`, `inv_step`, `sound_of_inv`, and `K_sound`.
-/

@[expose] public section

namespace Model

/-! ### Row layouts, check evidence, and host-parametric `Checks` -/

/-- Flagged row names installed in `before`. -/
def flaggedNames (before : List Entry) : List Name :=
  ((allRows before).filter fun r => r.unsafeFlag || r.partialFlag).map (·.name)

/-- Syntactic row layout installed by declaration `d` after `before`. -/
def RowsOf (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  match d with
  | .axiom sig false => RowsOfSafeConst before sig .axiom rs
  | .axiom sig true => RowsOfSingleFlagged before sig .axiom true false rs
  | .definition sig v h .safe => RowsOfSafeConst before sig (.definition v h) rs
  | .definition sig v h .«unsafe» => RowsOfSingleFlagged before sig (.definition v h) true false rs
  | .definition sig v h .«partial» => RowsOfSingleFlagged before sig (.definition v h) false true rs
  | .theorem sig _ => RowsOfSafeConst before sig .opaque rs
  | .opaque sig _ false => RowsOfSafeConst before sig .opaque rs
  | .opaque sig _ true => RowsOfSingleFlagged before sig .opaque true false rs
  | .quotient sig qk => RowsOfQuot before sig qk rs
  | .inductive np types =>
      BlockRows (logical before) (flaggedNames before) ⟨np, types⟩ rs
  | .mutualDefs defs sf => RowsOfMutualFlagged before defs sf rs

/-- Typed check evidence for declaration `d` with rows `rs` over predecessor `P`. -/
def CheckEv (P : Pred) (d : Decl) (rs : List Row) : Type :=
  match d with
  | .axiom sig false => ConstCheckEv P sig none false
  | .axiom _ true => PUnit
  | .definition sig v _ .safe => ConstCheckEv P sig (some v) false
  | .definition _ _ _ .«unsafe» => PUnit
  | .definition _ _ _ .«partial» => PUnit
  | .theorem sig v => ConstCheckEv P sig (some v) true
  | .opaque sig v false => ConstCheckEv P sig (some v) false
  | .opaque _ _ true => PUnit
  | .quotient sig _ => ConstCheckEv P sig none false
  | .inductive np types =>
      BlockCheckEv P ⟨np, types⟩ rs
  | .mutualDefs _ _ => PUnit

/-- Host-parametric check obligation: the evidence holds in every well-formed environment hosting
the declaration's dependency cone under any recursor-stable renaming. -/
def Checks (spelled : List Name) (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ (P : Pred) (ν : Renaming), Hosts P ν (cone spelled before d rs) → RecStable ν rs →
    Nonempty (CheckEv P (d.rename ν) (rs.map (·.rename ν)))

/-! ### Calls, outcomes, flush condition, and steps -/

inductive Call where
  | declare (d : Decl)
  | flush
  | query (q : Query)
  | checkpoint
  | commit
  | rollback
  | other
  deriving DecidableEq, Repr

/-- The unchecked entries pass their checks, each at its own position. -/
def K.FlushOK (k : K) : Prop :=
  ∀ i e, k.entries[i]? = some e → e.checked = false →
    Checks e.spelled (k.entries.take i) e.decl e.rows

inductive Outcome where
  | ok
  | err
  | answer (a : QueryAnswer)
  deriving DecidableEq, Repr

/-- Every constant referenced by a row of `rs` is a sibling row name, mentioned by `d`, in `sp`,
or already named in `cone sp before d List.nil` (co-signed Flag 2a-2). -/
def RefsInCone (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row) : Prop :=
  ∀ r ∈ rs, ∀ n ∈ r.refs,
    n ∈ rs.map (·.name) ∨ n ∈ d.mentions ∨ n ∈ sp ∨
    ∃ row ∈ cone sp before d List.nil, row.name = n

/-- `Step k c o k'`: call `c` in state `k` may return with outcome `o`, leaving `k'`. -/
inductive Step : K → Call → Outcome → K → Prop where
  | other {k o} : Step k .other o k
  | declareIdentical {k d} :
      k.failed = false → Identical k.entries d → Step k (.declare d) .ok k
  | declareNow {k d sp rs} :
      k.failed = false → Immediate d → sp ⊆ spelledNames → RowsOf k.entries d rs →
      Checks sp k.entries d rs →
      (∀ np types, d = .inductive np types →
        (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        RefsInCone sp k.entries d rs) →
      Step k (.declare d) .ok { k with entries := k.entries ++ ([⟨d, rs, true, sp⟩]) }
  | declareDeferred {k d sp rs} :
      k.failed = false → ¬ Immediate d → sp ⊆ spelledNames → RowsOf k.entries d rs →
      Step k (.declare d) .ok { k with entries := k.entries ++ ([⟨d, rs, false, sp⟩]) }
  | declareRefused {k d} :
      Step k (.declare d) .err { k with failed := true }
  | flush {k} :
      k.failed = false → k.FlushOK → Step k .flush .ok k.flushed
  | flushRefused {k} :
      Step k .flush .err { k with failed := true }
  | query {k q a} :
      k.failed = false → k.FlushOK → Answers k.flushed.entries q a →
      Step k (.query q) (.answer a) k.flushed
  | checkpoint {k} :
      k.failed = false → k.FlushOK →
      Step k .checkpoint .ok { k.flushed with marks := k.entries.length :: k.marks }
  | commit {k m ms} :
      k.failed = false → k.FlushOK → k.marks = m :: ms →
      Step k .commit .ok { k.flushed with marks := ms }
  | refusedBefore {k} (c : Call) :
      ((∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit) →
      Step k c .err k
  | refusedInFlush {k} (c : Call) :
      ((∃ q, c = .query q) ∨ c = .checkpoint ∨ c = .commit) →
      Step k c .err { k with failed := true }
  | refusedAfter {k} (c : Call) :
      ((∃ q, c = .query q) ∨ c = .checkpoint) → k.failed = false → k.FlushOK →
      Step k c .err k.flushed
  | rollback {k m ms} :
      k.marks = m :: ms →
      Step k .rollback .ok ⟨k.entries.take m, ms, false⟩
  | rollbackRefused {k} :
      Step k .rollback .err k

/-! ### Invariant and `inv_init` / `inv_step` -/

/-- The invariant of reachable model states. -/
structure Inv (k : K) : Prop where
  rows : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e → RowsOf (k.entries.take i) e.decl e.rows
  checks : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e → e.checked = true →
    Checks e.spelled (k.entries.take i) e.decl e.rows
  spelled : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e → e.spelled ⊆ spelledNames
  refsInCone : ∀ (i : Nat) (e : Entry), k.entries[i]? = some e →
    ∀ np types, e.decl = .inductive np types →
      (types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
      RefsInCone e.spelled (k.entries.take i) e.decl e.rows
  marks : k.marks.Pairwise (· ≥ ·) ∧ ∀ m ∈ k.marks, m ≤ k.entries.length

/-- The checked prefix denotes a well-formed, supported environment. -/
def Sound (k : K) : Prop :=
  ∃ P : Pred, P.rows = logical (checkedPrefix k.entries)

theorem inv_init : Inv K.init where
  rows i _ h := by simp [K.init] at h
  checks i _ h := by simp [K.init] at h
  spelled i _ h := by simp [K.init] at h
  refsInCone i _ h := by simp [K.init] at h
  marks := ⟨List.Pairwise.nil, fun _ h => by simp [K.init] at h⟩

/-! #### Invariance of `RowsOf` and `Checks` under setting `checked := true` -/

private def markChecked (es : List Entry) : List Entry :=
  es.map fun e => { e with checked := true }

private theorem allRows_markChecked (es : List Entry) :
    allRows (markChecked es) = allRows es := by
  simp [allRows, markChecked, List.flatMap_map]

private theorem logical_markChecked (es : List Entry) :
    logical (markChecked es) = logical es := by
  simp [logical, markChecked, List.flatMap_map]

private theorem flaggedNames_markChecked (es : List Entry) :
    flaggedNames (markChecked es) = flaggedNames es := by
  simp [flaggedNames, allRows_markChecked]

private theorem freshName_markChecked (es : List Entry) (n : Name) :
    FreshName (markChecked es) n ↔ FreshName es n := by
  simp [FreshName, allRows_markChecked]

private theorem indBlockSiblings_markChecked (es : List Entry) (n : Name) :
    indBlockSiblings (markChecked es) n = indBlockSiblings es n := by
  simp [indBlockSiblings, markChecked, List.flatMap_map]

private theorem coneStep_markChecked (es : List Entry) (rows : List Row) (cur : List Name) :
    coneStep (markChecked es) rows cur = coneStep es rows cur := by
  simp [coneStep, indBlockSiblings_markChecked]

private theorem coneIter_markChecked (es : List Entry) (rows : List Row) :
    ∀ k cur, coneIter (markChecked es) rows k cur = coneIter es rows k cur
  | 0, _ => rfl
  | k + 1, cur => by simp [coneIter, coneStep_markChecked, coneIter_markChecked]

private theorem cone_markChecked (sp : List Name) (es : List Entry) (d : Decl) (rs : List Row) :
    cone sp (markChecked es) d rs = cone sp es d rs := by
  simp [cone, logical_markChecked, coneIter_markChecked]

private theorem rowsOf_markChecked (es : List Entry) (d : Decl) (rs : List Row) :
    RowsOf (markChecked es) d rs ↔ RowsOf es d rs := by
  cases d with
  | «axiom» sig u =>
    cases u <;> simp [RowsOf, RowsOfSafeConst, RowsOfSingleFlagged, freshName_markChecked, allRows_markChecked]
  | definition sig v h sf =>
    cases sf <;> simp [RowsOf, RowsOfSafeConst, RowsOfSingleFlagged, freshName_markChecked, allRows_markChecked]
  | «theorem» sig v =>
    simp [RowsOf, RowsOfSafeConst, freshName_markChecked, allRows_markChecked]
  | «opaque» sig v u =>
    cases u <;> simp [RowsOf, RowsOfSafeConst, RowsOfSingleFlagged, freshName_markChecked, allRows_markChecked]
  | quotient sig qk =>
    simp [RowsOf, RowsOfQuot, freshName_markChecked, allRows_markChecked, logical_markChecked]
  | «inductive» np types =>
    simp [RowsOf, logical_markChecked, flaggedNames_markChecked]
  | mutualDefs defs sf =>
    simp [RowsOf, RowsOfMutualFlagged, freshName_markChecked, allRows_markChecked]

private theorem checks_markChecked (sp : List Name) (es : List Entry) (d : Decl) (rs : List Row) :
    Checks sp (markChecked es) d rs ↔ Checks sp es d rs := by
  simp [Checks, cone_markChecked]

private theorem inv_flushed {k : K} (h : Inv k) (hf : k.FlushOK) : Inv k.flushed where
  rows i e hi := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    dsimp only [K.flushed]
    rw [← List.map_take]
    exact (rowsOf_markChecked _ _ _).mpr (h.rows i e₀ he₀)
  checks i e hi _ := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    dsimp only [K.flushed]
    rw [← List.map_take]
    change Checks e₀.spelled (markChecked (k.entries.take i)) e₀.decl e₀.rows
    rw [checks_markChecked]
    cases hc : e₀.checked with
    | true => exact h.checks i e₀ he₀ hc
    | false => exact hf i e₀ he₀ hc
  spelled i e hi := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    exact h.spelled i e₀ he₀
  refsInCone i e hi np types hd hsafe := by
    simp only [K.flushed, List.getElem?_map, Option.map_eq_some_iff] at hi
    obtain ⟨e₀, he₀, rfl⟩ := hi
    dsimp only [K.flushed]
    rw [← List.map_take]
    change RefsInCone e₀.spelled (markChecked (k.entries.take i)) e₀.decl e₀.rows
    unfold RefsInCone
    rw [cone_markChecked]
    exact h.refsInCone i e₀ he₀ np types hd hsafe
  marks := by
    simpa [K.flushed] using h.marks

theorem inv_step {k c o k'} (h : Inv k) (hs : Step k c o k') : Inv k' := by
  cases hs with
  | other | declareIdentical | rollbackRefused | refusedBefore => exact h
  | declareRefused | flushRefused | refusedInFlush =>
    exact ⟨h.rows, h.checks, h.spelled, h.refsInCone, h.marks⟩
  | @declareNow d sp rs _ _ hsp hrows hchk hrefs =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.rows i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hrows
    · intro i e hi hck
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.checks i e hi hck
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hchk
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        exact h.spelled i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact hsp
    · intro i e hi np types hd hsafe
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.refsInCone i e hi np types hd hsafe
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hrefs np types hd hsafe
    · refine ⟨h.marks.1, fun m hm => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.le_trans (h.marks.2 m hm) (Nat.le_succ _)
  | @declareDeferred d sp rs _ hni hsp hrows =>
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.rows i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        rw [List.take_append_of_le_length (Nat.le_refl _), List.take_length]
        exact hrows
    · intro i e hi hck
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.checks i e hi hck
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        cases hck
    · intro i e hi
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        exact h.spelled i e hi
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact hsp
    · intro i e hi np types hd hsafe
      by_cases hlt : i < k.entries.length
      · rw [List.getElem?_append_left hlt] at hi
        rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]
        exact h.refsInCone i e hi np types hd hsafe
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hi
        have hiEq : i = k.entries.length := by
          have : i - k.entries.length < 1 := by
            by_contra hge
            rw [List.getElem?_eq_none (by simp; omega)] at hi
            cases hi
          omega
        subst hiEq
        simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hi
        subst hi
        exact False.elim (hni (by dsimp only at hd; rw [hd]; trivial))
    · refine ⟨h.marks.1, fun m hm => ?_⟩
      simp only [List.length_append, List.length_cons, List.length_nil]
      exact Nat.le_trans (h.marks.2 m hm) (Nat.le_succ _)
  | flush _ hf | query _ hf _ | refusedAfter _ _ _ hf =>
    exact inv_flushed h hf
  | checkpoint _ hf =>
    have hfl := inv_flushed h hf
    refine ⟨hfl.rows, hfl.checks, hfl.spelled, hfl.refsInCone, ?_, ?_⟩
    · exact List.Pairwise.cons (fun m hm => h.marks.2 m hm) h.marks.1
    · intro m hm
      simp only [K.flushed, List.length_map, List.mem_cons] at hm ⊢
      rcases hm with rfl | hm'
      · exact Nat.le_refl _
      · exact h.marks.2 m hm'
  | @commit m ms _ hf hmk =>
    have hfl := inv_flushed h hf
    refine ⟨hfl.rows, hfl.checks, hfl.spelled, hfl.refsInCone, ?_, ?_⟩
    · have hp := h.marks.1
      rw [hmk] at hp
      exact (List.pairwise_cons.mp hp).2
    · intro m' hm'
      simp only [K.flushed, List.length_map]
      exact h.marks.2 m' (by rw [hmk]; exact List.mem_cons_of_mem _ hm')
  | @rollback m ms hmk =>
    have hmLe : m ≤ k.entries.length := h.marks.2 m (by rw [hmk]; exact List.mem_cons_self ..)
    have hpw := h.marks.1
    rw [hmk] at hpw
    have ⟨hge, hpms⟩ := List.pairwise_cons.mp hpw
    refine ⟨?_, ?_, ?_, ?_, hpms, ?_⟩
    · intro i e hi
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact h.rows i e hi
    · intro i e hi hck
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact h.checks i e hi hck
    · intro i e hi
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      exact h.spelled i e hi
    · intro i e hi np types hd hsafe
      have hlt : i < m := by
        by_contra hge'
        rw [List.getElem?_eq_none (by simp; omega)] at hi
        cases hi
      rw [List.getElem?_take_of_lt hlt] at hi
      rw [List.take_take, Nat.min_eq_left (Nat.le_of_lt hlt)]
      exact h.refsInCone i e hi np types hd hsafe
    · intro m' hm'
      rw [List.length_take, Nat.min_eq_left hmLe]
      exact hge m' hm'

/-! ### `extendPred`, `extendPred_rows`, `sound_of_inv`, and `K_sound` -/

private theorem takeWhile_eq_take {α : Type*} (p : α → Bool) :
    ∀ (xs : List α), xs.takeWhile p = xs.take (xs.takeWhile p).length ∧
      ∀ i e, i < (xs.takeWhile p).length → xs[i]? = some e → p e = true
  | List.nil => ⟨rfl, fun _ _ h _ => by cases h⟩
  | x :: xs => by
    cases hx : p x with
    | false =>
      simp [List.takeWhile, hx]
    | true =>
      obtain ⟨ht, hp⟩ := takeWhile_eq_take p xs
      refine ⟨?_, ?_⟩
      · simp only [List.takeWhile, hx, List.length_cons, List.take_succ_cons]
        exact congrArg (x :: ·) ht
      · intro i e hi he
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at he
          subst he; exact hx
        | succ i' =>
          simp only [List.takeWhile, hx, List.length_cons] at hi
          simp only [List.getElem?_cons_succ] at he
          exact hp i' e (Nat.lt_of_succ_lt_succ hi) he

private theorem logical_safe_singleton {before : List Entry} {d : Decl} {sig : Signature} {k : Kind} {sp : List Name}
    {rs : List Row} (h : RowsOfSafeConst before sig k rs) :
    logical ([⟨d, rs, true, sp⟩]) = rs := by
  obtain ⟨_, _, _, rfl⟩ := h
  simp [logical]

private theorem logical_quot_singleton {before : List Entry} {d : Decl} {sig : Signature} {qk : QuotKind} {sp : List Name}
    {rs : List Row} (h : RowsOfQuot before sig qk rs) :
    logical ([⟨d, rs, true, sp⟩]) = rs := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ := h
  simp [logical]

/-- The predecessor after `d`, built structurally from its rows layout and check evidence
(exported for milestone 5's `trace_sim` and `realizes_step`). -/
noncomputable def extendPred (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} (hrows : RowsOf before d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) : Pred :=
  match d with
  | .axiom _ false => extendAxiom P hP hrows ev
  | .axiom _ true => P
  | .definition _ _ _ .safe => extendDef P hP hrows ev
  | .definition _ _ _ .«unsafe» => P
  | .definition _ _ _ .«partial» => P
  | .theorem _ _ => extendOpaque P hP hrows ev
  | .opaque _ _ false => extendOpaque P hP hrows ev
  | .opaque _ _ true => P
  | .quotient _ _ => extendQuot P hP hrows ev
  | .inductive np types =>
      extendBlock P (Eq.mp (congrArg (fun x => BlockRows x (flaggedNames before) ⟨np, types⟩ rs) hP.symm) hrows) ev hprov
  | .mutualDefs _ _ => P

theorem extendPred_axiom_unsafe (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {rs : List Row}
    (hrows : RowsOf before (.axiom sig true) rs) (ev : CheckEv P (.axiom sig true) rs)
    (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_def_unsafe (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {v : Term} {h : Hints} {rs : List Row}
    (hrows : RowsOf before (.definition sig v h .«unsafe») rs)
    (ev : CheckEv P (.definition sig v h .«unsafe») rs) (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_def_partial (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {v : Term} {h : Hints} {rs : List Row}
    (hrows : RowsOf before (.definition sig v h .«partial») rs)
    (ev : CheckEv P (.definition sig v h .«partial») rs) (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_opaque_unsafe (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {sig : Signature} {v : Term} {rs : List Row}
    (hrows : RowsOf before (.opaque sig v true) rs) (ev : CheckEv P (.opaque sig v true) rs)
    (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_mutualDefs (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {defs : List MutualDef} {sf : Safety} {rs : List Row}
    (hrows : RowsOf before (.mutualDefs defs sf) rs) (ev : CheckEv P (.mutualDefs defs sf) rs)
    (hprov : P.Provenance) :
    extendPred P hP hrows ev hprov = P := rfl

theorem extendPred_rows (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} {sp : List Name}
    (hrows : RowsOf before d rs) (ev : CheckEv P d rs) (hprov : P.Provenance) :
    (extendPred P hP hrows ev hprov).rows = P.rows ++ logical ([⟨d, rs, true, sp⟩]) := by
  cases d with
  | «axiom» sig u =>
    cases u with
    | false =>
      rw [logical_safe_singleton hrows]
      rfl
    | true =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
  | definition sig v hints sf =>
    cases sf with
    | safe =>
      rw [logical_safe_singleton hrows]
      rfl
    | «unsafe» =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
    | «partial» =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
  | «theorem» sig v =>
    rw [logical_safe_singleton hrows]
    rfl
  | «opaque» sig v u =>
    cases u with
    | false =>
      rw [logical_safe_singleton hrows]
      rfl
    | true =>
      rw [logical_single_flagged hrows, List.append_nil]
      rfl
  | quotient sig qk =>
    rw [logical_quot_singleton hrows]
    exact extendQuot_rows P hP hrows ev
  | «inductive» np types =>
    have hlog : logical ([⟨.inductive np types, rs, true, sp⟩]) =
        rs.filter (fun r => !r.unsafeFlag && !r.partialFlag) := by
      simp [logical]
    rw [hlog]
    exact extendBlock_rows P
      (Eq.mp (congrArg (fun x => BlockRows x (flaggedNames before) ⟨np, types⟩ rs) hP.symm) hrows)
      ev hprov
  | mutualDefs defs sf =>
    rw [logical_mutual_flagged hrows, List.append_nil]
    rfl

theorem extendPred_provenance (P : Pred) {before : List Entry} (hP : P.rows = logical before)
    {d : Decl} {rs : List Row} (hrows : RowsOf before d rs) (ev : CheckEv P d rs)
    (hprov : P.Provenance) : (extendPred P hP hrows ev hprov).Provenance := by
  cases d with
  | «axiom» sig u =>
    cases u with
    | false =>
      refine provenance_ext (P := P) (P' := extendAxiom P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocConst_extends (.axiom ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | true => exact hprov
  | definition sig v hints sf =>
    cases sf with
    | safe =>
      refine provenance_ext (P := P) (P' := extendDef P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocConst_extends (.def ev.A (Classical.choose (ev.valOk v rfl))) sig.name
          (fresh_of_rowsOfSafeConst P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | «unsafe» => exact hprov
    | «partial» => exact hprov
  | «theorem» sig v =>
    refine provenance_ext (P := P) (P' := extendOpaque P hP hrows ev)
      (Metalean.Env.Prefix.step .refl)
      (P.ρ.snocConst_extends (.opaque ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows))
      (fun r hr => List.mem_append_left rs hr) ?_ hprov
    intro ι η' hnot _
    cases η' with
    | there η₀ => exact False.elim (hnot η₀ rfl)
  | «opaque» sig v u =>
    cases u with
    | false =>
      refine provenance_ext (P := P) (P' := extendOpaque P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocConst_extends (.opaque ev.A) sig.name (fresh_of_rowsOfSafeConst P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | true => exact hprov
  | quotient sig qk =>
    cases qk with
    | type =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        (Metalean.Env.Prefix.step .refl)
        (P.ρ.snocQuotTy_extends (quotEqHead P hP hrows) sig.name (quotFresh P hP hrows))
        (fun r hr => List.mem_append_left rs hr) ?_ hprov
      intro ι η' hnot _
      cases η' with
      | there η₀ => exact False.elim (hnot η₀ rfl)
    | ctor =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        Metalean.Env.Prefix.refl
        (P.ρ.addCoord_extends sig.name (.quotMk (quotFamHead P hP hrows (by decide)))
          (quotFresh P hP hrows) (quotRoleFresh_ctor P hP hrows) (quotSeedPriv_ctor P hP hrows))
        (fun r hr => List.mem_append_left rs hr)
        (fun η' hnot _ => False.elim (hnot η' rfl)) hprov
    | lift =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        Metalean.Env.Prefix.refl
        (P.ρ.addCoord_extends sig.name (.quotLift (quotFamHead P hP hrows (by decide)))
          (quotFresh P hP hrows) (quotRoleFresh_lift P hP hrows) (quotSeedPriv_lift P hP hrows))
        (fun r hr => List.mem_append_left rs hr)
        (fun η' hnot _ => False.elim (hnot η' rfl)) hprov
    | ind =>
      refine provenance_ext (P := P) (P' := extendQuot P hP hrows ev)
        Metalean.Env.Prefix.refl
        (P.ρ.addCoord_extends sig.name (.quotInd (quotFamHead P hP hrows (by decide)))
          (quotFresh P hP hrows) (quotRoleFresh_ind P hP hrows) (quotSeedPriv_ind P hP hrows))
        (fun r hr => List.mem_append_left rs hr)
        (fun η' hnot _ => False.elim (hnot η' rfl)) hprov
  | «inductive» np types =>
    exact provenance_block P
      (Eq.mp (congrArg (fun x => BlockRows x (flaggedNames before) ⟨np, types⟩ rs) hP.symm) hrows)
      ev hprov
  | mutualDefs defs sf => exact hprov

theorem sound_of_inv {k : K} (h : Inv k) : Sound k := by
  obtain ⟨htake, hchkAll⟩ := takeWhile_eq_take (·.checked) k.entries
  let j := (k.entries.takeWhile (·.checked)).length
  have hjLe : j ≤ k.entries.length := by
    have : (k.entries.takeWhile (·.checked)).Sublist k.entries := List.takeWhile_sublist _
    exact this.length_le
  suffices hstep : ∀ i, i ≤ j → ∃ P : Pred, P.rows = logical (k.entries.take i) ∧ P.Provenance by
    obtain ⟨P, hP, _⟩ := hstep j (Nat.le_refl _)
    exact ⟨P, by rw [hP]; exact congrArg logical htake.symm⟩
  intro i
  induction i with
  | zero =>
    intro _
    exact ⟨Pred.seed, rfl, provenance_seed⟩
  | succ i ih =>
    intro hiLe
    have hiLt : i < j := hiLe
    have hiLen : i < k.entries.length := Nat.lt_of_lt_of_le hiLt hjLe
    obtain ⟨P, hP, hprov⟩ := ih (Nat.le_of_lt hiLt)
    let e := k.entries[i]
    have he : k.entries[i]? = some e := List.getElem?_eq_getElem hiLen
    have hck : e.checked = true := hchkAll i e hiLt he
    have hrows : RowsOf (k.entries.take i) e.decl e.rows := h.rows i e he
    have hchk : Checks e.spelled (k.entries.take i) e.decl e.rows := h.checks i e he hck
    have hhosts : Hosts P .id (cone e.spelled (k.entries.take i) e.decl e.rows) := by
      intro r hr
      rw [Row.rename_id, hP]
      exact (cone_sublist e.spelled (k.entries.take i) e.decl e.rows).subset hr
    have ⟨ev'⟩ := hchk P .id hhosts (RecStable.id e.rows)
    have hmapRows : e.rows.map (·.rename .id) = e.rows :=
      (List.map_congr_left fun r _ => r.rename_id).trans (List.map_id e.rows)
    have ev : CheckEv P e.decl e.rows := by
      rw [Decl.rename_id, hmapRows] at ev'
      exact ev'
    have htakeSucc : k.entries.take (i + 1) = k.entries.take i ++ ([e]) := by
      simp [List.take_add_one, he]
    refine ⟨extendPred P hP hrows ev hprov, ?_, extendPred_provenance P hP hrows ev hprov⟩
    rw [htakeSucc, logical_append, ← hP]
    have hlogE : logical ([e]) = logical ([⟨e.decl, e.rows, true, e.spelled⟩]) := by
      cases e; rfl
    rw [hlogE]
    exact extendPred_rows P hP hrows ev hprov

/-- Whatever the kernel accepted is derivable in the calculus from the declared safe axioms. -/
theorem K_sound {k : K} (h : Inv k) :
    ∃ P : Pred, P.rows = logical (checkedPrefix k.entries) :=
  sound_of_inv h

end Model
