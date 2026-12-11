module

public import Model.Host
public import Model.Inductive.Layout

/-!
# Host transport for `BlockLayoutPos` and `BlockUnsafeLayout` (milestone 1c §1.2)

Defines `BlockSyn.keep` (pruning `unaryGadgets`, `binaryGadgets`, and `containers` to the
dependency cone without changing any dependent field of `BlockSyn`), proves dependency-cone
closure (`cone_refs_closed`, `cone_siblings_closed`), proves structural renaming commutation
for `DExpr`, `OpenTerm`, `GenTerm`, `UnannotatesT`, `ExposeStepT`, `FormerOpensT`, `FieldWalkT`,
`ReplaceQueueAt`, `GenerateViewsT`, `RestoreViewsT`, `GenRestoreOK`, `UniformOccsOK`, and
proves `blockUnsafeLayout_hosts`, `blockLayoutPos_rows_rename`, and `blockLayoutPos_hosts`.
-/

@[expose] public section

namespace Model

open Leap.EndStatement (RawUniv)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt
  ContainerHit SiblingsAt privApp ReplaceBodyAt ReplaceCtorsAt ReplaceQueueAt
  sessionLitSupport univCopy natLiteralNames stringLiteralNames)

/-! ### 1. `BlockSyn.keep` -/

/-- Prune unused gadget names and unused container catalogue entries by `keepFn`, leaving `registry`,
`outss`, `restored`, and every dependent field of `BlockSyn` unchanged by `rfl`. -/
def BlockSyn.keep {b : BlockDecl} (syn : BlockSyn b) (keepFn : Name → Bool) : BlockSyn b :=
  { syn with
    unaryGadgets := syn.unaryGadgets.filter keepFn
    binaryGadgets := syn.binaryGadgets.filter keepFn
    containers := syn.containers.filter (fun nc => keepFn nc.1) }

/-! ### 2. Dependency cone closure -/

private theorem mem_coneStep_of_mem {before : List Entry} {rows : List Row} {cur : List Name}
    {n : Name} (h : n ∈ cur) : n ∈ coneStep before rows cur := by
  simp only [coneStep, List.mem_append]
  exact Or.inl h

private theorem coneStep_mono {before : List Entry} {rows : List Row} {c₁ c₂ : List Name}
    (h : ∀ n, n ∈ c₁ → n ∈ c₂) {n : Name} (hn : n ∈ coneStep before rows c₁) :
    n ∈ coneStep before rows c₂ := by
  simp only [coneStep, List.mem_append, List.mem_flatMap] at hn ⊢
  rcases hn with h1 | ⟨r, hr, h2⟩
  · exact Or.inl (h n h1)
  · refine Or.inr ⟨r, hr, ?_⟩
    by_cases hc : c₁.contains r.name
    · simp only [hc, ↓reduceIte] at h2
      have hc2 : c₂.contains r.name = true := by
        rw [List.contains_iff_mem] at hc ⊢; exact h r.name hc
      simp only [hc2, ↓reduceIte]; exact h2
    · simp only [hc, Bool.false_eq_true, ↓reduceIte] at h2; cases h2

private theorem mem_coneIter_of_mem {before : List Entry} {rows : List Row} :
    ∀ (k : Nat) {cur : List Name} {n : Name}, n ∈ cur → n ∈ coneIter before rows k cur
  | 0, _, _, h => h
  | k + 1, _, _, h => mem_coneIter_of_mem k (mem_coneStep_of_mem h)

private theorem coneIter_mono {before : List Entry} {rows : List Row} :
    ∀ (k : Nat) {c₁ c₂ : List Name},
      (∀ n, n ∈ c₁ → n ∈ c₂) → ∀ n, n ∈ coneIter before rows k c₁ → n ∈ coneIter before rows k c₂
  | 0, _, _, h, n, hn => h n hn
  | k + 1, _, _, h, n, hn => coneIter_mono k (fun _ hx => coneStep_mono h hx) n hn

private theorem coneIter_succ_right (before : List Entry) (rows : List Row) :
    ∀ (k : Nat) (cur : List Name),
      coneIter before rows (k + 1) cur = coneStep before rows (coneIter before rows k cur)
  | 0, _ => rfl
  | k + 1, cur => by
    simp only [coneIter]
    exact coneIter_succ_right before rows k (coneStep before rows cur)

private theorem coneIter_le {before : List Entry} {rows : List Row} {k₁ k₂ : Nat}
    (hle : k₁ ≤ k₂) {cur : List Name} {n : Name}
    (hn : n ∈ coneIter before rows k₁ cur) : n ∈ coneIter before rows k₂ cur := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact hn
  | succ d ih =>
    rw [← Nat.add_assoc, coneIter_succ_right]
    exact mem_coneStep_of_mem ih

private theorem filter_length_le_of_imp {α : Type _} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) :
    ∀ (l : List α), (l.filter p).length ≤ (l.filter q).length
  | [] => Nat.le_refl 0
  | x :: xs => by
    simp only [List.filter_cons]
    cases hp : p x with
    | false =>
      cases hq : q x with
      | false => exact filter_length_le_of_imp h xs
      | true => exact Nat.le_trans (filter_length_le_of_imp h xs) (Nat.le_succ _)
    | true =>
      rw [h x hp]
      exact Nat.succ_le_succ (filter_length_le_of_imp h xs)

private theorem filter_length_lt_of_witness {α : Type _} {p q : α → Bool}
    (h : ∀ x, p x = true → q x = true) {l : List α} {a : α}
    (ha : a ∈ l) (hpa : p a = false) (hqa : q a = true) :
    (l.filter p).length < (l.filter q).length := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.filter_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · rw [hpa, hqa]
      exact Nat.lt_succ_of_le (filter_length_le_of_imp h xs)
    · cases hp : p x with
      | false =>
        cases hq : q x with
        | false => exact ih hxs
        | true => exact Nat.lt_succ_of_lt (ih hxs)
      | true =>
        rw [h x hp]
        exact Nat.succ_lt_succ (ih hxs)

private theorem coneStep_eq_rows_of_same_rows {before : List Entry} {rows : List Row}
    {c₁ c₂ : List Name}
    (_hsub : ∀ n, n ∈ c₁ → n ∈ c₂)
    (hsame : ∀ r ∈ rows, r.name ∈ c₂ → r.name ∈ c₁) :
    ∀ r ∈ rows, r.name ∈ coneStep before rows c₂ → r.name ∈ coneStep before rows c₁ := by
  intro r _ hr
  simp only [coneStep, List.mem_append, List.mem_flatMap] at hr ⊢
  rcases hr with h1 | ⟨r', hr', h2⟩
  · exact Or.inl (hsame r ‹r ∈ rows› h1)
  · by_cases hc2 : c₂.contains r'.name
    · simp only [hc2, ↓reduceIte] at h2
      have hmem1 : r'.name ∈ c₁ := hsame r' hr' (List.contains_iff_mem.mp hc2)
      have hc1 : c₁.contains r'.name = true := List.contains_iff_mem.mpr hmem1
      exact Or.inr ⟨r', hr', by rw [hc1]; exact h2⟩
    · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at h2; cases h2

private theorem coneIter_stable_from {before : List Entry} {rows : List Row} {seed : List Name}
    {k : Nat}
    (hstab : ∀ r ∈ rows, r.name ∈ coneIter before rows (k + 1) seed → r.name ∈ coneIter before rows k seed) :
    ∀ m (r : Row), r ∈ rows → r.name ∈ coneIter before rows (k + m) seed → r.name ∈ coneIter before rows k seed
  | 0, _, _, h => h
  | m + 1, r, hr, h => by
    rw [← Nat.add_assoc, coneIter_succ_right] at h
    have h1 := coneStep_eq_rows_of_same_rows
      (fun _ hx => coneIter_le (Nat.le_add_right k m) hx)
      (fun r' hr' h' => coneIter_stable_from hstab m r' hr' h') r hr h
    rw [← coneIter_succ_right] at h1
    exact hstab r hr h1

/-- Fixed-point theorem: `coneIter before rows rows.length seed` is closed under one more `coneStep`
for every row in `rows`. -/
theorem coneIter_fixedPoint (before : List Entry) (rows : List Row) (seed : List Name) :
    ∀ r ∈ rows, r.name ∈ coneStep before rows (coneIter before rows rows.length seed) →
      r.name ∈ coneIter before rows rows.length seed := by
  let count : Nat → Nat := fun k => (rows.filter fun r => (coneIter before rows k seed).contains r.name).length
  by_cases hex : ∃ k, k < rows.length ∧
      ∀ r ∈ rows, r.name ∈ coneIter before rows (k + 1) seed → r.name ∈ coneIter before rows k seed
  · obtain ⟨k, hkl, hstab⟩ := hex
    intro r hr hstep
    rw [← coneIter_succ_right] at hstep
    have h1 := coneIter_stable_from hstab (rows.length + 1 - k) r hr
      (by rwa [show k + (rows.length + 1 - k) = rows.length + 1 by omega])
    exact coneIter_le (Nat.le_of_lt hkl) h1
  · -- Otherwise `count` strictly increases at every step `0 .. rows.length`, so `count rows.length = rows.length`:
    have hstrict : ∀ k, k < rows.length → count k < count (k + 1) := by
      intro k hk
      have hnot : ¬ ∀ r ∈ rows, r.name ∈ coneIter before rows (k + 1) seed →
          r.name ∈ coneIter before rows k seed := fun h => hex ⟨k, hk, h⟩
      have hexW : ∃ r ∈ rows, r.name ∈ coneIter before rows (k + 1) seed ∧
          r.name ∉ coneIter before rows k seed := by
        by_contra hno
        apply hnot
        intro r hr hmem
        by_contra hnm
        exact hno ⟨r, hr, hmem, hnm⟩
      obtain ⟨r, hr, hmem1, hnot0⟩ := hexW
      refine filter_length_lt_of_witness (fun x hx => ?_) hr ?_ ?_
      · rw [List.contains_iff_mem] at hx ⊢
        exact coneIter_le (Nat.le_succ k) hx
      · cases hc : (coneIter before rows k seed).contains r.name with
        | false => rfl
        | true => exact absurd (List.contains_iff_mem.mp hc) hnot0
      · exact List.contains_iff_mem.mpr hmem1
    have hge : ∀ k, k ≤ rows.length → k ≤ count k := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (Nat.le_of_succ_le hk)
        have h2 := hstrict k (Nat.lt_of_succ_le hk)
        omega
    have hfull : count rows.length = rows.length :=
      Nat.le_antisymm (List.length_filter_le _ _) (hge rows.length le_rfl)
    intro r hr _
    have hnotF : (coneIter before rows rows.length seed).contains r.name = true := by
      cases hc : (coneIter before rows rows.length seed).contains r.name with
      | true => rfl
      | false =>
        have hlt : count rows.length < (rows.filter (fun _ => true)).length :=
          filter_length_lt_of_witness (fun _ _ => rfl) hr hc rfl
        simp only [List.filter_true] at hlt
        omega
    exact List.contains_iff_mem.mp hnotF

theorem cone_mem_logical {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r : Row} (h : r ∈ cone sp before d rs) : r ∈ logical before :=
  (List.mem_filter.mp h).1

theorem cone_seed_mem {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r : Row} (hr : r ∈ logical before)
    (hseed : r.name ∈ d.mentions ++ sp ++ rs.flatMap Row.refs) :
    r ∈ cone sp before d rs := by
  simp only [cone, List.mem_filter]
  exact ⟨hr, List.contains_iff_mem.mpr (mem_coneIter_of_mem _ hseed)⟩

theorem cone_of_name_mem {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r : Row} (hr : r ∈ logical before)
    (hmem : r.name ∈ (cone sp before d rs).map (·.name)) :
    r ∈ cone sp before d rs := by
  obtain ⟨r', hr', hnm⟩ := List.mem_map.mp hmem
  simp only [cone, List.mem_filter] at hr' ⊢
  exact ⟨hr, hnm ▸ hr'.2⟩

theorem cone_refs_closed {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r r' : Row} (hr : r ∈ cone sp before d rs) (href : r'.name ∈ r.refs)
    (hr' : r' ∈ logical before) :
    r' ∈ cone sp before d rs := by
  simp only [cone, List.mem_filter] at hr ⊢
  refine ⟨hr', List.contains_iff_mem.mpr (coneIter_fixedPoint before (logical before) _ r' hr' ?_)⟩
  simp only [coneStep, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨r, hr.1, by rw [hr.2]; exact List.mem_append_left _ href⟩

theorem cone_siblings_closed {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r r' : Row} (hr : r ∈ cone sp before d rs) (hsib : r'.name ∈ indBlockSiblings before r.name)
    (hr' : r' ∈ logical before) :
    r' ∈ cone sp before d rs := by
  simp only [cone, List.mem_filter] at hr ⊢
  refine ⟨hr', List.contains_iff_mem.mpr (coneIter_fixedPoint before (logical before) _ r' hr' ?_)⟩
  simp only [coneStep, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨r, hr.1, by rw [hr.2]; exact List.mem_append_right _ hsib⟩

theorem hosts_mem_of_name {rows' : List Row} {ν : Renaming} {sp : List Name} {before : List Entry}
    {d : Decl} {rs : List Row}
    (hH : ∀ r ∈ cone sp before d rs, r.rename ν ∈ rows')
    {r : Row} (hr : r ∈ logical before)
    (hnm : r.name ∈ (cone sp before d rs).map (·.name)) :
    r.rename ν ∈ rows' :=
  hH r (cone_of_name_mem hr hnm)

/-! ### 3. Structural renaming commutation lemmas -/

theorem sessionHead_rename_inj (ν : Renaming) : Function.Injective (SessionHead.rename ν) := by
  intro h₁ h₂ heq
  cases h₁ <;> cases h₂ <;> simp [SessionHead.rename] at heq
  · exact congrArg SessionHead.name (ν.inj heq)
  · exact congrArg SessionHead.priv heq

theorem genHead_rename_inj (ν : Renaming) : Function.Injective (GenHead.rename ν) := by
  intro h₁ h₂ heq
  cases h₁ <;> cases h₂ <;> simp [GenHead.rename] at heq
  · exact congrArg GenHead.name (ν.inj heq)
  · exact congrArg GenHead.privFam heq
  · exact congrArg₂ GenHead.privCtor heq.1 heq.2
  · exact congrArg GenHead.privRec heq

theorem openTerm_rename_toOpen (ν : Renaming) :
    ∀ t : Term, OpenTerm.rename ν t.toOpen = (t.rename ν).toOpen
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => rfl
  | .const _ _ => rfl
  | .app f a => congrArg₂ OpenTermH.app (openTerm_rename_toOpen ν f) (openTerm_rename_toOpen ν a)
  | .lam d b => congrArg₂ OpenTermH.lam (openTerm_rename_toOpen ν d) (openTerm_rename_toOpen ν b)
  | .pi d b => congrArg₂ OpenTermH.pi (openTerm_rename_toOpen ν d) (openTerm_rename_toOpen ν b)
  | .letE t v b => by
    change OpenTermH.letE (OpenTerm.rename ν t.toOpen) (OpenTerm.rename ν v.toOpen)
      (OpenTerm.rename ν b.toOpen) = _
    rw [openTerm_rename_toOpen ν t, openTerm_rename_toOpen ν v, openTerm_rename_toOpen ν b]; rfl
  | .proj _ _ s => congrArg (OpenTermH.proj _ _) (openTerm_rename_toOpen ν s)

theorem openTermH_mapHead_spine {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) :
    ∀ e : OpenTermH Hd₁,
      (e.mapHead f).spine = (e.spine.1.mapHead f, e.spine.2.map (OpenTermH.mapHead f))
  | .app fn a => by
    simp only [OpenTermH.mapHead, OpenTermH.spine, openTermH_mapHead_spine f fn, List.map_append,
      List.map_cons, List.map_nil]
  | .bound _ | .free _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .strLit _ => rfl

theorem openTermH_mapHead_apps {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (fn : OpenTermH Hd₁)
    (args : List (OpenTermH Hd₁)) :
    (fn.apps args).mapHead f = (fn.mapHead f).apps (args.map (OpenTermH.mapHead f)) := by
  induction args generalizing fn with
  | nil => rfl
  | cons a as ih => exact ih (fn.app a)

theorem openTermH_mapHead_mapVars {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂)
    {onB₁ onF₁ : Nat → Nat → OpenTermH Hd₁} {onB₂ onF₂ : Nat → Nat → OpenTermH Hd₂}
    (hB : ∀ d i, (onB₁ d i).mapHead f = onB₂ d i)
    (hF : ∀ d x, (onF₁ d x).mapHead f = onF₂ d x) :
    ∀ (d : Nat) (e : OpenTermH Hd₁),
      (e.mapVars onB₁ onF₁ d).mapHead f = (e.mapHead f).mapVars onB₂ onF₂ d
  | d, .bound i => hB d i
  | d, .free x => hF d x
  | _, .sort _ | _, .const _ _ | _, .natLit _ | _, .strLit _ => rfl
  | d, .app fn a => congrArg₂ OpenTermH.app
      (openTermH_mapHead_mapVars f hB hF d fn) (openTermH_mapHead_mapVars f hB hF d a)
  | d, .lam t b => congrArg₂ OpenTermH.lam
      (openTermH_mapHead_mapVars f hB hF d t) (openTermH_mapHead_mapVars f hB hF (d + 1) b)
  | d, .pi t b => congrArg₂ OpenTermH.pi
      (openTermH_mapHead_mapVars f hB hF d t) (openTermH_mapHead_mapVars f hB hF (d + 1) b)
  | d, .letE t w b => by
    change OpenTermH.letE _ _ _ = OpenTermH.letE _ _ _
    rw [openTermH_mapHead_mapVars f hB hF d t, openTermH_mapHead_mapVars f hB hF d w,
      openTermH_mapHead_mapVars f hB hF (d + 1) b]
  | d, .proj _ _ s => congrArg (OpenTermH.proj _ _) (openTermH_mapHead_mapVars f hB hF d s)

theorem openTermH_mapHead_shift {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (v : OpenTermH Hd₁) (n : Nat) :
    (v.shift n).mapHead f = (v.mapHead f).shift n :=
  openTermH_mapHead_mapVars f (fun _ _ => rfl) (fun _ _ => rfl) 0 v

theorem openTermH_mapHead_substOne {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (v : OpenTermH Hd₁)
    (e : OpenTermH Hd₁) (k : Nat) :
    (e.substOne v k).mapHead f = (e.mapHead f).substOne (v.mapHead f) k :=
  openTermH_mapHead_mapVars f
    (fun d i => by
      by_cases h1 : i < d
      · simp [h1, OpenTermH.mapHead]
      · by_cases h2 : i = d
        · simp [h2, openTermH_mapHead_shift]
        · simp [h1, h2, OpenTermH.mapHead])
    (fun _ _ => rfl) k e

theorem openTermH_mapHead_abstractOne {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (x : Nat)
    (e : OpenTermH Hd₁) :
    (e.abstractOne x).mapHead f = (e.mapHead f).abstractOne x :=
  openTermH_mapHead_mapVars f
    (fun _ _ => rfl)
    (fun d j => by by_cases h : j = x <;> simp [h, OpenTermH.mapHead]) 0 e

theorem openTermH_mapHead_bindRaw {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (isLam : Bool)
    (bs : List (OpenBinderH Hd₁)) (body : OpenTermH Hd₁) :
    (OpenTermH.bindRaw isLam bs body).mapHead f =
      OpenTermH.bindRaw isLam (bs.map fun b => (b.1, b.2.mapHead f)) (body.mapHead f) := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases isLam with
    | false =>
      change (b.2.pi ((OpenTermH.bindRaw false bs body).abstractOne b.1)).mapHead f =
        (b.2.mapHead f).pi ((OpenTermH.bindRaw false (bs.map fun b => (b.1, b.2.mapHead f)) (body.mapHead f)).abstractOne b.1)
      simp only [OpenTermH.mapHead, openTermH_mapHead_abstractOne, ih]
    | true =>
      change (b.2.lam ((OpenTermH.bindRaw true bs body).abstractOne b.1)).mapHead f =
        (b.2.mapHead f).lam ((OpenTermH.bindRaw true (bs.map fun b => (b.1, b.2.mapHead f)) (body.mapHead f)).abstractOne b.1)
      simp only [OpenTermH.mapHead, openTermH_mapHead_abstractOne, ih]

theorem openTermH_mapHead_vars {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (bs : List (OpenBinderH Hd₁)) :
    (OpenTermH.vars bs).map (OpenTermH.mapHead f) =
      OpenTermH.vars (bs.map fun b => (b.1, b.2.mapHead f)) := by
  induction bs with
  | nil => rfl
  | cons b bs _ => simp [OpenTermH.vars, OpenTermH.mapHead]

theorem openTermH_mapHead_openPis {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) :
    ∀ (e : OpenTermH Hd₁) (vs : List (OpenTermH Hd₁)),
      (e.openPis vs).map (OpenTermH.mapHead f) =
        (e.mapHead f).openPis (vs.map (OpenTermH.mapHead f))
  | _, [] => rfl
  | .pi _ b, v :: vs => by
    simp only [OpenTermH.openPis, OpenTermH.mapHead, List.map_cons,
      ← openTermH_mapHead_substOne, openTermH_mapHead_openPis f]
  | .bound _, _ :: _ | .free _, _ :: _ | .sort _, _ :: _ | .const _ _, _ :: _
  | .app _ _, _ :: _ | .lam _ _, _ :: _ | .letE _ _ _, _ :: _ | .proj _ _ _, _ :: _
  | .natLit _, _ :: _ | .strLit _, _ :: _ => rfl

theorem openTermH_mapHead_openAt {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (xs : List Nat) (e : OpenTermH Hd₁) :
    (e.openAt xs).mapHead f = (e.mapHead f).openAt xs := by
  unfold OpenTermH.openAt
  have hgo : ∀ (t : OpenTermH Hd₁) (d : Nat),
      (t.mapVars
        (fun d i => if h : d ≤ i ∧ i - d < xs.length then .free (xs[xs.length - 1 - (i - d)]'(by omega)) else .bound i)
        (fun _ x => .free x) d).mapHead f =
      (t.mapHead f).mapVars
        (fun d i => if h : d ≤ i ∧ i - d < xs.length then .free (xs[xs.length - 1 - (i - d)]'(by omega)) else .bound i)
        (fun _ x => .free x) d := by
    intro t
    induction t with
    | bound i => intro d; simp only [OpenTermH.mapVars, OpenTermH.mapHead]; split <;> rfl
    | free _ | sort _ | const _ _ | natLit _ | strLit _ => intro _; rfl
    | app fn a ih1 ih2 => intro d; simp [OpenTermH.mapVars, OpenTermH.mapHead, ih1 d, ih2 d]
    | lam A b ih1 ih2 => intro d; simp [OpenTermH.mapVars, OpenTermH.mapHead, ih1 d, ih2 (d + 1)]
    | pi A b ih1 ih2 => intro d; simp [OpenTermH.mapVars, OpenTermH.mapHead, ih1 d, ih2 (d + 1)]
    | letE A v b ih1 ih2 ih3 => intro d; simp [OpenTermH.mapVars, OpenTermH.mapHead, ih1 d, ih2 d, ih3 (d + 1)]
    | proj o i s ih => intro d; simp [OpenTermH.mapVars, OpenTermH.mapHead, ih d]
  exact hgo e 0

theorem openTermH_mapHead_substLevels {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (ps : List Name)
    (us : List ULevel) :
    ∀ e : OpenTermH Hd₁,
      (e.substLevels ps us).mapHead f = (e.mapHead f).substLevels ps us
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app fn a => by simp [OpenTermH.substLevels, OpenTermH.mapHead,
      openTermH_mapHead_substLevels f ps us fn, openTermH_mapHead_substLevels f ps us a]
  | .lam A b => by simp [OpenTermH.substLevels, OpenTermH.mapHead,
      openTermH_mapHead_substLevels f ps us A, openTermH_mapHead_substLevels f ps us b]
  | .pi A b => by simp [OpenTermH.substLevels, OpenTermH.mapHead,
      openTermH_mapHead_substLevels f ps us A, openTermH_mapHead_substLevels f ps us b]
  | .letE A v b => by simp [OpenTermH.substLevels, OpenTermH.mapHead,
      openTermH_mapHead_substLevels f ps us A, openTermH_mapHead_substLevels f ps us v,
      openTermH_mapHead_substLevels f ps us b]
  | .proj o i s => by simp [OpenTermH.substLevels, OpenTermH.mapHead,
      openTermH_mapHead_substLevels f ps us s]

theorem openTermH_lvlMapEq_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) {e₁ e₂ : OpenTermH Hd₁}
    (h : OpenTermH.LvlMapEq e₁ e₂) :
    OpenTermH.LvlMapEq (e₁.mapHead f) (e₂.mapHead f) := by
  induction h with
  | bound => exact .bound
  | free => exact .free
  | sort hl => exact .sort hl
  | const hls => exact .const hls
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | proj _ ih => exact .proj ih
  | natLit => exact .natLit
  | strLit => exact .strLit

theorem openTermH_closedAt_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂)
    {e : OpenTermH Hd₁} {d : Nat} (h : e.ClosedAt d) : (e.mapHead f).ClosedAt d := by
  induction e generalizing d with
  | bound _ => exact h
  | free _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app fn a ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | lam A b ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | pi A b ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE A v b ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ s ih => exact ih h

theorem openTermH_freeIn_mapHead {Hd₁ Hd₂ : Type} (f : Hd₁ → Hd₂) (y : Nat) :
    ∀ e : OpenTermH Hd₁, (e.mapHead f).freeIn y = e.freeIn y
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app fn a => by simp [OpenTermH.freeIn, OpenTermH.mapHead,
      openTermH_freeIn_mapHead f y fn, openTermH_freeIn_mapHead f y a]
  | .lam A b => by simp [OpenTermH.freeIn, OpenTermH.mapHead,
      openTermH_freeIn_mapHead f y A, openTermH_freeIn_mapHead f y b]
  | .pi A b => by simp [OpenTermH.freeIn, OpenTermH.mapHead,
      openTermH_freeIn_mapHead f y A, openTermH_freeIn_mapHead f y b]
  | .letE A v b => by simp [OpenTermH.freeIn, OpenTermH.mapHead,
      openTermH_freeIn_mapHead f y A, openTermH_freeIn_mapHead f y v,
      openTermH_freeIn_mapHead f y b]
  | .proj _ _ s => by simp [OpenTermH.freeIn, OpenTermH.mapHead, openTermH_freeIn_mapHead f y s]

private theorem sessionHead_contains_rename (ν : Renaming) (hs : List SessionHead)
    (h : SessionHead) :
    (hs.map (SessionHead.rename ν)).contains (SessionHead.rename ν h) = hs.contains h := by
  cases h1 : hs.contains h with
  | true =>
    exact List.contains_iff_mem.mpr (List.mem_map_of_mem (List.contains_iff_mem.mp h1))
  | false =>
    cases h2 : (hs.map (SessionHead.rename ν)).contains (SessionHead.rename ν h) with
    | false => rfl
    | true =>
      obtain ⟨h', hh', heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h2)
      have hEq := sessionHead_rename_inj ν heq
      subst hEq
      have hT : hs.contains h' = true := List.contains_iff_mem.mpr hh'
      rw [h1] at hT
      cases hT

private theorem natLiteralNames_fixed (ν : Renaming) : ∀ n ∈ natLiteralNames, ν.f n = n := by
  intro n hn
  apply ν.fixed n
  simp only [natLiteralNames, fixedNames, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
  rcases hn with rfl | rfl | rfl <;> simp

private theorem stringLiteralNames_fixed (ν : Renaming) : ∀ n ∈ stringLiteralNames, ν.f n = n := by
  intro n hn
  apply ν.fixed n
  simp only [stringLiteralNames, fixedNames, List.mem_cons, List.not_mem_nil, or_false] at hn ⊢
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

private theorem list_any_congr_mem {α : Type} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q := by
  induction l with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.any_cons, h a (List.mem_cons_self),
      ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]

theorem openTerm_mentions_rename (ν : Renaming) (hs : List SessionHead) :
    ∀ e : OpenTerm,
      OpenTerm.mentions (hs.map (SessionHead.rename ν)) (OpenTerm.rename ν e) =
        OpenTerm.mentions hs e
  | .bound _ | .free _ | .sort _ => rfl
  | .natLit _ => by
    simp only [OpenTerm.rename, OpenTermH.mapHead, OpenTerm.mentions]
    apply list_any_congr_mem
    intro n hn
    have hfix : SessionHead.rename ν (.name n) = .name n := by
      simp [SessionHead.rename, natLiteralNames_fixed ν n hn]
    rw [← hfix, sessionHead_contains_rename, hfix]
  | .strLit _ => by
    simp only [OpenTerm.rename, OpenTermH.mapHead, OpenTerm.mentions]
    apply list_any_congr_mem
    intro n hn
    have hfix : SessionHead.rename ν (.name n) = .name n := by
      simp [SessionHead.rename, stringLiteralNames_fixed ν n hn]
    rw [← hfix, sessionHead_contains_rename, hfix]
  | .const h _ => sessionHead_contains_rename ν hs h
  | .app fn a => by
    rw [show OpenTerm.rename ν (.app fn a) = .app (OpenTerm.rename ν fn) (OpenTerm.rename ν a) from rfl]
    simp only [OpenTerm.mentions, openTerm_mentions_rename ν hs fn, openTerm_mentions_rename ν hs a]
  | .lam A b => by
    rw [show OpenTerm.rename ν (.lam A b) = .lam (OpenTerm.rename ν A) (OpenTerm.rename ν b) from rfl]
    simp only [OpenTerm.mentions, openTerm_mentions_rename ν hs A, openTerm_mentions_rename ν hs b]
  | .pi A b => by
    rw [show OpenTerm.rename ν (.pi A b) = .pi (OpenTerm.rename ν A) (OpenTerm.rename ν b) from rfl]
    simp only [OpenTerm.mentions, openTerm_mentions_rename ν hs A, openTerm_mentions_rename ν hs b]
  | .letE A v b => by
    rw [show OpenTerm.rename ν (.letE A v b) =
        .letE (OpenTerm.rename ν A) (OpenTerm.rename ν v) (OpenTerm.rename ν b) from rfl]
    simp only [OpenTerm.mentions, openTerm_mentions_rename ν hs A, openTerm_mentions_rename ν hs v,
      openTerm_mentions_rename ν hs b]
  | .proj o i s => by
    rw [show OpenTerm.rename ν (.proj o i s) = .proj (SessionHead.rename ν o) i (OpenTerm.rename ν s) from rfl]
    simp only [OpenTerm.mentions, sessionHead_contains_rename ν hs o, openTerm_mentions_rename ν hs s]

theorem term_levelsIn_rename (ν : Renaming) (ps : List Name)
    {t : Term} (h : t.LevelsIn ps) : (t.rename ν).LevelsIn ps := by
  induction t with
  | bound _ | free _ | natLit _ | strLit _ => trivial
  | sort _ => exact h
  | const _ _ => exact h
  | app _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ _ ih => exact ih h

theorem openTerm_toGen_rename (ν : Renaming) :
    ∀ e : OpenTerm, (OpenTerm.rename ν e).toGen = GenTerm.rename ν e.toGen
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => rfl
  | .const h _ => by cases h <;> rfl
  | .app f a => congrArg₂ OpenTermH.app (openTerm_toGen_rename ν f) (openTerm_toGen_rename ν a)
  | .lam d b => congrArg₂ OpenTermH.lam (openTerm_toGen_rename ν d) (openTerm_toGen_rename ν b)
  | .pi d b => congrArg₂ OpenTermH.pi (openTerm_toGen_rename ν d) (openTerm_toGen_rename ν b)
  | .letE t v b => by
    change OpenTermH.letE (OpenTerm.rename ν t).toGen (OpenTerm.rename ν v).toGen (OpenTerm.rename ν b).toGen = _
    rw [openTerm_toGen_rename ν t, openTerm_toGen_rename ν v, openTerm_toGen_rename ν b]; rfl
  | .proj h _ s => by
    cases h <;> exact congrArg (OpenTermH.proj _ _) (openTerm_toGen_rename ν s)

theorem genTerm_toTerm?_rename (ν : Renaming) :
    ∀ e : GenTerm, GenTerm.toTerm? (GenTerm.rename ν e) = (GenTerm.toTerm? e).map (Term.rename ν)
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => rfl
  | .const h _ => by cases h <;> rfl
  | .app f a => by
    rw [show GenTerm.rename ν (.app f a) = .app (GenTerm.rename ν f) (GenTerm.rename ν a) from rfl]
    simp only [GenTerm.toTerm?, genTerm_toTerm?_rename ν f, genTerm_toTerm?_rename ν a]
    cases GenTerm.toTerm? f <;> cases GenTerm.toTerm? a <;> rfl
  | .lam d b => by
    rw [show GenTerm.rename ν (.lam d b) = .lam (GenTerm.rename ν d) (GenTerm.rename ν b) from rfl]
    simp only [GenTerm.toTerm?, genTerm_toTerm?_rename ν d, genTerm_toTerm?_rename ν b]
    cases GenTerm.toTerm? d <;> cases GenTerm.toTerm? b <;> rfl
  | .pi d b => by
    rw [show GenTerm.rename ν (.pi d b) = .pi (GenTerm.rename ν d) (GenTerm.rename ν b) from rfl]
    simp only [GenTerm.toTerm?, genTerm_toTerm?_rename ν d, genTerm_toTerm?_rename ν b]
    cases GenTerm.toTerm? d <;> cases GenTerm.toTerm? b <;> rfl
  | .letE t v b => by
    rw [show GenTerm.rename ν (.letE t v b) =
        .letE (GenTerm.rename ν t) (GenTerm.rename ν v) (GenTerm.rename ν b) from rfl]
    simp only [GenTerm.toTerm?, genTerm_toTerm?_rename ν t, genTerm_toTerm?_rename ν v,
      genTerm_toTerm?_rename ν b]
    cases GenTerm.toTerm? t <;> cases GenTerm.toTerm? v <;> cases GenTerm.toTerm? b <;> rfl
  | .proj h i s => by
    cases h with
    | name n =>
      rw [show GenTerm.rename ν (.proj (.name n) i s) = .proj (.name (ν.f n)) i (GenTerm.rename ν s) from rfl]
      simp only [GenTerm.toTerm?, genTerm_toTerm?_rename ν s]
      cases GenTerm.toTerm? s <;> rfl
    | privFam _ | privCtor _ _ | privRec _ => rfl

theorem dexpr_rename_spine (ν : Renaming) :
    ∀ e : DExpr SessionHead,
      (DExpr.rename ν e).spine = (DExpr.rename ν e.spine.1, e.spine.2.map (DExpr.rename ν))
  | .app f a => by
    change ((DExpr.rename ν f).spine.1, (DExpr.rename ν f).spine.2 ++ [DExpr.rename ν a]) = _
    rw [dexpr_rename_spine ν f]; simp [DExpr.spine]
  | .bound _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .strLit _ => rfl

theorem dexpr_rename_peelPis (ν : Renaming) :
    ∀ (k : Nat) (e : DExpr SessionHead),
      DExpr.peelPis k (DExpr.rename ν e) = (DExpr.peelPis k e).map (DExpr.rename ν)
  | 0, _ => rfl
  | k + 1, .pi _ b => dexpr_rename_peelPis ν k b
  | _ + 1, .bound _ | _ + 1, .sort _ | _ + 1, .const _ _ | _ + 1, .app _ _ | _ + 1, .lam _ _
  | _ + 1, .letE _ _ _ | _ + 1, .proj _ _ _ | _ + 1, .natLit _ | _ + 1, .strLit _ => rfl

theorem dexpr_rename_copyLevels (ν : Renaming) (ps : List Name) (ls : List RawUniv) :
    ∀ e : DExpr SessionHead,
      DExpr.copyLevels ps ls (DExpr.rename ν e) = (DExpr.copyLevels ps ls e).map (DExpr.rename ν)
  | .bound _ | .natLit _ | .strLit _ => rfl
  | .sort u => by
    rw [show DExpr.rename ν (.sort u) = .sort u from rfl]
    simp only [DExpr.copyLevels]
    cases univCopy ps ls u <;> rfl
  | .const h us => by
    rw [show DExpr.rename ν (.const h us) = .const (SessionHead.rename ν h) us from rfl]
    simp only [DExpr.copyLevels]
    cases us.mapM (fun u => (univCopy ps ls u).map (·.1)) <;> rfl
  | .app f a => by
    rw [show DExpr.rename ν (.app f a) = .app (DExpr.rename ν f) (DExpr.rename ν a) from rfl]
    simp only [DExpr.copyLevels, dexpr_rename_copyLevels ν ps ls f, dexpr_rename_copyLevels ν ps ls a]
    cases DExpr.copyLevels ps ls f <;> cases DExpr.copyLevels ps ls a <;> rfl
  | .lam d b => by
    rw [show DExpr.rename ν (.lam d b) = .lam (DExpr.rename ν d) (DExpr.rename ν b) from rfl]
    simp only [DExpr.copyLevels, dexpr_rename_copyLevels ν ps ls d, dexpr_rename_copyLevels ν ps ls b]
    cases DExpr.copyLevels ps ls d <;> cases DExpr.copyLevels ps ls b <;> rfl
  | .pi d b => by
    rw [show DExpr.rename ν (.pi d b) = .pi (DExpr.rename ν d) (DExpr.rename ν b) from rfl]
    simp only [DExpr.copyLevels, dexpr_rename_copyLevels ν ps ls d, dexpr_rename_copyLevels ν ps ls b]
    cases DExpr.copyLevels ps ls d <;> cases DExpr.copyLevels ps ls b <;> rfl
  | .letE t v b => by
    rw [show DExpr.rename ν (.letE t v b) =
        .letE (DExpr.rename ν t) (DExpr.rename ν v) (DExpr.rename ν b) from rfl]
    simp only [DExpr.copyLevels, dexpr_rename_copyLevels ν ps ls t, dexpr_rename_copyLevels ν ps ls v,
      dexpr_rename_copyLevels ν ps ls b]
    cases DExpr.copyLevels ps ls t <;> cases DExpr.copyLevels ps ls v <;> cases DExpr.copyLevels ps ls b <;> rfl
  | .proj o i s => by
    rw [show DExpr.rename ν (.proj o i s) = .proj (SessionHead.rename ν o) i (DExpr.rename ν s) from rfl]
    simp only [DExpr.copyLevels, dexpr_rename_copyLevels ν ps ls s]
    cases DExpr.copyLevels ps ls s <;> rfl

theorem dexpr_rename_lift (ν : Renaming) :
    ∀ (e : DExpr SessionHead) (amount cutoff : Nat),
      DExpr.lift amount cutoff (DExpr.rename ν e) = DExpr.rename ν (DExpr.lift amount cutoff e)
  | .bound i, amount, cutoff => by
    change DExpr.lift amount cutoff (.bound i) = _; unfold DExpr.lift; split <;> rfl
  | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, amount, cutoff =>
    congrArg₂ DExpr.app (dexpr_rename_lift ν f amount cutoff) (dexpr_rename_lift ν a amount cutoff)
  | .lam d b, amount, cutoff =>
    congrArg₂ DExpr.lam (dexpr_rename_lift ν d amount cutoff) (dexpr_rename_lift ν b amount (cutoff + 1))
  | .pi d b, amount, cutoff =>
    congrArg₂ DExpr.pi (dexpr_rename_lift ν d amount cutoff) (dexpr_rename_lift ν b amount (cutoff + 1))
  | .letE t v b, amount, cutoff => by
    change DExpr.letE (DExpr.lift amount cutoff (DExpr.rename ν t))
      (DExpr.lift amount cutoff (DExpr.rename ν v))
      (DExpr.lift amount (cutoff + 1) (DExpr.rename ν b)) = _
    rw [dexpr_rename_lift ν t amount cutoff, dexpr_rename_lift ν v amount cutoff,
      dexpr_rename_lift ν b amount (cutoff + 1)]; rfl
  | .proj o i s, amount, cutoff =>
    congrArg (DExpr.proj (SessionHead.rename ν o) i) (dexpr_rename_lift ν s amount cutoff)

theorem dexpr_rename_instTerms (ν : Renaming) (args : List (DExpr SessionHead)) :
    ∀ (e : DExpr SessionHead) (d : Nat),
      DExpr.instTerms (args.map (DExpr.rename ν)) d (DExpr.rename ν e) =
        DExpr.rename ν (DExpr.instTerms args d e)
  | .bound i, d => by
    change DExpr.instTerms (args.map (DExpr.rename ν)) d (.bound i) = _
    unfold DExpr.instTerms
    simp only [List.length_map]
    split
    · rfl
    · split
      · simp only [List.getElem_map]
        exact dexpr_rename_lift ν _ d 0
      · rfl
  | .sort _, _ | .const _ _, _ | .natLit _, _ | .strLit _, _ => rfl
  | .app f a, d =>
    congrArg₂ DExpr.app (dexpr_rename_instTerms ν args f d) (dexpr_rename_instTerms ν args a d)
  | .lam A b, d =>
    congrArg₂ DExpr.lam (dexpr_rename_instTerms ν args A d) (dexpr_rename_instTerms ν args b (d + 1))
  | .pi A b, d =>
    congrArg₂ DExpr.pi (dexpr_rename_instTerms ν args A d) (dexpr_rename_instTerms ν args b (d + 1))
  | .letE t v b, d => by
    change DExpr.letE (DExpr.instTerms (args.map (DExpr.rename ν)) d (DExpr.rename ν t))
      (DExpr.instTerms (args.map (DExpr.rename ν)) d (DExpr.rename ν v))
      (DExpr.instTerms (args.map (DExpr.rename ν)) (d + 1) (DExpr.rename ν b)) = _
    rw [dexpr_rename_instTerms ν args t d, dexpr_rename_instTerms ν args v d,
      dexpr_rename_instTerms ν args b (d + 1)]; rfl
  | .proj o i s, d =>
    congrArg (DExpr.proj (SessionHead.rename ν o) i) (dexpr_rename_instTerms ν args s d)

theorem dexpr_rename_abstractParam (ν : Renaming) (np : Nat) :
    ∀ (e : DExpr SessionHead) (cb depth : Nat),
      DExpr.abstractParam np cb depth (DExpr.rename ν e) =
        (DExpr.abstractParam np cb depth e).map (DExpr.rename ν)
  | .bound i, cb, depth => by
    rw [show DExpr.rename ν (.bound i) = .bound i from rfl]
    unfold DExpr.abstractParam
    split
    · rfl
    · split
      · rfl
      · split <;> rfl
  | .sort _, _, _ | .const _ _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .app f a, cb, depth => by
    rw [show DExpr.rename ν (.app f a) = .app (DExpr.rename ν f) (DExpr.rename ν a) from rfl]
    simp only [DExpr.abstractParam, dexpr_rename_abstractParam ν np f cb depth,
      dexpr_rename_abstractParam ν np a cb depth]
    cases DExpr.abstractParam np cb depth f <;> cases DExpr.abstractParam np cb depth a <;> rfl
  | .lam d b, cb, depth => by
    rw [show DExpr.rename ν (.lam d b) = .lam (DExpr.rename ν d) (DExpr.rename ν b) from rfl]
    simp only [DExpr.abstractParam, dexpr_rename_abstractParam ν np d cb depth,
      dexpr_rename_abstractParam ν np b cb (depth + 1)]
    cases DExpr.abstractParam np cb depth d <;> cases DExpr.abstractParam np cb (depth + 1) b <;> rfl
  | .pi d b, cb, depth => by
    rw [show DExpr.rename ν (.pi d b) = .pi (DExpr.rename ν d) (DExpr.rename ν b) from rfl]
    simp only [DExpr.abstractParam, dexpr_rename_abstractParam ν np d cb depth,
      dexpr_rename_abstractParam ν np b cb (depth + 1)]
    cases DExpr.abstractParam np cb depth d <;> cases DExpr.abstractParam np cb (depth + 1) b <;> rfl
  | .letE t v b, cb, depth => by
    rw [show DExpr.rename ν (.letE t v b) =
        .letE (DExpr.rename ν t) (DExpr.rename ν v) (DExpr.rename ν b) from rfl]
    simp only [DExpr.abstractParam, dexpr_rename_abstractParam ν np t cb depth,
      dexpr_rename_abstractParam ν np v cb depth, dexpr_rename_abstractParam ν np b cb (depth + 1)]
    cases DExpr.abstractParam np cb depth t <;> cases DExpr.abstractParam np cb depth v <;>
      cases DExpr.abstractParam np cb (depth + 1) b <;> rfl
  | .proj o i s, cb, depth => by
    rw [show DExpr.rename ν (.proj o i s) = .proj (SessionHead.rename ν o) i (DExpr.rename ν s) from rfl]
    simp only [DExpr.abstractParam, dexpr_rename_abstractParam ν np s cb depth]
    cases DExpr.abstractParam np cb depth s <;> rfl

theorem openTerm_toClosedDExpr_rename (ν : Renaming) :
    ∀ e : OpenTerm,
      OpenTerm.toClosedDExpr (OpenTerm.rename ν e) =
        (OpenTerm.toClosedDExpr e).map (DExpr.rename ν)
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => by
    rw [show OpenTerm.rename ν (.app f a) = .app (OpenTerm.rename ν f) (OpenTerm.rename ν a) from rfl]
    simp only [OpenTerm.toClosedDExpr, openTerm_toClosedDExpr_rename ν f,
      openTerm_toClosedDExpr_rename ν a]
    cases OpenTerm.toClosedDExpr f <;> cases OpenTerm.toClosedDExpr a <;> rfl
  | .lam d b => by
    rw [show OpenTerm.rename ν (.lam d b) = .lam (OpenTerm.rename ν d) (OpenTerm.rename ν b) from rfl]
    simp only [OpenTerm.toClosedDExpr, openTerm_toClosedDExpr_rename ν d,
      openTerm_toClosedDExpr_rename ν b]
    cases OpenTerm.toClosedDExpr d <;> cases OpenTerm.toClosedDExpr b <;> rfl
  | .pi d b => by
    rw [show OpenTerm.rename ν (.pi d b) = .pi (OpenTerm.rename ν d) (OpenTerm.rename ν b) from rfl]
    simp only [OpenTerm.toClosedDExpr, openTerm_toClosedDExpr_rename ν d,
      openTerm_toClosedDExpr_rename ν b]
    cases OpenTerm.toClosedDExpr d <;> cases OpenTerm.toClosedDExpr b <;> rfl
  | .letE t v b => by
    rw [show OpenTerm.rename ν (.letE t v b) =
        .letE (OpenTerm.rename ν t) (OpenTerm.rename ν v) (OpenTerm.rename ν b) from rfl]
    simp only [OpenTerm.toClosedDExpr, openTerm_toClosedDExpr_rename ν t,
      openTerm_toClosedDExpr_rename ν v, openTerm_toClosedDExpr_rename ν b]
    cases OpenTerm.toClosedDExpr t <;> cases OpenTerm.toClosedDExpr v <;>
      cases OpenTerm.toClosedDExpr b <;> rfl
  | .proj o i s => by
    rw [show OpenTerm.rename ν (.proj o i s) = .proj (SessionHead.rename ν o) i (OpenTerm.rename ν s) from rfl]
    simp only [OpenTerm.toClosedDExpr, openTerm_toClosedDExpr_rename ν s]
    cases OpenTerm.toClosedDExpr s <;> rfl

theorem openTerm_ofDExpr_rename (ν : Renaming) :
    ∀ e : DExpr SessionHead,
      OpenTerm.ofDExpr (DExpr.rename ν e) = OpenTerm.rename ν (OpenTerm.ofDExpr e)
  | .bound _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => congrArg₂ OpenTermH.app (openTerm_ofDExpr_rename ν f) (openTerm_ofDExpr_rename ν a)
  | .lam d b => congrArg₂ OpenTermH.lam (openTerm_ofDExpr_rename ν d) (openTerm_ofDExpr_rename ν b)
  | .pi d b => congrArg₂ OpenTermH.pi (openTerm_ofDExpr_rename ν d) (openTerm_ofDExpr_rename ν b)
  | .letE t v b => by
    change OpenTermH.letE (OpenTerm.ofDExpr (DExpr.rename ν t))
      (OpenTerm.ofDExpr (DExpr.rename ν v)) (OpenTerm.ofDExpr (DExpr.rename ν b)) = _
    rw [openTerm_ofDExpr_rename ν t, openTerm_ofDExpr_rename ν v, openTerm_ofDExpr_rename ν b]; rfl
  | .proj o i s => congrArg (OpenTermH.proj (SessionHead.rename ν o) i) (openTerm_ofDExpr_rename ν s)

/-! ### 4. `blockUnsafeLayout_hosts` -/

theorem totalCtorsT_rename (ν : Renaming) (b : BlockDecl) :
    totalCtorsT (b.rename ν) = totalCtorsT b := by
  dsimp only [totalCtorsT, BlockDecl.rename]
  have hgo : ∀ (ts : List IndDecl) (acc : Nat),
      (ts.map (IndDecl.rename ν)).foldl (fun a t => a + t.ctors.length) acc =
        ts.foldl (fun a t => a + t.ctors.length) acc := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t ts ih =>
      intro acc
      simp only [List.map_cons, List.foldl_cons, IndDecl.rename, List.length_map]
      exact ih _
  exact hgo b.types 0

/-- Unsafe block layout transports under any recursor-stable renaming (zero predecessor lookups). -/
theorem blockUnsafeLayout_hosts {b : BlockDecl} {rs : List Row}
    (hu : BlockUnsafeLayout b rs) (ν : Renaming) (hrec : RecStable ν rs) :
    BlockUnsafeLayout (b.rename ν) (rs.map (·.rename ν)) := by
  obtain ⟨ps, nst, rec, refl, res, idxLs, hne, hndPs, hidxLen, hall, hndRs, hflags, hlen,
    hform, hctor, hprimRec, hauxRec⟩ := hu
  refine ⟨ps, nst, rec, refl, res, idxLs, ?_, hndPs, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [BlockDecl.rename, hne]
  · simp [BlockDecl.rename, hidxLen]
  · intro i hi
    simp only [BlockDecl.rename, List.mem_map] at hi
    obtain ⟨i₀, hi₀, rfl⟩ := hi
    have h0 := hall i₀ hi₀
    refine ⟨h0.1, h0.2.1, fun c hc => ?_⟩
    simp only [IndDecl.rename, List.mem_map] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    exact h0.2.2 c₀ hc₀
  · rw [List.map_map]
    have hcomp : ((·.name) ∘ Row.rename ν) = (ν.f ∘ (·.name)) := rfl
    rw [hcomp, ← List.map_map]
    exact hndRs.map ν.inj
  · intro r hr
    obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr
    exact hflags r₀ hr₀
  · rw [totalCtorsT_rename]; simp [BlockDecl.rename, hlen]
  · intro s
    have hsLt : s.val < b.types.length := by simpa [BlockDecl.rename] using s.isLt
    obtain ⟨r, idxL, hr, hidx, hsig, hrk⟩ := hform ⟨s.val, hsLt⟩
    have hget : (b.rename ν).types[s] = (b.types[s.val]'hsLt).rename ν := by
      change (b.types.map (IndDecl.rename ν))[s.val] = _
      exact List.getElem_map _
    refine ⟨r.rename ν, idxL, by simp [hr], hidx, ?_, ?_⟩
    · rw [hget]
      exact ⟨by simp only [IndDecl.rename, Signature.rename, Row.rename]; exact congrArg ν.f hsig.1,
        by simp only [IndDecl.rename, Signature.rename, Row.rename]; exact hsig.2.1,
        by simp only [IndDecl.rename, Signature.rename, Row.rename]; exact congrArg (Term.rename ν) hsig.2.2⟩
    · rw [hget]
      simp only [Row.rename, hrk, Kind.rename, BlockDecl.rename, IndDecl.rename, Signature.rename,
        CtorDecl.rename, List.map_map]
      rfl
  · have hflatEq : ((b.rename ν).types.flatMap fun i => i.ctors.map (i, ·)) =
        (b.types.flatMap fun i => i.ctors.map (i, ·)).map (fun p => (p.1.rename ν, p.2.rename ν)) := by
      simp only [BlockDecl.rename, List.flatMap_map]
      clear hform hctor hprimRec hauxRec hall hne hidxLen hlen
      induction b.types with
      | nil => rfl
      | cons t ts ih =>
        simp only [List.flatMap_cons, List.map_append, ih]
        congr 1
        simp [IndDecl.rename, List.map_map, Function.comp_def]
    have htakeEq : (((rs.map (·.rename ν)).drop (b.rename ν).types.length).take (totalCtorsT (b.rename ν))) =
        ((rs.drop b.types.length).take (totalCtorsT b)).map (·.rename ν) := by
      rw [totalCtorsT_rename]
      simp [BlockDecl.rename, List.map_drop, List.map_take]
    rw [hflatEq, htakeEq]
    have hmapF : ∀ {l₁ : List (IndDecl × CtorDecl)} {l₂ : List Row},
        List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
          SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields) l₁ l₂ →
        List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
          SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name (b.rename ν).params ic.2.fields)
          (l₁.map fun p => (p.1.rename ν, p.2.rename ν)) (l₂.map (·.rename ν)) := by
      intro l₁ l₂ h
      induction h with
      | nil => exact .nil
      | cons hhd _ ih =>
        exact .cons ⟨⟨by simp [CtorDecl.rename, Signature.rename, Row.rename, hhd.1.1],
          by simp [CtorDecl.rename, Signature.rename, Row.rename, hhd.1.2.1],
          by simp [CtorDecl.rename, Signature.rename, Row.rename, hhd.1.2.2]⟩,
          by simp [Row.rename, hhd.2, Kind.rename, IndDecl.rename, CtorDecl.rename, Signature.rename,
            BlockDecl.rename]⟩ ih
    exact hmapF hctor
  · intro s
    have hsLt : s.val < b.types.length := by simpa [BlockDecl.rename] using s.isLt
    obtain ⟨r, hr, hrNm, np, ni, nm, nmin, rules, k, hrk⟩ := hprimRec ⟨s.val, hsLt⟩
    have hrMem : r ∈ rs := List.mem_of_getElem? hr
    have hget : (b.rename ν).types[s] = (b.types[s.val]'hsLt).rename ν := by
      change (b.types.map (IndDecl.rename ν))[s.val] = _
      exact List.getElem_map _
    refine ⟨r.rename ν, by rw [totalCtorsT_rename]; simp [BlockDecl.rename, hr], ?_,
      np, ni, nm, nmin, rules.map (·.rename ν), k, ?_⟩
    · rw [hget]
      simp only [Row.rename, IndDecl.rename, Signature.rename]
      exact hrec r hrMem ⟨np, ni, nm, nmin, rules, k, (b.types[s.val]'hsLt).sig.name, hrk⟩
        (b.types[s.val]'hsLt).sig.name "rec" hrNm
    · rw [hget]
      simp only [Row.rename, hrk, Kind.rename, IndDecl.rename, Signature.rename]
      rfl
  · intro a
    obtain ⟨r, b0, hb0, hr, hrNm, np, ni, nm, nmin, rules, k, ind, hrk⟩ := hauxRec a
    have hrMem : r ∈ rs := List.mem_of_getElem? hr
    refine ⟨r.rename ν, b0.rename ν, by simp [BlockDecl.rename, hb0],
      by rw [totalCtorsT_rename]; simp [BlockDecl.rename, hr], ?_,
      np, ni, nm, nmin, rules.map (·.rename ν), k, ν.f ind, ?_⟩
    · simp only [Row.rename, IndDecl.rename, Signature.rename]
      exact hrec r hrMem ⟨np, ni, nm, nmin, rules, k, ind, hrk⟩ b0.sig.name s!"rec_{a.val + 1}" hrNm
    · simp only [Row.rename, hrk, Kind.rename]

/-! ### 5. Constant-name tracking inside the dependency cone -/

/-- All `.name n` heads occurring in a `DExpr SessionHead` (constants and projection owners). -/
def _root_.Leap.SessionTheory.DExpr.allNames : DExpr SessionHead → List Name
  | .const (.name n) _ => [n]
  | .proj (.name n) _ s => n :: allNames s
  | .app f a => allNames f ++ allNames a
  | .lam t b | .pi t b => allNames t ++ allNames b
  | .letE t v b => allNames t ++ allNames v ++ allNames b
  | .proj _ _ s => allNames s
  | _ => []

/-- All `.name n` heads occurring in an `OpenTerm` (constants and projection owners). -/
def OpenTermH.allNames : OpenTermH SessionHead → List Name
  | .const (.name n) _ => [n]
  | .proj (.name n) _ s => n :: allNames s
  | .app f a => allNames f ++ allNames a
  | .lam t b | .pi t b => allNames t ++ allNames b
  | .letE t v b => allNames t ++ allNames v ++ allNames b
  | .proj _ _ s => allNames s
  | _ => []

theorem dexpr_constNames_sub_allNames {e : DExpr SessionHead} {n : Name}
    (h : n ∈ DExpr.constNames e) : n ∈ DExpr.allNames e := by
  induction e with
  | const c _ => cases c with | name _ => exact h | priv _ => cases h
  | app f a ihf iha =>
    simp only [DExpr.constNames, DExpr.allNames, List.mem_append] at h ⊢
    exact h.imp ihf iha
  | lam t b iht ihb =>
    simp only [DExpr.constNames, DExpr.allNames, List.mem_append] at h ⊢
    exact h.imp iht ihb
  | pi t b iht ihb =>
    simp only [DExpr.constNames, DExpr.allNames, List.mem_append] at h ⊢
    exact h.imp iht ihb
  | letE t v b iht ihv ihb =>
    simp only [DExpr.constNames, DExpr.allNames, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact Or.inl (Or.inl (iht h))
    · exact Or.inl (Or.inr (ihv h))
    · exact Or.inr (ihb h)
  | proj o _ s ihs =>
    cases o with
    | name _ => exact List.mem_cons_of_mem _ (ihs h)
    | priv _ => exact ihs h
  | bound _ | sort _ | natLit _ | strLit _ => cases h

theorem openTerm_allNames_toOpen : ∀ t : Term, OpenTermH.allNames t.toOpen = t.mentions
  | .bound _ | .free _ | .sort _ | .const _ _ | .natLit _ | .strLit _ => rfl
  | .app f a => by simp [Term.toOpen, OpenTermH.allNames, Term.mentions,
      openTerm_allNames_toOpen f, openTerm_allNames_toOpen a]
  | .lam d b => by simp [Term.toOpen, OpenTermH.allNames, Term.mentions,
      openTerm_allNames_toOpen d, openTerm_allNames_toOpen b]
  | .pi d b => by simp [Term.toOpen, OpenTermH.allNames, Term.mentions,
      openTerm_allNames_toOpen d, openTerm_allNames_toOpen b]
  | .letE t v b => by simp [Term.toOpen, OpenTermH.allNames, Term.mentions,
      openTerm_allNames_toOpen t, openTerm_allNames_toOpen v, openTerm_allNames_toOpen b]
  | .proj _ _ s => by simp [Term.toOpen, OpenTermH.allNames, Term.mentions,
      openTerm_allNames_toOpen s]

theorem openTerm_allNames_ofDExpr :
    ∀ d : DExpr SessionHead, OpenTermH.allNames (OpenTerm.ofDExpr d) = DExpr.allNames d
  | .bound _ | .sort _ | .natLit _ | .strLit _ => rfl
  | .const h _ => by cases h <;> rfl
  | .app f a => by simp [OpenTerm.ofDExpr, OpenTermH.allNames, DExpr.allNames,
      openTerm_allNames_ofDExpr f, openTerm_allNames_ofDExpr a]
  | .lam d b => by simp [OpenTerm.ofDExpr, OpenTermH.allNames, DExpr.allNames,
      openTerm_allNames_ofDExpr d, openTerm_allNames_ofDExpr b]
  | .pi d b => by simp [OpenTerm.ofDExpr, OpenTermH.allNames, DExpr.allNames,
      openTerm_allNames_ofDExpr d, openTerm_allNames_ofDExpr b]
  | .letE t v b => by simp [OpenTerm.ofDExpr, OpenTermH.allNames, DExpr.allNames,
      openTerm_allNames_ofDExpr t, openTerm_allNames_ofDExpr v, openTerm_allNames_ofDExpr b]
  | .proj o _ s => by
    cases o <;> simp [OpenTerm.ofDExpr, OpenTermH.allNames, DExpr.allNames,
      openTerm_allNames_ofDExpr s]

theorem openTerm_toClosedDExpr_allNames {e : OpenTerm} {d : DExpr SessionHead}
    (h : OpenTerm.toClosedDExpr e = some d) :
    DExpr.allNames d = OpenTermH.allNames e := by
  induction e generalizing d with
  | bound _ | sort _ | natLit _ | strLit _ => cases h; rfl
  | free _ => cases h
  | const c _ => cases h; cases c <;> rfl
  | app f a ihf iha =>
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, OpenTermH.allNames, ihf hf', iha ha']
  | lam t b iht ihb =>
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, OpenTermH.allNames, iht ht', ihb hb']
  | pi t b iht ihb =>
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, OpenTermH.allNames, iht ht', ihb hb']
  | letE t v b iht ihv ihb =>
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, OpenTermH.allNames, iht ht', ihv hv', ihb hb']
  | proj o i s ihs =>
    simp only [OpenTerm.toClosedDExpr, Bind.bind, Pure.pure,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s', hs', hEq⟩ := h; subst hEq
    cases o <;> simp [DExpr.allNames, OpenTermH.allNames, ihs hs']

theorem dexpr_peelPis_allNames {k : Nat} {e d : DExpr SessionHead}
    (h : DExpr.peelPis k e = some d) :
    ∀ n ∈ DExpr.allNames d, n ∈ DExpr.allNames e := by
  induction k generalizing e with
  | zero => cases h; exact fun _ hn => hn
  | succ k ih =>
    cases e with
    | pi t b =>
      intro n hn
      exact List.mem_append_right _ (ih h n hn)
    | bound _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      cases h

theorem dexpr_copyLevels_allNames (ps : List Name) (ls : List RawUniv)
    {e d : DExpr SessionHead} (h : DExpr.copyLevels ps ls e = some d) :
    DExpr.allNames d = DExpr.allNames e := by
  induction e generalizing d with
  | bound _ | natLit _ | strLit _ => cases h; rfl
  | sort _ =>
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, _, hEq⟩ := h; subst hEq; rfl
  | const c _ =>
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨_, _, hEq⟩ := h; subst hEq; cases c <;> rfl
  | app f a ihf iha =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, ihf hf', iha ha']
  | lam t b iht ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, iht ht', ihb hb']
  | pi t b iht ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, iht ht', ihb hb']
  | letE t v b iht ihv ihb =>
    simp only [DExpr.copyLevels, Bind.bind, Option.bind_eq_some_iff,
      Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', hEq⟩ := h; subst hEq
    simp [DExpr.allNames, iht ht', ihv hv', ihb hb']
  | proj o i s ihs =>
    simp only [DExpr.copyLevels, Option.map_eq_some_iff] at h
    obtain ⟨s', hs', hEq⟩ := h; subst hEq
    cases o <;> simp [DExpr.allNames, ihs hs']

theorem dexpr_lift_allNames :
    ∀ (e : DExpr SessionHead) (amount cutoff : Nat),
      DExpr.allNames (DExpr.lift amount cutoff e) = DExpr.allNames e
  | .bound i, amount, cutoff => by simp only [DExpr.lift]; split <;> rfl
  | .sort _, _, _ | .natLit _, _, _ | .strLit _, _, _ => rfl
  | .const h _, _, _ => by cases h <;> rfl
  | .app f a, amount, cutoff => by simp [DExpr.lift, DExpr.allNames,
      dexpr_lift_allNames f amount cutoff, dexpr_lift_allNames a amount cutoff]
  | .lam t b, amount, cutoff => by simp [DExpr.lift, DExpr.allNames,
      dexpr_lift_allNames t amount cutoff, dexpr_lift_allNames b amount (cutoff + 1)]
  | .pi t b, amount, cutoff => by simp [DExpr.lift, DExpr.allNames,
      dexpr_lift_allNames t amount cutoff, dexpr_lift_allNames b amount (cutoff + 1)]
  | .letE t v b, amount, cutoff => by simp [DExpr.lift, DExpr.allNames,
      dexpr_lift_allNames t amount cutoff, dexpr_lift_allNames v amount cutoff,
      dexpr_lift_allNames b amount (cutoff + 1)]
  | .proj o _ s, amount, cutoff => by
    cases o <;> simp [DExpr.lift, DExpr.allNames, dexpr_lift_allNames s amount cutoff]

theorem dexpr_instTerms_allNames (args : List (DExpr SessionHead)) :
    ∀ (e : DExpr SessionHead) (d : Nat) (n : Name),
      n ∈ DExpr.allNames (DExpr.instTerms args d e) →
      n ∈ DExpr.allNames e ∨ ∃ a ∈ args, n ∈ DExpr.allNames a
  | .bound i, d, n, hn => by
    simp only [DExpr.instTerms] at hn
    split at hn
    · simp [DExpr.allNames] at hn
    · split at hn
      · rw [dexpr_lift_allNames] at hn
        exact Or.inr ⟨args[args.length - 1 - (i - d)], List.getElem_mem _, hn⟩
      · simp [DExpr.allNames] at hn
  | .sort _, _, _, hn | .natLit _, _, _, hn | .strLit _, _, _, hn => by cases hn
  | .const _ _, _, _, hn => Or.inl hn
  | .app f a, d, n, hn => by
    simp only [DExpr.instTerms, DExpr.allNames, List.mem_append] at hn ⊢
    rcases hn with h | h
    · exact (dexpr_instTerms_allNames args f d n h).imp Or.inl id
    · exact (dexpr_instTerms_allNames args a d n h).imp Or.inr id
  | .lam t b, d, n, hn => by
    simp only [DExpr.instTerms, DExpr.allNames, List.mem_append] at hn ⊢
    rcases hn with h | h
    · exact (dexpr_instTerms_allNames args t d n h).imp Or.inl id
    · exact (dexpr_instTerms_allNames args b (d + 1) n h).imp Or.inr id
  | .pi t b, d, n, hn => by
    simp only [DExpr.instTerms, DExpr.allNames, List.mem_append] at hn ⊢
    rcases hn with h | h
    · exact (dexpr_instTerms_allNames args t d n h).imp Or.inl id
    · exact (dexpr_instTerms_allNames args b (d + 1) n h).imp Or.inr id
  | .letE t v b, d, n, hn => by
    simp only [DExpr.instTerms, DExpr.allNames, List.mem_append] at hn ⊢
    rcases hn with (h | h) | h
    · exact (dexpr_instTerms_allNames args t d n h).imp (fun x => Or.inl (Or.inl x)) id
    · exact (dexpr_instTerms_allNames args v d n h).imp (fun x => Or.inl (Or.inr x)) id
    · exact (dexpr_instTerms_allNames args b (d + 1) n h).imp Or.inr id
  | .proj o i s, d, n, hn => by
    cases o with
    | name m =>
      simp only [DExpr.instTerms, DExpr.allNames, List.mem_cons] at hn ⊢
      rcases hn with rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact (dexpr_instTerms_allNames args s d n h).imp Or.inr id
    | priv _ =>
      simp only [DExpr.instTerms, DExpr.allNames] at hn ⊢
      exact dexpr_instTerms_allNames args s d n hn

theorem dexpr_abstractParam_allNames (np : Nat)
    {e d : DExpr SessionHead} {cb depth : Nat}
    (h : DExpr.abstractParam np cb depth e = some d) :
    DExpr.allNames d = DExpr.allNames e := by
  induction e generalizing d depth with
  | bound i =>
    simp only [DExpr.abstractParam] at h
    split at h
    · cases h; rfl
    · split at h
      · cases h
      · split at h
        · cases h; rfl
        · cases h
  | sort _ | natLit _ | strLit _ => cases h; rfl
  | const c _ => cases h; cases c <;> rfl
  | app f a ihf iha =>
    simp only [DExpr.abstractParam, Bind.bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    simp [DExpr.allNames, ihf hf', iha ha']
  | lam t b iht ihb =>
    simp only [DExpr.abstractParam, Bind.bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    simp [DExpr.allNames, iht ht', ihb hb']
  | pi t b iht ihb =>
    simp only [DExpr.abstractParam, Bind.bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    simp [DExpr.allNames, iht ht', ihb hb']
  | letE t v b iht ihv ihb =>
    simp only [DExpr.abstractParam, Bind.bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h
    simp [DExpr.allNames, iht ht', ihv hv', ihb hb']
  | proj o i s ihs =>
    simp only [DExpr.abstractParam, Bind.bind,
      Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s', hs', rfl⟩ := h
    cases o <;> simp [DExpr.allNames, ihs hs']

theorem dexpr_spine_allNames :
    ∀ (e : DExpr SessionHead) (n : Name),
      n ∈ e.allNames ↔ n ∈ e.spine.1.allNames ∨ ∃ a ∈ e.spine.2, n ∈ a.allNames
  | .app f a, n => by
    simp only [DExpr.allNames, DExpr.spine, List.mem_append, List.mem_singleton,
      dexpr_spine_allNames f n]
    constructor
    · rintro ((h1 | ⟨x, hx, hxn⟩) | ha)
      · exact Or.inl h1
      · exact Or.inr ⟨x, Or.inl hx, hxn⟩
      · exact Or.inr ⟨a, Or.inr rfl, ha⟩
    · rintro (h1 | ⟨x, hx | rfl, hxn⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨x, hx, hxn⟩)
      · exact Or.inr hxn
  | .bound _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .pi _ _, _ | .letE _ _ _, _
  | .proj _ _ _, _ | .natLit _, _ | .strLit _, _ => by simp [DExpr.spine]

theorem openTerm_spine_allNames :
    ∀ (e : OpenTerm) (n : Name),
      n ∈ e.allNames ↔ n ∈ e.spine.1.allNames ∨ ∃ a ∈ e.spine.2, n ∈ a.allNames
  | .app f a, n => by
    simp only [OpenTermH.allNames, OpenTermH.spine, List.mem_append, List.mem_singleton,
      openTerm_spine_allNames f n]
    constructor
    · rintro ((h1 | ⟨x, hx, hxn⟩) | ha)
      · exact Or.inl h1
      · exact Or.inr ⟨x, Or.inl hx, hxn⟩
      · exact Or.inr ⟨a, Or.inr rfl, ha⟩
    · rintro (h1 | ⟨x, hx | rfl, hxn⟩)
      · exact Or.inl (Or.inl h1)
      · exact Or.inl (Or.inr ⟨x, hx, hxn⟩)
      · exact Or.inr hxn
  | .bound _, _ | .free _, _ | .sort _, _ | .const _ _, _ | .lam _ _, _ | .pi _ _, _
  | .letE _ _ _, _ | .proj _ _ _, _ | .natLit _, _ | .strLit _, _ => by simp [OpenTermH.spine]

theorem openTerm_apps_allNames (fn : OpenTerm) (args : List OpenTerm) (n : Name) :
    n ∈ (fn.apps args).allNames ↔ n ∈ fn.allNames ∨ ∃ a ∈ args, n ∈ a.allNames := by
  induction args generalizing fn with
  | nil => simp [OpenTermH.apps]
  | cons a as ih =>
    change n ∈ (OpenTermH.apps (fn.app a) as).allNames ↔ _
    rw [ih]
    simp only [OpenTermH.allNames, List.mem_append]
    constructor
    · rintro ((h1 | h2) | ⟨x, hx, hxn⟩)
      · exact Or.inl h1
      · exact Or.inr ⟨a, List.mem_cons_self, h2⟩
      · exact Or.inr ⟨x, List.mem_cons_of_mem _ hx, hxn⟩
    · rintro (h1 | ⟨x, hx, hxn⟩)
      · exact Or.inl (Or.inl h1)
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact Or.inl (Or.inr hxn)
        · exact Or.inr ⟨x, hx', hxn⟩

theorem openTerm_mapVars_allNames {onB onF : Nat → Nat → OpenTerm} {S : List Name}
    (hB : ∀ d i n, n ∈ (onB d i).allNames → n ∈ S)
    (hF : ∀ d x n, n ∈ (onF d x).allNames → n ∈ S) :
    ∀ (d : Nat) (e : OpenTerm) (n : Name),
      n ∈ (e.mapVars onB onF d).allNames → n ∈ e.allNames ∨ n ∈ S
  | d, .bound i, n, hn => Or.inr (hB d i n hn)
  | d, .free x, n, hn => Or.inr (hF d x n hn)
  | _, .sort _, _, hn | _, .natLit _, _, hn | _, .strLit _, _, hn => by
    simp [OpenTermH.mapVars, OpenTermH.allNames] at hn
  | _, .const _ _, _, hn => Or.inl hn
  | d, .app f a, n, hn => by
    simp only [OpenTermH.mapVars, OpenTermH.allNames, List.mem_append] at hn ⊢
    rcases hn with h | h
    · exact (openTerm_mapVars_allNames hB hF d f n h).imp Or.inl id
    · exact (openTerm_mapVars_allNames hB hF d a n h).imp Or.inr id
  | d, .lam t b, n, hn => by
    simp only [OpenTermH.mapVars, OpenTermH.allNames, List.mem_append] at hn ⊢
    rcases hn with h | h
    · exact (openTerm_mapVars_allNames hB hF d t n h).imp Or.inl id
    · exact (openTerm_mapVars_allNames hB hF (d + 1) b n h).imp Or.inr id
  | d, .pi t b, n, hn => by
    simp only [OpenTermH.mapVars, OpenTermH.allNames, List.mem_append] at hn ⊢
    rcases hn with h | h
    · exact (openTerm_mapVars_allNames hB hF d t n h).imp Or.inl id
    · exact (openTerm_mapVars_allNames hB hF (d + 1) b n h).imp Or.inr id
  | d, .letE t w b, n, hn => by
    simp only [OpenTermH.mapVars, OpenTermH.allNames, List.mem_append] at hn ⊢
    rcases hn with (h | h) | h
    · exact (openTerm_mapVars_allNames hB hF d t n h).imp (fun x => Or.inl (Or.inl x)) id
    · exact (openTerm_mapVars_allNames hB hF d w n h).imp (fun x => Or.inl (Or.inr x)) id
    · exact (openTerm_mapVars_allNames hB hF (d + 1) b n h).imp Or.inr id
  | d, .proj o _ s, n, hn => by
    cases o with
    | name _ =>
      simp only [OpenTermH.mapVars, OpenTermH.allNames, List.mem_cons] at hn ⊢
      rcases hn with rfl | h
      · exact Or.inl (Or.inl rfl)
      · exact (openTerm_mapVars_allNames hB hF d s n h).imp Or.inr id
    | priv _ =>
      simp only [OpenTermH.mapVars, OpenTermH.allNames] at hn ⊢
      exact openTerm_mapVars_allNames hB hF d s n hn

theorem openTerm_shift_allNames (v : OpenTerm) (k : Nat) (n : Name)
    (hn : n ∈ (v.shift k).allNames) : n ∈ v.allNames := by
  have h := openTerm_mapVars_allNames (S := [])
    (fun _ _ _ hx => by simp [OpenTermH.allNames] at hx)
    (fun _ _ _ hx => by simp [OpenTermH.allNames] at hx) 0 v n hn
  rcases h with h | h
  · exact h
  · cases h

theorem openTerm_substOne_allNames (v : OpenTerm) (e : OpenTerm) (k : Nat) (n : Name)
    (hn : n ∈ (e.substOne v k).allNames) : n ∈ e.allNames ∨ n ∈ v.allNames :=
  openTerm_mapVars_allNames (S := v.allNames)
    (fun d i n hx => by
      by_cases h1 : i < d
      · simp [h1, OpenTermH.allNames] at hx
      · by_cases h2 : i = d
        · simp [h2] at hx
          exact openTerm_shift_allNames v d n hx
        · simp [h1, h2, OpenTermH.allNames] at hx)
    (fun _ _ _ hx => by simp [OpenTermH.allNames] at hx) k e n hn

theorem openTerm_abstractOne_allNames (x : Nat) (e : OpenTerm) :
    (e.abstractOne x).allNames = e.allNames := by
  have hgo : ∀ (d : Nat) (e : OpenTerm),
      (e.mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) d).allNames =
        e.allNames := by
    intro d e
    induction e generalizing d with
    | bound _ | sort _ | natLit _ | strLit _ => rfl
    | const h _ => cases h <;> rfl
    | free y => by_cases h : y = x <;> simp [OpenTermH.mapVars, h, OpenTermH.allNames]
    | app f a ihf iha => simp [OpenTermH.mapVars, OpenTermH.allNames, ihf, iha]
    | lam t b iht ihb => simp [OpenTermH.mapVars, OpenTermH.allNames, iht, ihb]
    | pi t b iht ihb => simp [OpenTermH.mapVars, OpenTermH.allNames, iht, ihb]
    | letE t w b iht ihw ihb => simp [OpenTermH.mapVars, OpenTermH.allNames, iht, ihw, ihb]
    | proj o _ s ihs => cases o <;> simp [OpenTermH.mapVars, OpenTermH.allNames, ihs]
  exact hgo 0 e

theorem openTerm_bindRaw_allNames (isLam : Bool) (bs : List OpenBinderT) (body : OpenTerm) :
    (OpenTermH.bindRaw isLam bs body).allNames =
      (bs.flatMap fun b => b.2.allNames) ++ body.allNames := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    cases isLam with
    | false =>
      change (b.2.pi ((OpenTermH.bindRaw false bs body).abstractOne b.1)).allNames = _
      simp only [OpenTermH.allNames, openTerm_abstractOne_allNames, ih, List.flatMap_cons,
        List.append_assoc]
    | true =>
      change (b.2.lam ((OpenTermH.bindRaw true bs body).abstractOne b.1)).allNames = _
      simp only [OpenTermH.allNames, openTerm_abstractOne_allNames, ih, List.flatMap_cons,
        List.append_assoc]

theorem openTerm_substLevels_allNames (ps : List Name) (us : List ULevel) :
    ∀ e : OpenTerm, (e.substLevels ps us).allNames = e.allNames
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => rfl
  | .const h _ => by cases h <;> rfl
  | .app f a => by simp [OpenTermH.substLevels, OpenTermH.allNames,
      openTerm_substLevels_allNames ps us f, openTerm_substLevels_allNames ps us a]
  | .lam t b => by simp [OpenTermH.substLevels, OpenTermH.allNames,
      openTerm_substLevels_allNames ps us t, openTerm_substLevels_allNames ps us b]
  | .pi t b => by simp [OpenTermH.substLevels, OpenTermH.allNames,
      openTerm_substLevels_allNames ps us t, openTerm_substLevels_allNames ps us b]
  | .letE t v b => by simp [OpenTermH.substLevels, OpenTermH.allNames,
      openTerm_substLevels_allNames ps us t, openTerm_substLevels_allNames ps us v,
      openTerm_substLevels_allNames ps us b]
  | .proj o _ s => by
    cases o <;> simp [OpenTermH.substLevels, OpenTermH.allNames, openTerm_substLevels_allNames ps us s]

theorem openTerm_lvlMapEq_allNames {e₁ e₂ : OpenTerm} (h : OpenTermH.LvlMapEq e₁ e₂) :
    e₁.allNames = e₂.allNames := by
  induction h with
  | bound | free | sort _ | natLit | strLit => rfl
  | @const hd _ _ _ => cases hd <;> rfl
  | app _ _ ih1 ih2 => simp [OpenTermH.allNames, ih1, ih2]
  | lam _ _ ih1 ih2 => simp [OpenTermH.allNames, ih1, ih2]
  | pi _ _ ih1 ih2 => simp [OpenTermH.allNames, ih1, ih2]
  | letE _ _ _ ih1 ih2 ih3 => simp [OpenTermH.allNames, ih1, ih2, ih3]
  | @proj hd _ _ _ _ ih => cases hd <;> simp [OpenTermH.allNames, ih]

/-! ### 6. Section 6a: `ContainerCatalogueT` and `ReplaceQueueAt` prune + rename -/

/-- The name closure of the dependency cone of `d` with rows `rs`. -/
def coneClosed (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row) : List Name :=
  let rows := logical before
  coneIter before rows rows.length (d.mentions ++ sp ++ rs.flatMap Row.refs)

/-- One `coneStep` beyond `coneClosed`: agrees with `coneClosed` on every row in `logical before`,
and contains `r.refs` for every row `r` in the cone (including names that are not predecessor rows). -/
def coneReach (sp : List Name) (before : List Entry) (d : Decl) (rs : List Row) : List Name :=
  coneStep before (logical before) (coneClosed sp before d rs)

theorem mem_coneReach_of_mem_coneClosed {sp : List Name} {before : List Entry} {d : Decl}
    {rs : List Row} {n : Name} (h : n ∈ coneClosed sp before d rs) :
    n ∈ coneReach sp before d rs :=
  mem_coneStep_of_mem h

theorem mem_coneClosed_of_row_mem_coneReach {sp : List Name} {before : List Entry} {d : Decl}
    {rs : List Row} {r : Row} (hr : r ∈ logical before) (hn : r.name ∈ coneReach sp before d rs) :
    r.name ∈ coneClosed sp before d rs :=
  coneIter_fixedPoint before (logical before) _ r hr hn

theorem mem_cone_of_mem_coneReach {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r : Row} (hr : r ∈ logical before) (hn : r.name ∈ coneReach sp before d rs) :
    r ∈ cone sp before d rs := by
  simp only [cone, List.mem_filter]
  exact ⟨hr, List.contains_iff_mem.mpr (mem_coneClosed_of_row_mem_coneReach hr hn)⟩

theorem coneReach_refs {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {r : Row} (hr : r ∈ logical before) (hn : r.name ∈ coneReach sp before d rs)
    {m : Name} (href : m ∈ r.refs) :
    m ∈ coneReach sp before d rs := by
  have hcl : r.name ∈ coneClosed sp before d rs := mem_coneClosed_of_row_mem_coneReach hr hn
  simp only [coneReach, coneStep, List.mem_append, List.mem_flatMap]
  exact Or.inr ⟨r, hr, by rw [List.contains_iff_mem.mpr hcl]; exact List.mem_append_left _ href⟩

theorem coneReach_seed {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {m : Name} (h : m ∈ d.mentions ++ sp ++ rs.flatMap Row.refs) :
    m ∈ coneReach sp before d rs :=
  mem_coneReach_of_mem_coneClosed (mem_coneIter_of_mem _ h)

theorem hosts_of_coneReach {rows' : List Row} {ν : Renaming} {sp : List Name} {before : List Entry}
    {d : Decl} {rs : List Row} (hH : ∀ r ∈ cone sp before d rs, r.rename ν ∈ rows')
    {r : Row} (hr : r ∈ logical before) (hn : r.name ∈ coneReach sp before d rs) :
    r.rename ν ∈ rows' :=
  hH r (mem_cone_of_mem_coneReach hr hn)

theorem coneReach_container_entry {sp : List Name} {before : List Entry} {d : Decl} {rs : List Row}
    {primary : List Name} {containers : List (Name × ContainerAt SessionHead Name)}
    {seeds : List (List (DExpr SessionHead))}
    (hcat : ContainerCatalogueT (logical before) primary containers seeds)
    {n : Name} {ci : ContainerAt SessionHead Name}
    (hmem : (n, ci) ∈ containers) (hn : n ∈ coneReach sp before d rs) :
    (∀ s ∈ ci.siblingOccs, s ∈ coneReach sp before d rs) ∧
    (∀ ss ∈ ci.siblingCtors, ∀ ct ∈ ss, ∀ m ∈ ct.allNames, m ∈ coneReach sp before d rs) := by
  obtain ⟨_, _, hall, _⟩ := hcat
  have hci := hall (n, ci) hmem
  dsimp only at hci
  obtain ⟨hocc, hsibLen, hctLen, _, _, _, ⟨rf, hrf, hrfNm, _, _, _, ni, cs, rec, refl, nst, res, idx, hrfK⟩, hsibs⟩ := hci
  have hrfCl : rf.name ∈ coneReach sp before d rs := hrfNm ▸ hocc ▸ hn
  refine ⟨?_, ?_⟩
  · intro s hs
    have href : s ∈ rf.refs := by
      simp only [Row.refs, hrfK, Kind.refs, List.mem_append]
      exact Or.inr (Or.inr hs)
    exact coneReach_refs hrf hrfCl href
  · intro ss hss ct hct m hm
    obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp hss
    have hj : j < ci.nsorts := hctLen ▸ hjLt
    obtain ⟨hsib, hct', rsib, hrsib, hrsibNm, _, _, _, ni', cs', rec', refl', nst', res', idx', hrsibK, hcsLen, hctors⟩ := hsibs ⟨j, hj⟩
    have hrsibCl : rsib.name ∈ coneReach sp before d rs := by
      have href : rsib.name ∈ rf.refs := by
        simp only [Row.refs, hrfK, Kind.refs, List.mem_append]
        exact Or.inr (Or.inr (hrsibNm ▸ List.getElem_mem hsib))
      exact coneReach_refs hrf hrfCl href
    obtain ⟨k, hkLt, rfl⟩ := List.mem_iff_getElem.mp hct
    have hk : k < cs'.length := hcsLen.symm ▸ hkLt
    obtain ⟨rc, hrc, hrcNm, _, _, _, _, _, hrcType⟩ := hctors ⟨k, hk⟩
    have hrcCl : rc.name ∈ coneReach sp before d rs := by
      have href : rc.name ∈ rsib.refs := by
        simp only [Row.refs, hrsibK, Kind.refs, List.mem_append]
        exact Or.inr (Or.inl (hrcNm ▸ List.getElem_mem hk))
      exact coneReach_refs hrsib hrsibCl href
    have hallEq := openTerm_toClosedDExpr_allNames hrcType
    rw [hallEq, openTerm_allNames_toOpen] at hm
    have href : m ∈ rc.refs := by
      simp only [Row.refs, List.mem_append]; exact Or.inl hm
    exact coneReach_refs hrc hrcCl href

theorem dexpr_rename_constNames (ν : Renaming) :
    ∀ e : DExpr SessionHead, DExpr.constNames (DExpr.rename ν e) = (DExpr.constNames e).map ν.f
  | .const (.name n) _ => rfl
  | .const (.priv _) _ | .bound _ | .sort _ | .natLit _ | .strLit _ => rfl
  | .app f a => by
    rw [show DExpr.rename ν (.app f a) = .app (DExpr.rename ν f) (DExpr.rename ν a) from rfl]
    simp [DExpr.constNames, dexpr_rename_constNames ν f, dexpr_rename_constNames ν a]
  | .lam t b => by
    rw [show DExpr.rename ν (.lam t b) = .lam (DExpr.rename ν t) (DExpr.rename ν b) from rfl]
    simp [DExpr.constNames, dexpr_rename_constNames ν t, dexpr_rename_constNames ν b]
  | .pi t b => by
    rw [show DExpr.rename ν (.pi t b) = .pi (DExpr.rename ν t) (DExpr.rename ν b) from rfl]
    simp [DExpr.constNames, dexpr_rename_constNames ν t, dexpr_rename_constNames ν b]
  | .letE t v b => by
    rw [show DExpr.rename ν (.letE t v b) =
        .letE (DExpr.rename ν t) (DExpr.rename ν v) (DExpr.rename ν b) from rfl]
    simp [DExpr.constNames, dexpr_rename_constNames ν t, dexpr_rename_constNames ν v,
      dexpr_rename_constNames ν b]
  | .proj o i s => by
    rw [show DExpr.rename ν (.proj o i s) = .proj (SessionHead.rename ν o) i (DExpr.rename ν s) from rfl]
    simp [DExpr.constNames, dexpr_rename_constNames ν s]

theorem kind_isFormer_rename (ν : Renaming) (k : Kind) :
    (k.rename ν).isFormer = k.isFormer := by
  cases k <;> rfl

theorem containerCatalogueT_prune_rename {rows' : List Row} {ν : Renaming} {sp : List Name}
    {before : List Entry} {d : Decl} {rs : List Row}
    (keepFn : Name → Bool)
    (hH : ∀ r ∈ cone sp before d rs, r.rename ν ∈ rows')
    {primary : List Name} {containers : List (Name × ContainerAt SessionHead Name)}
    {seeds : List (List (DExpr SessionHead))}
    (hcat : ContainerCatalogueT (logical before) primary containers seeds)
    (hkeepMem : ∀ n, keepFn n = true → n ∈ coneReach sp before d rs)
    (hkeepOfRow : ∀ r ∈ logical before, r.name ∈ coneReach sp before d rs → keepFn r.name = true)
    (hseedsCl : ∀ ss ∈ seeds, ∀ ct ∈ ss, ∀ m ∈ ct.allNames, m ∈ coneReach sp before d rs) :
    let containers' := (containers.filter fun nc => keepFn nc.1).map fun (n, ci) => (ν.f n, ContainerAt.rename ν ci)
    ContainerCatalogueT rows' (primary.map ν.f) containers' (seeds.map (·.map (DExpr.rename ν))) := by
  intro containers'
  obtain ⟨hndC, hdisj, hall, hq⟩ := hcat
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hmap : containers'.map Prod.fst = ((containers.filter fun nc => keepFn nc.1).map Prod.fst).map ν.f := by
      simp [containers', List.map_map, Function.comp_def]
    rw [hmap]
    exact (List.Nodup.sublist (List.filter_sublist.map Prod.fst) hndC).map ν.inj
  · intro n' hn' hmem
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hn'
    obtain ⟨⟨m, ci⟩, hm, heq⟩ := List.mem_map.mp hmem
    dsimp only at heq
    obtain ⟨⟨m₀, ci₀⟩, hm₀, hmeq⟩ := List.mem_map.mp hm
    cases hmeq
    have hmEq : m₀ = n := ν.inj heq
    subst hmEq
    have hmIn : (m₀, ci₀) ∈ containers := (List.mem_filter.mp hm₀).1
    exact hdisj m₀ hn (List.mem_map.mpr ⟨(m₀, ci₀), hmIn, rfl⟩)
  · intro nc hnc
    obtain ⟨⟨n, ci⟩, hmemF, rfl⟩ := List.mem_map.mp hnc
    obtain ⟨hmem, hkeep⟩ := List.mem_filter.mp hmemF
    have hnCl : n ∈ coneReach sp before d rs := hkeepMem n hkeep
    have hci := hall (n, ci) hmem
    dsimp only at hci ⊢
    obtain ⟨hocc, hsibLen, hctLen, hlvLen, hsortLt, hgetOcc,
      ⟨rf, hrf, hrfNm, hrfPs, hrfU, hrfP, ni, cs, rec, refl, nst, res, idx, hrfK⟩, hsibs⟩ := hci
    have hrfCl : rf.name ∈ coneReach sp before d rs := hrfNm ▸ hocc ▸ hnCl
    refine ⟨by simp [ContainerAt.rename, hocc], by simp [ContainerAt.rename, hsibLen],
      by simp [ContainerAt.rename, hctLen], by simp [ContainerAt.rename, hlvLen], hsortLt,
      by simp [ContainerAt.rename, hgetOcc], ?_, ?_⟩
    · refine ⟨rf.rename ν, hosts_of_coneReach hH hrf hrfCl, by simp [Row.rename, hrfNm],
        hrfPs, hrfU, hrfP, ni, cs.map ν.f, rec, refl, nst, res, idx, by simp [Row.rename, hrfK, Kind.rename, ContainerAt.rename]⟩
    · intro j
      obtain ⟨hsib, hct, rsib, hrsib, hrsibNm, hrsibPs, hrsibU, hrsibP,
        ni', cs', rec', refl', nst', res', idx', hrsibK, hcsLen, hctors⟩ := hsibs j
      have hrsibCl : rsib.name ∈ coneReach sp before d rs := by
        have href : rsib.name ∈ rf.refs := by
          simp only [Row.refs, hrfK, Kind.refs, List.mem_append]
          exact Or.inr (Or.inr (hrsibNm ▸ List.getElem_mem hsib))
        exact coneReach_refs hrf hrfCl href
      refine ⟨by simpa [ContainerAt.rename] using hsib, by simpa [ContainerAt.rename] using hct,
        rsib.rename ν, hosts_of_coneReach hH hrsib hrsibCl,
        by simp [Row.rename, hrsibNm, ContainerAt.rename], hrsibPs, hrsibU, hrsibP,
        ni', cs'.map ν.f, rec', refl', nst', res', idx',
        by simp [Row.rename, hrsibK, Kind.rename, ContainerAt.rename],
        by simp [ContainerAt.rename, hcsLen], ?_⟩
      intro k
      have hkLt : k.val < cs'.length := by simpa using k.isLt
      obtain ⟨rc, hrc, hrcNm, hrcPs, hrcU, hrcP, nf, hrcK, hrcTy⟩ := hctors ⟨k.val, hkLt⟩
      have hrcCl : rc.name ∈ coneReach sp before d rs := by
        have href : rc.name ∈ rsib.refs := by
          simp only [Row.refs, hrsibK, Kind.refs, List.mem_append]
          exact Or.inr (Or.inl (hrcNm ▸ List.getElem_mem hkLt))
        exact coneReach_refs hrsib hrsibCl href
      refine ⟨rc.rename ν, hosts_of_coneReach hH hrc hrcCl,
        by simp [Row.rename, hrcNm], hrcPs, hrcU, hrcP, nf,
        by simp [Row.rename, hrcK, Kind.rename, ContainerAt.rename], ?_⟩
      simp only [Row.rename, ← openTerm_rename_toOpen, openTerm_toClosedDExpr_rename, hrcTy, Option.map_some]
      simp [ContainerAt.rename]
  · dsimp only
    intro n' hn' hnotPrim hnotCont
    simp only [List.mem_flatMap, List.mem_append, List.mem_flatten] at hn'
    have hexOrig : ∃ n, n' = ν.f n ∧ n ∈ coneReach sp before d rs ∧
        n ∈ ((seeds.flatten ++ containers.flatMap fun (_, ci) => ci.siblingCtors.flatten).flatMap DExpr.constNames) := by
      rcases hn' with ⟨e', he', hn'e⟩
      rcases he' with ⟨ss', hss', he'ss⟩ | ⟨⟨m', ci'⟩, hmc', he'c⟩
      · obtain ⟨ss, hss, rfl⟩ := List.mem_map.mp hss'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'ss
        rw [dexpr_rename_constNames] at hn'e
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hn'e
        refine ⟨n, rfl, hseedsCl ss hss e he n (dexpr_constNames_sub_allNames hn), ?_⟩
        simp only [List.mem_flatMap, List.mem_append, List.mem_flatten]
        exact ⟨e, Or.inl ⟨ss, hss, he⟩, hn⟩
      · obtain ⟨⟨m, ci⟩, hmF, hmeq⟩ := List.mem_map.mp hmc'
        cases hmeq
        obtain ⟨hmIn, hkeepM⟩ := List.mem_filter.mp hmF
        have hmCl : m ∈ coneReach sp before d rs := hkeepMem m hkeepM
        simp only [ContainerAt.rename] at he'c
        obtain ⟨ss', hss', he'ss⟩ := he'c
        obtain ⟨ss, hss, rfl⟩ := List.mem_map.mp hss'
        obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'ss
        rw [dexpr_rename_constNames] at hn'e
        obtain ⟨n, hn, rfl⟩ := List.mem_map.mp hn'e
        have hcl := (coneReach_container_entry ⟨hndC, hdisj, hall, hq⟩ hmIn hmCl).2 ss hss e he n
          (dexpr_constNames_sub_allNames hn)
        refine ⟨n, rfl, hcl, ?_⟩
        simp only [List.mem_flatMap, List.mem_append, List.mem_flatten]
        exact ⟨e, Or.inr ⟨(m, ci), hmIn, ⟨ss, hss, he⟩⟩, hn⟩
    obtain ⟨n, rfl, hnCl, hnQ⟩ := hexOrig
    have hnNotP : n ∉ primary := fun hp => hnotPrim (List.mem_map_of_mem hp)
    have hnNotC : n ∉ containers.map Prod.fst := by
      intro hc
      obtain ⟨⟨m, ci⟩, hmIn, rfl⟩ := List.mem_map.mp hc
      have hci := hall (m, ci) hmIn
      dsimp only at hci
      obtain ⟨hocc, _, _, _, _, _, ⟨rf, hrf, hrfNm, _⟩, _⟩ := hci
      have hmKeep : keepFn m = true :=
        hrfNm ▸ hkeepOfRow rf hrf (hrfNm.symm ▸ hnCl)
      apply hnotCont
      exact List.mem_map.mpr ⟨(ν.f m, ContainerAt.rename ν ci),
        List.mem_map.mpr ⟨(m, ci), List.mem_filter.mpr ⟨hmIn, hmKeep⟩, rfl⟩, rfl⟩
    obtain ⟨r, hr, hrNm, hrNF⟩ := hq n hnQ hnNotP hnNotC
    exact ⟨r.rename ν, hosts_of_coneReach hH hr (hrNm ▸ hnCl), by simp [Row.rename, hrNm],
      by simp [Row.rename, kind_isFormer_rename, hrNF]⟩

theorem sessionLitSupport_fixed (ν : Renaming) (isNat : Bool) (hd : SessionHead) :
    sessionLitSupport isNat (SessionHead.rename ν hd) ↔ sessionLitSupport isNat hd := by
  cases isNat with
  | true =>
    cases hd with
    | name n =>
      simp only [SessionHead.rename, sessionLitSupport, SessionHead.name.injEq]
      constructor
      · rintro ⟨m, hm, heq⟩
        have hfix := natLiteralNames_fixed ν m hm
        exact ⟨m, hm, ν.inj (heq.trans hfix.symm)⟩
      · rintro ⟨m, hm, heq⟩
        subst heq
        exact ⟨n, hm, natLiteralNames_fixed ν n hm⟩
    | priv a => simp [SessionHead.rename, sessionLitSupport]
  | false =>
    cases hd with
    | name n =>
      simp only [SessionHead.rename, sessionLitSupport, SessionHead.name.injEq]
      constructor
      · rintro ⟨m, hm, heq⟩
        have hfix := stringLiteralNames_fixed ν m hm
        exact ⟨m, hm, ν.inj (heq.trans hfix.symm)⟩
      · rintro ⟨m, hm, heq⟩
        subst heq
        exact ⟨n, hm, stringLiteralNames_fixed ν n hm⟩
    | priv a => simp [SessionHead.rename, sessionLitSupport]

theorem dexpr_mentions_rename (ν : Renaming)
    {P₁ P₂ : SessionHead → Prop}
    (hP : ∀ hd, P₂ (SessionHead.rename ν hd) ↔ P₁ hd) :
    ∀ e : DExpr SessionHead,
      (DExpr.rename ν e).Mentions P₂ sessionLitSupport ↔ e.Mentions P₁ sessionLitSupport
  | .bound _ | .sort _ => Iff.rfl
  | .const hd _ => hP hd
  | .app f a => or_congr (dexpr_mentions_rename ν hP f) (dexpr_mentions_rename ν hP a)
  | .lam t b => or_congr (dexpr_mentions_rename ν hP t) (dexpr_mentions_rename ν hP b)
  | .pi t b => or_congr (dexpr_mentions_rename ν hP t) (dexpr_mentions_rename ν hP b)
  | .letE t v b =>
      or_congr (dexpr_mentions_rename ν hP t)
        (or_congr (dexpr_mentions_rename ν hP v) (dexpr_mentions_rename ν hP b))
  | .proj o _ s => or_congr (hP o) (dexpr_mentions_rename ν hP s)
  | .natLit _ => by
      simp only [DExpr.rename, DExpr.mapHead, DExpr.Mentions]
      constructor
      · rintro ⟨hd', hlit, hp2⟩
        cases hd' with
        | name n =>
          obtain ⟨m, hm, heq⟩ := hlit
          injection heq with hmn
          subst hmn
          have hfix := natLiteralNames_fixed ν n hm
          refine ⟨.name n, ⟨n, hm, rfl⟩, (hP (.name n)).mp ?_⟩
          simpa [SessionHead.rename, hfix] using hp2
        | priv _ => obtain ⟨_, _, h⟩ := hlit; cases h
      · rintro ⟨hd, hlit, hp1⟩
        exact ⟨SessionHead.rename ν hd, (sessionLitSupport_fixed ν true hd).mpr hlit, (hP hd).mpr hp1⟩
  | .strLit _ => by
      simp only [DExpr.rename, DExpr.mapHead, DExpr.Mentions]
      constructor
      · rintro ⟨hd', hlit, hp2⟩
        cases hd' with
        | name n =>
          obtain ⟨m, hm, heq⟩ := hlit
          injection heq with hmn
          subst hmn
          have hfix := stringLiteralNames_fixed ν n hm
          refine ⟨.name n, ⟨n, hm, rfl⟩, (hP (.name n)).mp ?_⟩
          simpa [SessionHead.rename, hfix] using hp2
        | priv _ => obtain ⟨_, _, h⟩ := hlit; cases h
      · rintro ⟨hd, hlit, hp1⟩
        exact ⟨SessionHead.rename ν hd, (sessionLitSupport_fixed ν false hd).mpr hlit, (hP hd).mpr hp1⟩

private theorem find?_filter_map_rename (ν : Renaming)
    {containers : List (Name × ContainerAt SessionHead Name)}
    (hnd : (containers.map Prod.fst).Nodup)
    (keepFn : Name → Bool) (n : Name) :
    let containers' := (containers.filter fun nc => keepFn nc.1).map fun (m, ci) => (ν.f m, ContainerAt.rename ν ci)
    (containers'.find? (·.1 == ν.f n)).map Prod.snd =
      if keepFn n then ((containers.find? (·.1 == n)).map Prod.snd).map (ContainerAt.rename ν)
      else none := by
  induction containers with
  | nil => simp
  | cons hd tl ih =>
    obtain ⟨m, ci⟩ := hd
    simp only [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨hmNot, hndTl⟩ := hnd
    by_cases hmn : m = n
    · subst hmn
      cases hk : keepFn m with
      | true => simp [hk]
      | false =>
        simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte]
        have hnotIn : ∀ x ∈ (tl.filter fun nc => keepFn nc.1).map fun (a, c) => (ν.f a, ContainerAt.rename ν c),
            (x.1 == ν.f m) = false := by
          intro x hx
          obtain ⟨⟨a, c⟩, ha, rfl⟩ := List.mem_map.mp hx
          have haTl : a ∈ tl.map Prod.fst := List.mem_map.mpr ⟨(a, c), (List.mem_filter.mp ha).1, rfl⟩
          have hne : a ≠ m := fun heq => hmNot (heq ▸ haTl)
          exact beq_false_of_ne (fun h => hne (ν.inj h))
        rw [List.find?_eq_none.mpr (by intro x hx; simp [hnotIn x hx])]
        rfl
    · have hne : (ν.f m == ν.f n) = false := beq_false_of_ne (fun h => hmn (ν.inj h))
      have hne0 : (m == n) = false := beq_false_of_ne hmn
      cases hk : keepFn m with
      | true =>
        simp only [List.filter_cons, hk, ↓reduceIte, List.map_cons, List.find?_cons, hne, hne0]
        exact ih hndTl
      | false =>
        simp only [List.filter_cons, hk, Bool.false_eq_true, ↓reduceIte, List.find?_cons, hne0]
        exact ih hndTl

private theorem dexpr_rename_privApp (ν : Renaming) (np : Nat) (lsB : List RawUniv) (cb a : Nat)
    (tail : List (DExpr SessionHead)) :
    DExpr.rename ν (privApp SessionHead.priv np lsB cb a tail) =
      privApp SessionHead.priv np lsB cb a (tail.map (DExpr.rename ν)) := by
  unfold privApp
  have hfold : ∀ (xs : List (DExpr SessionHead)) (f : DExpr SessionHead),
      DExpr.rename ν (xs.foldl .app f) = (xs.map (DExpr.rename ν)).foldl .app (DExpr.rename ν f) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih =>
      intro f
      simp only [List.foldl_cons, List.map_cons]
      exact ih (.app f x)
  rw [hfold, List.map_append]
  congr 2
  rw [List.map_ofFn]
  rfl

private theorem dexpr_privApp_allNames (np : Nat) (lsB : List RawUniv) (cb a : Nat)
    (tail : List (DExpr SessionHead)) (m : Name)
    (hm : m ∈ (privApp SessionHead.priv np lsB cb a tail).allNames) :
    ∃ x ∈ tail, m ∈ x.allNames := by
  unfold privApp at hm
  have hfold : ∀ (xs : List (DExpr SessionHead)) (f : DExpr SessionHead),
      m ∈ (xs.foldl .app f).allNames → m ∈ f.allNames ∨ ∃ x ∈ xs, m ∈ x.allNames := by
    intro xs
    induction xs with
    | nil => intro f h; exact Or.inl h
    | cons x xs ih =>
      intro f h
      rcases ih (.app f x) h with h1 | ⟨y, hy, hym⟩
      · simp only [DExpr.allNames, List.mem_append] at h1
        rcases h1 with hf | hx
        · exact Or.inl hf
        · exact Or.inr ⟨x, List.mem_cons_self .., hx⟩
      · exact Or.inr ⟨y, List.mem_cons_of_mem _ hy, hym⟩
  rcases hfold _ _ hm with h0 | ⟨x, hx, hxm⟩
  · simp [DExpr.allNames] at h0
  · rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h1
      simp [DExpr.allNames] at hxm
    · exact ⟨x, h2, hxm⟩

/-- Combined cone-closedness + prune/rename transport for `ReplaceBodyAt`. -/
theorem replaceBodyAt_prune_rename {ν : Renaming}
    {S : List Name} {keepFn : Name → Bool}
    {containers : List (Name × ContainerAt SessionHead Name)}
    (hndC : (containers.map Prod.fst).Nodup)
    (hkeepOfS : ∀ n ci, (n, ci) ∈ containers → n ∈ S → keepFn n = true)
    (hcatS : ∀ n ci, (n, ci) ∈ containers → n ∈ S →
      (∀ s ∈ ci.siblingOccs, s ∈ S) ∧
      (∀ ss ∈ ci.siblingCtors, ∀ ct ∈ ss, ∀ m ∈ ct.allNames, m ∈ S))
    {primary : List Name} {np : Nat} {lsB : List RawUniv}
    {cb : Nat} {e out : DExpr SessionHead} {σ τ : Leap.SessionTheory.RunState SessionHead Name}
    (hrb : ReplaceBodyAt
      (fun | .name n => (containers.find? (·.1 == n)).map Prod.snd | .priv _ => none)
      (primary.map .name) SessionHead.priv sessionLitSupport np lsB cb e σ out τ)
    (heS : ∀ m ∈ e.allNames, m ∈ S)
    (hregS : ∀ ent ∈ σ.1, ent.key.containerOcc ∈ S ∧
      (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ S) ∧
      (∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ S))
    (hqS : ∀ item ∈ σ.2, ∀ ct ∈ item, ∀ m ∈ ct.allNames, m ∈ S) :
    let containers' := (containers.filter fun nc => keepFn nc.1).map fun (n, ci) => (ν.f n, ContainerAt.rename ν ci)
    let cFn' : SessionHead → Option (ContainerAt SessionHead Name) :=
      fun | .name n => (containers'.find? (·.1 == n)).map Prod.snd | .priv _ => none
    (∀ m ∈ out.allNames, m ∈ S) ∧
    (∀ ent ∈ τ.1, ent.key.containerOcc ∈ S ∧
      (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ S) ∧
      (∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ S)) ∧
    (∀ item ∈ τ.2, ∀ ct ∈ item, ∀ m ∈ ct.allNames, m ∈ S) ∧
    ReplaceBodyAt cFn' ((primary.map ν.f).map .name) SessionHead.priv sessionLitSupport np lsB cb
      (DExpr.rename ν e) (Registry.rename ν σ.1, σ.2.map (·.map (DExpr.rename ν)))
      (DExpr.rename ν out) (Registry.rename ν τ.1, τ.2.map (·.map (DExpr.rename ν))) := by
  intro containers' cFn'
  have hP_eq : ∀ (reg : Registry) (hd : SessionHead),
      ((SessionHead.rename ν hd ∈ (primary.map ν.f).map .name ∨
        ∃ a, a < (Registry.rename ν reg).length ∧ SessionHead.priv a = SessionHead.rename ν hd) ↔
      (hd ∈ primary.map .name ∨ ∃ a, a < reg.length ∧ SessionHead.priv a = hd)) := by
    intro reg hd
    cases hd with
    | name n =>
      simp only [SessionHead.rename, List.mem_map, SessionHead.name.injEq,
        Registry.rename, List.length_map, reduceCtorEq, and_false, exists_false, or_false]
      constructor
      · rintro ⟨_, ⟨m, hm, rfl⟩, heq⟩; exact ⟨m, hm, ν.inj heq⟩
      · rintro ⟨m, hm, rfl⟩; exact ⟨ν.f m, ⟨m, hm, rfl⟩, rfl⟩
    | priv a =>
      simp [SessionHead.rename, Registry.rename]
  induction hrb with
  | @existing cb e hd ls args ci absDs σ hhit habs a haKey =>
    obtain ⟨hsp, hci, hlsLen, hnpLe, d, hdMem, hdMent⟩ := hhit
    cases hd with
    | priv _ => cases hci
    | name n =>
      have hfind : ∃ nc ∈ containers, nc.1 = n ∧ nc.2 = ci := by
        simp only [Option.map_eq_some_iff] at hci
        obtain ⟨nc, hnc, rfl⟩ := hci
        exact ⟨nc, List.mem_of_find?_eq_some hnc, beq_iff_eq.mp (by simpa using List.find?_some hnc), rfl⟩
      obtain ⟨⟨n', ci'⟩, hmemC, rfl, rfl⟩ := hfind
      have hnS : n' ∈ S := by
        apply heS
        rw [dexpr_spine_allNames, hsp]
        exact Or.inl (List.mem_singleton_self _)
      have hkeepN : keepFn n' = true := hkeepOfS n' ci' hmemC hnS
      have hargsS : ∀ x ∈ args, ∀ m ∈ x.allNames, m ∈ S := by
        intro x hx m hm
        apply heS
        rw [dexpr_spine_allNames, hsp]
        exact Or.inr ⟨x, hx, hm⟩
      refine ⟨?_, hregS, hqS, ?_⟩
      · intro m hm
        obtain ⟨x, hx, hxm⟩ := dexpr_privApp_allNames np lsB cb a.val (args.drop ci'.nparams) m hm
        exact hargsS x (List.mem_of_mem_drop hx) m hxm
      · rw [dexpr_rename_privApp]
        have hhit' : ContainerHit cFn' ((primary.map ν.f).map .name) SessionHead.priv sessionLitSupport
            (Registry.rename ν σ.1) (DExpr.rename ν e) (.name (ν.f n')) ls (args.map (DExpr.rename ν))
            (ContainerAt.rename ν ci') := by
          refine ⟨by rw [dexpr_rename_spine, hsp]; simp [DExpr.rename, DExpr.mapHead, SessionHead.rename],
            ?_, hlsLen, by simpa [ContainerAt.rename] using hnpLe,
            DExpr.rename ν d, ?_, (dexpr_mentions_rename ν (hP_eq σ.1) d).mpr hdMent⟩
          · dsimp only [cFn']
            rw [find?_filter_map_rename ν hndC keepFn n', hkeepN]
            simp [hci]
          · rw [← List.map_take]
            exact List.mem_map_of_mem hdMem
        have habs' : ((args.map (DExpr.rename ν)).take (ContainerAt.rename ν ci').nparams).mapM
            (DExpr.abstractParam np cb 0) = some (absDs.map (DExpr.rename ν)) := by
          rw [ContainerAt.rename, ← List.map_take, List.mapM_map]
          have hgo : ∀ (xs ys : List (DExpr SessionHead)),
              xs.mapM (DExpr.abstractParam np cb 0) = some ys →
              xs.mapM (fun x => DExpr.abstractParam np cb 0 (DExpr.rename ν x)) =
                some (ys.map (DExpr.rename ν)) := by
            intro xs
            induction xs with
            | nil => intro ys h; cases h; rfl
            | cons x xs ih =>
              intro ys h
              simp only [List.mapM_cons, Bind.bind, Pure.pure,
                Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
              obtain ⟨y, hy, ys', hys', hEq⟩ := h; subst hEq
              refine ⟨DExpr.rename ν y, ?_, ys'.map (DExpr.rename ν), ih ys' hys', rfl⟩
              rw [dexpr_rename_abstractParam, hy]; rfl
          exact hgo _ _ habs
        rw [List.map_drop]
        exact ReplaceBodyAt.existing hhit' habs' ⟨a.val, by simp [Registry.rename]⟩
          (by
            have hget : (Registry.rename ν σ.1)[a.val]'(by simp [Registry.rename]) =
                AuxEntryAt.rename ν (σ.1[a]) := by
              change (σ.1.map (AuxEntryAt.rename ν))[a.val] = _; exact List.getElem_map _
            change ((Registry.rename ν σ.1)[a.val]'(by simp [Registry.rename])).key = _
            rw [hget]
            simp only [AuxEntryAt.rename, haKey, AuxKeyAt.rename, ContainerAt.rename])
  | @allocate cb e hd ls args ci absDs σ entries hhit habs hfresh hsibs hsortLt =>
    obtain ⟨hsp, hci, hlsLen, hnpLe, d, hdMem, hdMent⟩ := hhit
    cases hd with
    | priv _ => cases hci
    | name n =>
      have hfind : ∃ nc ∈ containers, nc.1 = n ∧ nc.2 = ci := by
        simp only [Option.map_eq_some_iff] at hci
        obtain ⟨nc, hnc, rfl⟩ := hci
        exact ⟨nc, List.mem_of_find?_eq_some hnc, beq_iff_eq.mp (by simpa using List.find?_some hnc), rfl⟩
      obtain ⟨⟨n', ci'⟩, hmemC, rfl, rfl⟩ := hfind
      have hnS : n' ∈ S := by
        apply heS
        rw [dexpr_spine_allNames, hsp]
        exact Or.inl (List.mem_singleton_self _)
      have hkeepN : keepFn n' = true := hkeepOfS n' ci' hmemC hnS
      have hargsS : ∀ x ∈ args, ∀ m ∈ x.allNames, m ∈ S := by
        intro x hx m hm
        apply heS
        rw [dexpr_spine_allNames, hsp]
        exact Or.inr ⟨x, hx, hm⟩
      have habsS : ∀ p ∈ absDs, ∀ m ∈ p.allNames, m ∈ S := by
        have hgo : ∀ (xs ys : List (DExpr SessionHead)),
            xs.mapM (DExpr.abstractParam np cb 0) = some ys →
            (∀ x ∈ xs, ∀ m ∈ x.allNames, m ∈ S) →
            ∀ p ∈ ys, ∀ m ∈ p.allNames, m ∈ S := by
          intro xs
          induction xs with
          | nil => intro ys h _ p hp; cases h; cases hp
          | cons x xs ih =>
            intro ys h hxs p hp
            simp only [List.mapM_cons, Bind.bind, Pure.pure,
              Option.bind_eq_some_iff, Option.some.injEq] at h
            obtain ⟨y, hy, ys', hys', hEq⟩ := h; subst hEq
            rcases List.mem_cons.mp hp with rfl | hp'
            · intro m hm
              rw [dexpr_abstractParam_allNames np hy] at hm
              exact hxs x (List.mem_cons_self ..) m hm
            · exact ih ys' hys' (fun z hz => hxs z (List.mem_cons_of_mem _ hz)) p hp'
        exact hgo _ _ habs (fun x hx => hargsS x (List.mem_of_mem_take hx))
      have ⟨hsibS, hctS⟩ := hcatS n' ci' hmemC hnS
      obtain ⟨hso, hsc, hne, hentries⟩ := hsibs
      have hentS : ∀ ent ∈ entries, ent.key.containerOcc ∈ S ∧
          (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ S) ∧
          (∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ S) := by
        intro ent hent
        obtain ⟨j, hjLt, rfl⟩ := List.mem_iff_getElem.mp hent
        have hj : j < ci'.nsorts := hne ▸ hjLt
        obtain ⟨hkey, hfor⟩ := hentries ⟨j, hj⟩
        refine ⟨by rw [hkey]; exact hsibS _ (List.getElem_mem (by rw [hso]; exact hj)),
          by rw [hkey]; exact habsS, ?_⟩
        intro ct hct m hm
        have hgo : ∀ {cs specs : List (DExpr SessionHead)},
            List.Forall₂ (fun ctor specBody => ∃ peeled copied,
              DExpr.peelPis ci'.nparams ctor = some peeled ∧
              DExpr.copyLevels ci'.levelParams ls peeled = some copied ∧
              specBody = DExpr.instTerms absDs 0 copied) cs specs →
            (∀ c ∈ cs, ∀ m ∈ c.allNames, m ∈ S) →
            ∀ s ∈ specs, ∀ m ∈ s.allNames, m ∈ S := by
          intro cs specs hF hcs s hs m hm
          induction hF with
          | nil => cases hs
          | @cons c s₀ cs' specs' h1 _ ih =>
            rcases List.mem_cons.mp hs with rfl | hs'
            · obtain ⟨peeled, copied, hp, hc, rfl⟩ := h1
              rcases dexpr_instTerms_allNames absDs copied 0 m hm with hcop | ⟨a, ha, ham⟩
              · rw [dexpr_copyLevels_allNames _ _ hc] at hcop
                exact hcs c (List.mem_cons_self ..) m (dexpr_peelPis_allNames hp m hcop)
              · exact habsS a ha m ham
            · exact ih (fun z hz => hcs z (List.mem_cons_of_mem _ hz)) hs'
        exact hgo hfor (hctS _ (List.getElem_mem (by rw [hsc]; exact hj))) ct hct m hm
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro m hm
        obtain ⟨x, hx, hxm⟩ := dexpr_privApp_allNames np lsB cb (σ.1.length + ci'.sortIdx) (args.drop ci'.nparams) m hm
        exact hargsS x (List.mem_of_mem_drop hx) m hxm
      · intro ent hent
        rcases List.mem_append.mp hent with h1 | h2
        · exact hregS ent h1
        · exact hentS ent h2
      · intro item hitem
        rcases List.mem_append.mp hitem with h1 | h2
        · exact hqS item h1
        · obtain ⟨ent, hent, rfl⟩ := List.mem_map.mp h2
          exact (hentS ent hent).2.2
      · rw [dexpr_rename_privApp]
        have hhit' : ContainerHit cFn' ((primary.map ν.f).map .name) SessionHead.priv sessionLitSupport
            (Registry.rename ν σ.1) (DExpr.rename ν e) (.name (ν.f n')) ls (args.map (DExpr.rename ν))
            (ContainerAt.rename ν ci') := by
          refine ⟨by rw [dexpr_rename_spine, hsp]; simp [DExpr.rename, DExpr.mapHead, SessionHead.rename],
            ?_, hlsLen, by simpa [ContainerAt.rename] using hnpLe,
            DExpr.rename ν d, ?_, (dexpr_mentions_rename ν (hP_eq σ.1) d).mpr hdMent⟩
          · dsimp only [cFn']
            rw [find?_filter_map_rename ν hndC keepFn n', hkeepN]
            simp [hci]
          · rw [← List.map_take]
            exact List.mem_map_of_mem hdMem
        have habs' : ((args.map (DExpr.rename ν)).take (ContainerAt.rename ν ci').nparams).mapM
            (DExpr.abstractParam np cb 0) = some (absDs.map (DExpr.rename ν)) := by
          rw [ContainerAt.rename, ← List.map_take, List.mapM_map]
          have hgo : ∀ (xs ys : List (DExpr SessionHead)),
              xs.mapM (DExpr.abstractParam np cb 0) = some ys →
              xs.mapM (fun x => DExpr.abstractParam np cb 0 (DExpr.rename ν x)) =
                some (ys.map (DExpr.rename ν)) := by
            intro xs
            induction xs with
            | nil => intro ys h; cases h; rfl
            | cons x xs ih =>
              intro ys h
              simp only [List.mapM_cons, Bind.bind, Pure.pure,
                Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
              obtain ⟨y, hy, ys', hys', hEq⟩ := h; subst hEq
              refine ⟨DExpr.rename ν y, ?_, ys'.map (DExpr.rename ν), ih ys' hys', rfl⟩
              rw [dexpr_rename_abstractParam, hy]; rfl
          exact hgo _ _ habs
        have hfresh' : ∀ ent ∈ Registry.rename ν σ.1,
            ent.key ≠ ⟨(ContainerAt.rename ν ci').occ, (ContainerAt.rename ν ci').sortIdx, ls, absDs.map (DExpr.rename ν)⟩ := by
          intro ent hent heq
          obtain ⟨ent₀, hent₀, rfl⟩ := List.mem_map.mp hent
          apply hfresh ent₀ hent₀
          cases hk0 : ent₀.key with
          | mk occ₀ sort₀ ls₀ ps₀ =>
            simp only [AuxEntryAt.rename, hk0, AuxKeyAt.rename, ContainerAt.rename, AuxKeyAt.mk.injEq] at heq
            obtain ⟨h1, h2, h3, h4⟩ := heq
            have hdInj : Function.Injective (DExpr.rename ν) := by
              intro a b h
              induction a generalizing b with
              | bound i => cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact h
              | sort u => cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact h
              | const hd us =>
                cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢
                exact ⟨sessionHead_rename_inj ν h.1, h.2⟩
              | app f a ihf iha =>
                cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢
                exact ⟨ihf h.1, iha h.2⟩
              | lam t b iht ihb =>
                cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢
                exact ⟨iht h.1, ihb h.2⟩
              | pi t b iht ihb =>
                cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢
                exact ⟨iht h.1, ihb h.2⟩
              | letE t v b iht ihv ihb =>
                cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢
                exact ⟨iht h.1, ihv h.2.1, ihb h.2.2⟩
              | proj o i s ihs =>
                cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢
                exact ⟨sessionHead_rename_inj ν h.1, h.2.1, ihs h.2.2⟩
              | natLit k => cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact h
              | strLit s => cases b <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact h
            have hpsEq : ps₀ = absDs := List.map_injective_iff.mpr hdInj h4
            simp [ν.inj h1, h2, h3, hpsEq]
        have hsibs' : SiblingsAt ls (ContainerAt.rename ν ci') (absDs.map (DExpr.rename ν))
            (Registry.rename ν entries) := by
          refine ⟨by simp [ContainerAt.rename, hso], by simp [ContainerAt.rename, hsc],
            by simp [Registry.rename, ContainerAt.rename, hne], fun j => ?_⟩
          obtain ⟨hkey, hfor⟩ := hentries j
          refine ⟨by simp [Registry.rename, AuxEntryAt.rename, hkey, AuxKeyAt.rename, ContainerAt.rename], ?_⟩
          simp only [Registry.rename, AuxEntryAt.rename, ContainerAt.rename, List.getElem_map]
          have hmapFor : ∀ {l₁ l₂ : List (DExpr SessionHead)},
              List.Forall₂ (fun ctor specBody => ∃ peeled copied,
                DExpr.peelPis ci'.nparams ctor = some peeled ∧
                DExpr.copyLevels ci'.levelParams ls peeled = some copied ∧
                specBody = DExpr.instTerms absDs 0 copied) l₁ l₂ →
              List.Forall₂ (fun ctor specBody => ∃ peeled copied,
                DExpr.peelPis ci'.nparams ctor = some peeled ∧
                DExpr.copyLevels ci'.levelParams ls peeled = some copied ∧
                specBody = DExpr.instTerms (absDs.map (DExpr.rename ν)) 0 copied)
                (l₁.map (DExpr.rename ν)) (l₂.map (DExpr.rename ν)) := by
            intro l₁ l₂ hF
            induction hF with
            | nil => exact .nil
            | cons h1 _ ih =>
              obtain ⟨peeled, copied, hp, hc, rfl⟩ := h1
              exact .cons ⟨DExpr.rename ν peeled, DExpr.rename ν copied,
                by rw [dexpr_rename_peelPis, hp]; rfl,
                by rw [dexpr_rename_copyLevels, hc]; rfl,
                by rw [dexpr_rename_instTerms]⟩ ih
          exact hmapFor hfor
        have hstep := ReplaceBodyAt.allocate (lsB := lsB) (σ := (Registry.rename ν σ.1, σ.2.map (·.map (DExpr.rename ν))))
          hhit' habs' hfresh' hsibs' (by simpa [Registry.rename, ContainerAt.rename] using hsortLt)
        simpa [Registry.rename, List.map_append, List.map_map, Function.comp_def, AuxEntryAt.rename,
          ContainerAt.rename, List.map_drop] using hstep
  | @app cb f a f' a' σ τ υ hnoHit hf ha ihf iha =>
    have hfS : ∀ m ∈ f.allNames, m ∈ S := fun m hm => heS m (List.mem_append_left _ hm)
    have haS : ∀ m ∈ a.allNames, m ∈ S := fun m hm => heS m (List.mem_append_right _ hm)
    obtain ⟨hf'S, hτRegS, hτQS, hrbF⟩ := ihf hfS hregS hqS
    obtain ⟨ha'S, hυRegS, hυQS, hrbA⟩ := iha haS hτRegS hτQS
    refine ⟨fun m hm => ?_, hυRegS, hυQS, ReplaceBodyAt.app ?_ hrbF hrbA⟩
    · rcases List.mem_append.mp hm with h1 | h2
      · exact hf'S m h1
      · exact ha'S m h2
    · rintro ⟨hd', ls, args', ci', hsp', hci', hlsLen, hnpLe, d', hd'Mem, hd'Ment⟩
      have hspOrig : ((DExpr.mapHead (SessionHead.rename ν) f).app (DExpr.mapHead (SessionHead.rename ν) a)).spine =
          (DExpr.rename ν (DExpr.app f a).spine.1, (DExpr.app f a).spine.2.map (DExpr.rename ν)) :=
        dexpr_rename_spine ν (.app f a)
      rw [hsp'] at hspOrig
      have hhdEq : DExpr.rename ν (DExpr.app f a).spine.1 = DExpr.const hd' ls := congrArg Prod.fst hspOrig.symm
      have hargsEq : (DExpr.app f a).spine.2.map (DExpr.rename ν) = args' := congrArg Prod.snd hspOrig.symm
      cases hsp1 : (DExpr.app f a).spine.1 <;> simp [hsp1, DExpr.rename, DExpr.mapHead] at hhdEq
      rename_i hd₀ ls₀
      obtain ⟨rfl, rfl⟩ := hhdEq
      cases hd₀ with
      | priv _ => simp [SessionHead.rename, cFn'] at hci'
      | name n =>
        dsimp only [SessionHead.rename, cFn'] at hci'
        rw [find?_filter_map_rename ν hndC keepFn n] at hci'
        split at hci'
        · simp only [Option.map_eq_some_iff] at hci'
          obtain ⟨ci₀, hci₀, rfl⟩ := hci'
          subst hargsEq
          rw [ContainerAt.rename, ← List.map_take] at hd'Mem
          obtain ⟨d₀, hd₀Mem, rfl⟩ := List.mem_map.mp hd'Mem
          have hd₀Ment := (dexpr_mentions_rename ν (hP_eq σ.1) d₀).mp hd'Ment
          apply hnoHit
          refine ⟨.name n, ls₀, (DExpr.app f a).spine.2, ci₀,
            Prod.ext hsp1 rfl, Option.map_eq_some_iff.mpr hci₀, hlsLen,
            by simpa [ContainerAt.rename] using hnpLe, d₀, hd₀Mem, hd₀Ment⟩
        · cases hci'
  | pi _ _ ih1 ih2 =>
    obtain ⟨hA'S, hτR, hτQ, h1⟩ := ih1 (fun m hm => heS m (List.mem_append_left _ hm)) hregS hqS
    obtain ⟨hB'S, hυR, hυQ, h2⟩ := ih2 (fun m hm => heS m (List.mem_append_right _ hm)) hτR hτQ
    exact ⟨fun m hm => (List.mem_append.mp hm).elim (hA'S m) (hB'S m), hυR, hυQ, ReplaceBodyAt.pi h1 h2⟩
  | lam _ _ ih1 ih2 =>
    obtain ⟨hA'S, hτR, hτQ, h1⟩ := ih1 (fun m hm => heS m (List.mem_append_left _ hm)) hregS hqS
    obtain ⟨hB'S, hυR, hυQ, h2⟩ := ih2 (fun m hm => heS m (List.mem_append_right _ hm)) hτR hτQ
    exact ⟨fun m hm => (List.mem_append.mp hm).elim (hA'S m) (hB'S m), hυR, hυQ, ReplaceBodyAt.lam h1 h2⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    obtain ⟨hA'S, hτR, hτQ, h1⟩ := ih1 (fun m hm => heS m (List.mem_append_left _ (List.mem_append_left _ hm))) hregS hqS
    obtain ⟨hv'S, hυR, hυQ, h2⟩ := ih2 (fun m hm => heS m (List.mem_append_left _ (List.mem_append_right _ hm))) hτR hτQ
    obtain ⟨hB'S, hωR, hωQ, h3⟩ := ih3 (fun m hm => heS m (List.mem_append_right _ hm)) hυR hυQ
    refine ⟨fun m hm => ?_, hωR, hωQ, ReplaceBodyAt.letE h1 h2 h3⟩
    rcases List.mem_append.mp hm with h12 | h3'
    · exact (List.mem_append.mp h12).elim (hA'S m) (hv'S m)
    · exact hB'S m h3'
  | @proj cb n i x x' σ τ _ ih =>
    cases n with
    | name nm =>
      have hxS : ∀ m ∈ x.allNames, m ∈ S := fun m hm => heS m (List.mem_cons_of_mem _ hm)
      obtain ⟨hx'S, hτR, hτQ, h1⟩ := ih hxS hregS hqS
      refine ⟨fun m hm => ?_, hτR, hτQ, ReplaceBodyAt.proj h1⟩
      rcases List.mem_cons.mp hm with rfl | hm'
      · exact heS m List.mem_cons_self
      · exact hx'S m hm'
    | priv _ =>
      have hxS : ∀ m ∈ x.allNames, m ∈ S := heS
      obtain ⟨hx'S, hτR, hτQ, h1⟩ := ih hxS hregS hqS
      exact ⟨hx'S, hτR, hτQ, ReplaceBodyAt.proj h1⟩
  | @leaf cb e σ hleaf =>
    refine ⟨heS, hregS, hqS, ReplaceBodyAt.leaf ?_⟩
    cases e <;> simp [DExpr.rename, DExpr.mapHead] at hleaf ⊢

theorem replaceCtorsAt_prune_rename {ν : Renaming}
    {S : List Name} {keepFn : Name → Bool}
    {containers : List (Name × ContainerAt SessionHead Name)}
    (hndC : (containers.map Prod.fst).Nodup)
    (hkeepOfS : ∀ n ci, (n, ci) ∈ containers → n ∈ S → keepFn n = true)
    (hcatS : ∀ n ci, (n, ci) ∈ containers → n ∈ S →
      (∀ s ∈ ci.siblingOccs, s ∈ S) ∧
      (∀ ss ∈ ci.siblingCtors, ∀ ct ∈ ss, ∀ m ∈ ct.allNames, m ∈ S))
    {primary : List Name} {np : Nat} {lsB : List RawUniv}
    {cs outs : List (DExpr SessionHead)} {σ τ : Leap.SessionTheory.RunState SessionHead Name}
    (hrc : ReplaceCtorsAt
      (fun | .name n => (containers.find? (·.1 == n)).map Prod.snd | .priv _ => none)
      (primary.map .name) SessionHead.priv sessionLitSupport np lsB cs σ outs τ)
    (hcsS : ∀ c ∈ cs, ∀ m ∈ c.allNames, m ∈ S)
    (hregS : ∀ ent ∈ σ.1, ent.key.containerOcc ∈ S ∧
      (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ S) ∧
      (∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ S))
    (hqS : ∀ item ∈ σ.2, ∀ ct ∈ item, ∀ m ∈ ct.allNames, m ∈ S) :
    let containers' := (containers.filter fun nc => keepFn nc.1).map fun (n, ci) => (ν.f n, ContainerAt.rename ν ci)
    let cFn' : SessionHead → Option (ContainerAt SessionHead Name) :=
      fun | .name n => (containers'.find? (·.1 == n)).map Prod.snd | .priv _ => none
    (∀ c ∈ outs, ∀ m ∈ c.allNames, m ∈ S) ∧
    (∀ ent ∈ τ.1, ent.key.containerOcc ∈ S ∧
      (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ S) ∧
      (∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ S)) ∧
    (∀ item ∈ τ.2, ∀ ct ∈ item, ∀ m ∈ ct.allNames, m ∈ S) ∧
    ReplaceCtorsAt cFn' ((primary.map ν.f).map .name) SessionHead.priv sessionLitSupport np lsB
      (cs.map (DExpr.rename ν)) (Registry.rename ν σ.1, σ.2.map (·.map (DExpr.rename ν)))
      (outs.map (DExpr.rename ν)) (Registry.rename ν τ.1, τ.2.map (·.map (DExpr.rename ν))) := by
  induction hrc with
  | nil => exact ⟨(fun _ h _ _ => nomatch h), hregS, hqS, ReplaceCtorsAt.nil⟩
  | cons hb _ ih =>
    obtain ⟨hc'S, hτR, hτQ, hb'⟩ := replaceBodyAt_prune_rename hndC hkeepOfS hcatS hb
      (hcsS _ (List.mem_cons_self ..)) hregS hqS
    obtain ⟨hcs'S, hυR, hυQ, htl'⟩ := ih (fun c hc => hcsS c (List.mem_cons_of_mem _ hc)) hτR hτQ
    refine ⟨fun c hc => ?_, hυR, hυQ, .cons hb' htl'⟩
    rcases List.mem_cons.mp hc with rfl | hc'
    · exact hc'S
    · exact hcs'S c hc'

theorem replaceQueueAt_prune_rename {ν : Renaming}
    {S : List Name} {keepFn : Name → Bool}
    {containers : List (Name × ContainerAt SessionHead Name)}
    (hndC : (containers.map Prod.fst).Nodup)
    (hkeepOfS : ∀ n ci, (n, ci) ∈ containers → n ∈ S → keepFn n = true)
    (hcatS : ∀ n ci, (n, ci) ∈ containers → n ∈ S →
      (∀ s ∈ ci.siblingOccs, s ∈ S) ∧
      (∀ ss ∈ ci.siblingCtors, ∀ ct ∈ ss, ∀ m ∈ ct.allNames, m ∈ S))
    {primary : List Name} {np : Nat} {lsB : List RawUniv}
    {reg₀ regF : Registry} {q outss : List (List (DExpr SessionHead))}
    (hrq : ReplaceQueueAt
      (fun | .name n => (containers.find? (·.1 == n)).map Prod.snd | .priv _ => none)
      (primary.map .name) SessionHead.priv sessionLitSupport np lsB reg₀ q outss regF)
    (hregS : ∀ ent ∈ reg₀, ent.key.containerOcc ∈ S ∧
      (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ S) ∧
      (∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ S))
    (hqS : ∀ item ∈ q, ∀ ct ∈ item, ∀ m ∈ ct.allNames, m ∈ S) :
    let containers' := (containers.filter fun nc => keepFn nc.1).map fun (n, ci) => (ν.f n, ContainerAt.rename ν ci)
    let cFn' : SessionHead → Option (ContainerAt SessionHead Name) :=
      fun | .name n => (containers'.find? (·.1 == n)).map Prod.snd | .priv _ => none
    (∀ item ∈ outss, ∀ ct ∈ item, ∀ m ∈ ct.allNames, m ∈ S) ∧
    (∀ ent ∈ regF, ent.key.containerOcc ∈ S ∧
      (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ S) ∧
      (∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ S)) ∧
    ReplaceQueueAt cFn' ((primary.map ν.f).map .name) SessionHead.priv sessionLitSupport np lsB
      (Registry.rename ν reg₀) (q.map (·.map (DExpr.rename ν)))
      (outss.map (·.map (DExpr.rename ν))) (Registry.rename ν regF) := by
  induction hrq with
  | done => exact ⟨(fun _ h _ _ _ _ => nomatch h), hregS, ReplaceQueueAt.done⟩
  | step hct _ ih =>
    obtain ⟨hoS, hr1S, hq1S, hct'⟩ := replaceCtorsAt_prune_rename hndC hkeepOfS hcatS hct
      (hqS _ (List.mem_cons_self ..)) hregS (fun it hit => hqS it (List.mem_cons_of_mem _ hit))
    obtain ⟨hosS, hrfS, hrq'⟩ := ih hr1S hq1S
    refine ⟨fun it hit => ?_, hrfS, .step hct' hrq'⟩
    rcases List.mem_cons.mp hit with rfl | hit'
    · exact hoS
    · exact hosS it hit'

/-! ### 7. Section 6b: `UnannotatesT`, `ExposeStepT`, `TeleOpensT`, `FieldWalkT`, `peelPis` -/

private theorem list_contains_filter_map_rename {ν : Renaming} {S : List Name} {keepFn : Name → Bool}
    {gs : List Name} (hkeep : ∀ n ∈ gs, n ∈ S → keepFn n = true) {n : Name} (hnS : n ∈ S) :
    ((gs.filter keepFn).map ν.f).contains (ν.f n) = gs.contains n := by
  cases h : gs.contains n with
  | true =>
    have hm := List.contains_iff_mem.mp h
    exact List.contains_iff_mem.mpr (List.mem_map_of_mem (List.mem_filter.mpr ⟨hm, hkeep n hm hnS⟩))
  | false =>
    cases h2 : ((gs.filter keepFn).map ν.f).contains (ν.f n) with
    | false => rfl
    | true =>
      obtain ⟨m, hmF, heq⟩ := List.mem_map.mp (List.contains_iff_mem.mp h2)
      have hmn := ν.inj heq
      subst hmn
      have hT := List.contains_iff_mem.mpr (List.mem_filter.mp hmF).1
      rw [h] at hT
      cases hT

private theorem openTerm_gadgetArg_prune_rename {ν : Renaming} {S : List Name} {keepFn : Name → Bool}
    {unary binary : List Name}
    (hkeepU : ∀ n ∈ unary, n ∈ S → keepFn n = true)
    (hkeepB : ∀ n ∈ binary, n ∈ S → keepFn n = true)
    {x : OpenTerm} (hxS : ∀ m ∈ x.allNames, m ∈ S) :
    OpenTerm.gadgetArg ((unary.filter keepFn).map ν.f) ((binary.filter keepFn).map ν.f) (OpenTerm.rename ν x) =
      (OpenTerm.gadgetArg unary binary x).map (OpenTerm.rename ν) := by
  unfold OpenTerm.gadgetArg
  have hspR : (OpenTerm.rename ν x).spine =
      (OpenTerm.rename ν x.spine.1, x.spine.2.map (OpenTerm.rename ν)) :=
    openTermH_mapHead_spine (SessionHead.rename ν) x
  rw [hspR]
  cases hsp : x.spine with
  | mk hd args =>
    have hsp1 : x.spine.1 = hd := by rw [hsp]
    dsimp only
    cases hd with
    | const h ls =>
      cases h with
      | name n =>
        cases ls with
        | nil => rfl
        | cons u us =>
          cases us with
          | cons _ _ => rfl
          | nil =>
            cases args with
            | nil => rfl
            | cons a rest =>
              cases rest with
              | nil =>
                have hnS : n ∈ S := hxS n ((openTerm_spine_allNames x n).mpr (Or.inl (by rw [hsp1]; exact List.mem_singleton_self _)))
                simp only [OpenTerm.rename, OpenTermH.mapHead, SessionHead.rename, List.map_cons, List.map_nil]
                rw [list_contains_filter_map_rename hkeepU hnS]
                cases unary.contains n <;> rfl
              | cons b rest' =>
                cases rest' with
                | nil =>
                  have hnS : n ∈ S := hxS n ((openTerm_spine_allNames x n).mpr (Or.inl (by rw [hsp1]; exact List.mem_singleton_self _)))
                  simp only [OpenTerm.rename, OpenTermH.mapHead, SessionHead.rename, List.map_cons, List.map_nil]
                  rw [list_contains_filter_map_rename hkeepB hnS]
                  cases binary.contains n <;> rfl
                | cons _ _ => rfl
      | priv _ => rfl
    | bound _ | free _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => rfl

private theorem openTerm_gadgetArg_allNames {unary binary : List Name} {x y : OpenTerm}
    (h : OpenTerm.gadgetArg unary binary x = some y) :
    ∀ m ∈ y.allNames, m ∈ x.allNames := by
  unfold OpenTerm.gadgetArg at h
  cases hsp : x.spine with
  | mk hd args =>
    rw [hsp] at h
    cases hd with
    | const c ls =>
      cases c with
      | priv _ => cases h
      | name n =>
        cases ls with
        | nil => cases h
        | cons u us =>
          cases us with
          | cons _ _ => cases h
          | nil =>
            cases args with
            | nil => cases h
            | cons a rest =>
              cases rest with
              | nil =>
                dsimp only at h
                split at h
                · cases h
                  intro m hm
                  exact (openTerm_spine_allNames x m).mpr (Or.inr ⟨y, by rw [hsp]; exact List.mem_cons_self, hm⟩)
                · cases h
              | cons b rest' =>
                cases rest' with
                | nil =>
                  dsimp only at h
                  split at h
                  · cases h
                    intro m hm
                    exact (openTerm_spine_allNames x m).mpr (Or.inr ⟨y, by rw [hsp]; exact List.mem_cons_self, hm⟩)
                  · cases h
                | cons _ _ => cases h
    | bound _ | free _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => cases h

theorem unannotatesT_prune_rename {ν : Renaming} {S : List Name} {keepFn : Name → Bool}
    {unary binary : List Name}
    (hkeepU : ∀ n ∈ unary, n ∈ S → keepFn n = true)
    (hkeepB : ∀ n ∈ binary, n ∈ S → keepFn n = true)
    {x y : OpenTerm} (hu : UnannotatesT unary binary x y)
    (hxS : ∀ m ∈ x.allNames, m ∈ S) :
    (∀ m ∈ y.allNames, m ∈ S) ∧
    UnannotatesT ((unary.filter keepFn).map ν.f) ((binary.filter keepFn).map ν.f)
      (OpenTerm.rename ν x) (OpenTerm.rename ν y) := by
  induction hu with
  | done hnone =>
    refine ⟨hxS, UnannotatesT.done ?_⟩
    rw [openTerm_gadgetArg_prune_rename hkeepU hkeepB hxS, hnone]; rfl
  | strip hsome _ ih =>
    have hyS : ∀ m ∈ _, m ∈ S := fun m hm => hxS m (openTerm_gadgetArg_allNames hsome m hm)
    obtain ⟨hzS, hu'⟩ := ih hyS
    refine ⟨hzS, UnannotatesT.strip ?_ hu'⟩
    rw [openTerm_gadgetArg_prune_rename hkeepU hkeepB hxS, hsome]; rfl

theorem exposeStepT_closed_rename {rows' : List Row} {ν : Renaming} {sp : List Name} {before : List Entry}
    {d : Decl} {rs : List Row} (hH : ∀ r ∈ cone sp before d rs, r.rename ν ∈ rows')
    {x y : OpenTerm} (hstep : ExposeStepT (logical before) x y)
    (hxS : ∀ m ∈ x.allNames, m ∈ coneReach sp before d rs) :
    (∀ m ∈ y.allNames, m ∈ coneReach sp before d rs) ∧
    ExposeStepT rows' (OpenTerm.rename ν x) (OpenTerm.rename ν y) := by
  rcases hstep with ⟨A, b, v, rest, hsp, rfl⟩ | ⟨A, v, b, rest, hsp, rfl⟩ |
      ⟨n, us, rest, r, v, h, V', hsp, hr, hrNm, hrK, hrU, hrP, husLen, hlvl, rfl⟩
  · have hargsS : ∀ a ∈ v :: rest, ∀ m ∈ a.allNames, m ∈ coneReach sp before d rs := fun a ha m hm =>
      hxS m ((openTerm_spine_allNames x m).mpr (Or.inr ⟨a, hsp ▸ ha, hm⟩))
    have hlamS : ∀ m ∈ (OpenTermH.lam A b).allNames, m ∈ coneReach sp before d rs := fun m hm =>
      hxS m ((openTerm_spine_allNames x m).mpr (Or.inl (hsp ▸ hm)))
    refine ⟨fun m hm => ?_, Or.inl ⟨OpenTerm.rename ν A, OpenTerm.rename ν b,
      OpenTerm.rename ν v, rest.map (OpenTerm.rename ν), ?_, ?_⟩⟩
    · rcases (openTerm_apps_allNames _ _ m).mp hm with hsub | ⟨a, ha, ham⟩
      · rcases openTerm_substOne_allNames v b 0 m hsub with hb | hv
        · exact hlamS m (List.mem_append_right _ hb)
        · exact hargsS v (List.mem_cons_self ..) m hv
      · exact hargsS a (List.mem_cons_of_mem _ ha) m ham
    · simp only [OpenTerm.rename, openTermH_mapHead_spine, hsp]; rfl
    · simp only [OpenTerm.rename, openTermH_mapHead_apps, openTermH_mapHead_substOne]
  · have hargsS : ∀ a ∈ rest, ∀ m ∈ a.allNames, m ∈ coneReach sp before d rs := fun a ha m hm =>
      hxS m ((openTerm_spine_allNames x m).mpr (Or.inr ⟨a, hsp ▸ ha, hm⟩))
    have hletS : ∀ m ∈ (OpenTermH.letE A v b).allNames, m ∈ coneReach sp before d rs := fun m hm =>
      hxS m ((openTerm_spine_allNames x m).mpr (Or.inl (hsp ▸ hm)))
    refine ⟨fun m hm => ?_, Or.inr (Or.inl ⟨OpenTerm.rename ν A, OpenTerm.rename ν v,
      OpenTerm.rename ν b, rest.map (OpenTerm.rename ν), ?_, ?_⟩)⟩
    · rcases (openTerm_apps_allNames _ _ m).mp hm with hsub | ⟨a, ha, ham⟩
      · rcases openTerm_substOne_allNames v b 0 m hsub with hb | hv
        · exact hletS m (List.mem_append_right _ hb)
        · exact hletS m (List.mem_append_left _ (List.mem_append_right _ hv))
      · exact hargsS a ha m ham
    · simp only [OpenTerm.rename, openTermH_mapHead_spine, hsp]; rfl
    · simp only [OpenTerm.rename, openTermH_mapHead_apps, openTermH_mapHead_substOne]
  · have hnS : n ∈ coneReach sp before d rs :=
      hxS n ((openTerm_spine_allNames x n).mpr (Or.inl (by rw [hsp]; exact List.mem_singleton_self _)))
    have hargsS : ∀ a ∈ rest, ∀ m ∈ a.allNames, m ∈ coneReach sp before d rs := fun a ha m hm =>
      hxS m ((openTerm_spine_allNames x m).mpr (Or.inr ⟨a, hsp ▸ ha, hm⟩))
    have hVS : ∀ m ∈ V'.allNames, m ∈ coneReach sp before d rs := by
      intro m hm
      rw [← openTerm_lvlMapEq_allNames hlvl, openTerm_substLevels_allNames, openTerm_allNames_toOpen] at hm
      have href : m ∈ r.refs := by
        simp only [Row.refs, hrK, Kind.refs, List.mem_append]; exact Or.inr hm
      exact coneReach_refs hr (hrNm ▸ hnS) href
    refine ⟨fun m hm => ?_, Or.inr (Or.inr ⟨ν.f n, us, rest.map (OpenTerm.rename ν),
      r.rename ν, v.rename ν, h, OpenTerm.rename ν V', ?_, hosts_of_coneReach hH hr (hrNm ▸ hnS),
      by simp [Row.rename, hrNm], by simp [Row.rename, hrK, Kind.rename], hrU, hrP, husLen, ?_, ?_⟩)⟩
    · rcases (openTerm_apps_allNames _ _ m).mp hm with h1 | ⟨a, ha, ham⟩
      · exact hVS m h1
      · exact hargsS a ha m ham
    · simp only [OpenTerm.rename, openTermH_mapHead_spine, hsp]; rfl
    · simp only [Row.rename]
      rw [← openTerm_rename_toOpen]
      change ((v.toOpen.mapHead (SessionHead.rename ν)).substLevels r.params us).LvlMapEq _
      rw [← openTermH_mapHead_substLevels]
      exact openTermH_lvlMapEq_mapHead _ hlvl
    · simp only [OpenTerm.rename, openTermH_mapHead_apps]

theorem openTerm_isWhnfShape_rename (ν : Renaming) (x : OpenTerm) :
    (OpenTerm.rename ν x).isWhnfShape = x.isWhnfShape := by
  cases x <;> rfl

theorem openTerm_simple_rename (ν : Renaming) :
    ∀ {x : OpenTerm}, (OpenTerm.rename ν x).Simple ↔ x.Simple
  | .bound _ | .free _ | .sort _ => Iff.rfl
  | .pi _ _ => and_congr (openTerm_simple_rename ν) (openTerm_simple_rename ν)
  | .const _ _ | .app _ _ | .lam _ _ | .letE _ _ _ | .proj _ _ _ | .natLit _ | .strLit _ => Iff.rfl

theorem formerOpensT_rename (ν : Renaming) {x z : OpenTerm} {bs : List OpenBinderT}
    (ht : FormerOpensT x bs z) :
    FormerOpensT (OpenTerm.rename ν x) (bs.map (OpenBinderT.rename ν)) (OpenTerm.rename ν z) := by
  induction ht with
  | done => exact FormerOpensT.done
  | reduce hnw _ ih =>
    exact FormerOpensT.reduce (by rw [openTerm_isWhnfShape_rename]; exact hnw) ih
  | @peel A A' B i bs z hA _ ih =>
    simp only [List.map_cons, OpenBinderT.rename]
    refine FormerOpensT.peel (fun hsim => ?_) ?_
    · exact congrArg (OpenTerm.rename ν) (hA ((openTerm_simple_rename ν).mp hsim))
    · simpa [OpenTerm.rename, OpenTermH.mapHead, openTermH_mapHead_substOne] using ih

theorem openTerm_peelPis_abstractOne (x : Nat) :
    ∀ {k : Nat} {e e' : OpenTerm} {d : Nat},
      OpenTerm.peelPis k e = some e' →
      ∃ e'', OpenTerm.peelPis k (e.mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) d) = some e'' ∧
        e''.allNames = e'.allNames
  | 0, e, e', d, h => by
    cases h
    refine ⟨_, rfl, ?_⟩
    have hgo : ∀ (d : Nat) (t : OpenTerm),
        (t.mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) d).allNames =
          t.allNames := by
      intro d t; induction t generalizing d with
      | bound _ | sort _ | natLit _ | strLit _ => rfl
      | const h _ => cases h <;> rfl
      | free y => by_cases hy : y = x <;> simp [OpenTermH.mapVars, hy, OpenTermH.allNames]
      | app f a ihf iha => simp [OpenTermH.mapVars, OpenTermH.allNames, ihf, iha]
      | lam t b iht ihb => simp [OpenTermH.mapVars, OpenTermH.allNames, iht, ihb]
      | pi t b iht ihb => simp [OpenTermH.mapVars, OpenTermH.allNames, iht, ihb]
      | letE t w b iht ihw ihb => simp [OpenTermH.mapVars, OpenTermH.allNames, iht, ihw, ihb]
      | proj o _ s ihs => cases o <;> simp [OpenTermH.mapVars, OpenTermH.allNames, ihs]
    exact hgo d e
  | k + 1, .pi _ B, e', d, h => openTerm_peelPis_abstractOne x (d := d + 1) h
  | _ + 1, .bound _, _, _, h | _ + 1, .free _, _, _, h | _ + 1, .sort _, _, _, h
  | _ + 1, .const _ _, _, _, h | _ + 1, .app _ _, _, _, h | _ + 1, .lam _ _, _, _, h
  | _ + 1, .letE _ _ _, _, _, h | _ + 1, .proj _ _ _, _, _, h | _ + 1, .natLit _, _, _, h
  | _ + 1, .strLit _, _, _, h => by cases h

theorem openTerm_peelPis_bindRaw_allNames :
    ∀ (own : List OpenBinderT) (inner : OpenTerm),
      ∃ e', OpenTerm.peelPis own.length (OpenTermH.bindRaw false own inner) = some e' ∧
        e'.allNames = inner.allNames
  | [], inner => ⟨inner, rfl, rfl⟩
  | b :: bs, inner => by
    obtain ⟨e', hpeel, hall⟩ := openTerm_peelPis_bindRaw_allNames bs inner
    obtain ⟨e'', hpeel', hall'⟩ := openTerm_peelPis_abstractOne b.1 (d := 0) hpeel
    exact ⟨e'', hpeel', hall'.trans hall⟩

theorem fieldWalkT_prune_rename {rows' : List Row} {ν : Renaming} {sp : List Name} {before : List Entry}
    {d : Decl} {rs : List Row} (hH : ∀ r ∈ cone sp before d rs, r.rename ν ∈ rows')
    {unary binary : List Name} {keepFn : Name → Bool}
    (hkeepU : ∀ n ∈ unary, n ∈ coneReach sp before d rs → keepFn n = true)
    (hkeepB : ∀ n ∈ binary, n ∈ coneReach sp before d rs → keepFn n = true)
    {Avoid Avoid' Indep Indep' : OpenTerm → Prop}
    (hAv : ∀ x, Avoid x → Avoid' (OpenTerm.rename ν x))
    (hIn : ∀ x, Indep x → Indep' (OpenTerm.rename ν x))
    {x z : OpenTerm} {bs : List OpenBinderT}
    (hw : FieldWalkT (logical before) Avoid Indep unary binary x bs z)
    (hxS : ∀ m ∈ x.allNames, m ∈ coneReach sp before d rs) :
    (∀ b ∈ bs, ∀ m ∈ b.2.allNames, m ∈ coneReach sp before d rs) ∧
    (∀ m ∈ z.allNames, m ∈ coneReach sp before d rs) ∧
    FieldWalkT rows' Avoid' Indep'
      ((unary.filter keepFn).map ν.f) ((binary.filter keepFn).map ν.f)
      (OpenTerm.rename ν x) (bs.map (OpenBinderT.rename ν)) (OpenTerm.rename ν z) := by
  induction hw with
  | done => exact ⟨(fun _ h _ _ => nomatch h), hxS, FieldWalkT.done⟩
  | expose hstep _ ih =>
    obtain ⟨hyS, hstep'⟩ := exposeStepT_closed_rename hH hstep hxS
    obtain ⟨hbsS, hzS, hw'⟩ := ih hyS
    exact ⟨hbsS, hzS, .expose hstep' hw'⟩
  | @peel A A' B i bs z hu hA hI _ ih =>
    obtain ⟨hA'S, hu'⟩ := unannotatesT_prune_rename hkeepU hkeepB hu
      (fun m hm => hxS m (List.mem_append_left _ hm))
    have hBS : ∀ m ∈ (B.substOne (.free i) 0).allNames, m ∈ coneReach sp before d rs := by
      intro m hm
      rcases openTerm_substOne_allNames (.free i) B 0 m hm with h1 | h2
      · exact hxS m (List.mem_append_right _ h1)
      · cases h2
    obtain ⟨hbsS, hzS, hw'⟩ := ih hBS
    refine ⟨fun b hb => ?_, hzS, ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact hA'S
      · exact hbsS b hb'
    · simp only [List.map_cons, OpenBinderT.rename]
      refine FieldWalkT.peel hu' (hAv A' hA) (hIn A' hI) ?_
      simpa [OpenTerm.rename, OpenTermH.mapHead, openTermH_mapHead_substOne] using hw'

/-! ### 8. Section 6c: `GenRestoreOK` transport under `ν` and `RecStable` -/

theorem scopedT_rename (ν : Renaming) (xs : List Nat)
    {e : OpenTerm} (h : ScopedT xs e) : ScopedT xs (OpenTerm.rename ν e) := by
  induction e with
  | free _ => exact h
  | bound _ | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ _ ih => exact ih h

theorem binderScopeT_rename (ν : Renaming) :
    ∀ {xs : List Nat} {bs : List OpenBinderT},
      BinderScopeT xs bs → BinderScopeT xs (bs.map (OpenBinderT.rename ν))
  | _, [], _ => trivial
  | xs, (_, _) :: _, ⟨h1, h2⟩ => ⟨scopedT_rename ν xs h1, binderScopeT_rename ν h2⟩

theorem scopedG_rename (ν : Renaming) (xs : List Nat)
    {d : Nat} {e : GenTerm} (h : ScopedG xs d e) : ScopedG xs d (GenTerm.rename ν e) := by
  induction e generalizing d with
  | bound _ | free _ => exact h
  | sort _ | const _ _ | natLit _ | strLit _ => trivial
  | app _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | lam _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | pi _ _ ih1 ih2 => exact ⟨ih1 h.1, ih2 h.2⟩
  | letE _ _ _ ih1 ih2 ih3 => exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
  | proj _ _ _ ih => exact ih h

theorem binderScopeG_rename (ν : Renaming) :
    ∀ {xs : List Nat} {bs : List (OpenBinderH GenHead)},
      BinderScopeG xs bs → BinderScopeG xs (bs.map (OpenBinderG.rename ν))
  | _, [], _ => trivial
  | xs, (_, _) :: _, ⟨h1, h2⟩ => ⟨scopedG_rename ν xs h1, binderScopeG_rename ν h2⟩

theorem instLamsT_rename (ν : Renaming) :
    ∀ (t : GenTerm) (vs : List GenTerm),
      instLamsT (GenTerm.rename ν t) (vs.map (GenTerm.rename ν)) =
        (instLamsT t vs).map (GenTerm.rename ν)
  | _, [] => rfl
  | .lam _ body, v :: vs => by
    simp only [GenTerm.rename, OpenTermH.mapHead, List.map_cons, instLamsT,
      ← openTermH_mapHead_substOne]
    exact instLamsT_rename ν (body.substOne v 0) vs
  | .bound _, _ :: _ | .free _, _ :: _ | .sort _, _ :: _ | .const _ _, _ :: _
  | .app _ _, _ :: _ | .pi _ _, _ :: _ | .letE _ _ _, _ :: _ | .proj _ _ _, _ :: _
  | .natLit _, _ :: _ | .strLit _, _ :: _ => rfl

theorem openBindersT_rename (ν : Renaming) :
    ∀ (t : GenTerm) (vs : List GenTerm),
      openBindersT (GenTerm.rename ν t) (vs.map (GenTerm.rename ν)) =
        (openBindersT t vs).map (GenTerm.rename ν)
  | _, [] => rfl
  | .pi _ body, v :: vs => by
    simp only [GenTerm.rename, OpenTermH.mapHead, List.map_cons, openBindersT,
      ← openTermH_mapHead_substOne]
    exact openBindersT_rename ν (body.substOne v 0) vs
  | .lam _ body, v :: vs => by
    simp only [GenTerm.rename, OpenTermH.mapHead, List.map_cons, openBindersT,
      ← openTermH_mapHead_substOne]
    exact openBindersT_rename ν (body.substOne v 0) vs
  | .bound _, _ :: _ | .free _, _ :: _ | .sort _, _ :: _ | .const _ _, _ :: _
  | .app _ _, _ :: _ | .letE _ _ _, _ :: _ | .proj _ _ _, _ :: _
  | .natLit _, _ :: _ | .strLit _, _ :: _ => rfl

/-- Every `GenHead` occurring in `e` satisfies `Q`. -/
def GenTerm.AllHeads (Q : GenHead → Prop) : GenTerm → Prop
  | .const h _ => Q h
  | .app f a => AllHeads Q f ∧ AllHeads Q a
  | .lam t b | .pi t b => AllHeads Q t ∧ AllHeads Q b
  | .letE t v b => AllHeads Q t ∧ AllHeads Q v ∧ AllHeads Q b
  | .proj h _ s => Q h ∧ AllHeads Q s
  | _ => True

theorem genTerm_allHeads_of_toGen {Q : GenHead → Prop}
    (hname : ∀ n, Q (.name n)) (hpriv : ∀ a, Q (.privFam a)) :
    ∀ e : OpenTerm, GenTerm.AllHeads Q e.toGen
  | .bound _ | .free _ | .sort _ | .natLit _ | .strLit _ => trivial
  | .const h _ => by cases h <;> simp [OpenTerm.toGen, OpenTermH.mapHead, SessionHead.toGen, GenTerm.AllHeads, hname, hpriv]
  | .app f a => ⟨genTerm_allHeads_of_toGen hname hpriv f, genTerm_allHeads_of_toGen hname hpriv a⟩
  | .lam t b => ⟨genTerm_allHeads_of_toGen hname hpriv t, genTerm_allHeads_of_toGen hname hpriv b⟩
  | .pi t b => ⟨genTerm_allHeads_of_toGen hname hpriv t, genTerm_allHeads_of_toGen hname hpriv b⟩
  | .letE t v b => ⟨genTerm_allHeads_of_toGen hname hpriv t, genTerm_allHeads_of_toGen hname hpriv v, genTerm_allHeads_of_toGen hname hpriv b⟩
  | .proj h _ s => by
      cases h with
      | name n => exact ⟨hname n, genTerm_allHeads_of_toGen hname hpriv s⟩
      | priv a => exact ⟨hpriv a, genTerm_allHeads_of_toGen hname hpriv s⟩

theorem genTerm_allHeads_apps {Q : GenHead → Prop} {f : GenTerm} {xs : List GenTerm}
    (hf : GenTerm.AllHeads Q f) (hxs : ∀ x ∈ xs, GenTerm.AllHeads Q x) :
    GenTerm.AllHeads Q (f.apps xs) := by
  induction xs generalizing f with
  | nil => exact hf
  | cons x xs ih =>
    exact ih ⟨hf, hxs x (List.mem_cons_self ..)⟩ (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

theorem genTerm_allHeads_spine {Q : GenHead → Prop} :
    ∀ {e : GenTerm}, GenTerm.AllHeads Q e →
      GenTerm.AllHeads Q e.spine.1 ∧ ∀ a ∈ e.spine.2, GenTerm.AllHeads Q a
  | .app f a, ⟨hf, ha⟩ => by
    obtain ⟨h1, h2⟩ := genTerm_allHeads_spine hf
    refine ⟨h1, fun x hx => ?_⟩
    rcases List.mem_append.mp hx with hx1 | hx2
    · exact h2 x hx1
    · rw [List.mem_singleton.mp hx2]; exact ha
  | .bound _, h | .free _, h | .sort _, h | .const _ _, h | .lam _ _, h | .pi _ _, h
  | .letE _ _ _, h | .proj _ _ _, h | .natLit _, h | .strLit _, h =>
    ⟨h, fun _ hx => nomatch hx⟩

theorem genTerm_allHeads_mapVars {Q : GenHead → Prop} {onB onF : Nat → Nat → GenTerm}
    (hB : ∀ d i, GenTerm.AllHeads Q (onB d i)) (hF : ∀ d x, GenTerm.AllHeads Q (onF d x)) :
    ∀ (d : Nat) {e : GenTerm}, GenTerm.AllHeads Q e → GenTerm.AllHeads Q (e.mapVars onB onF d)
  | d, .bound i, _ => hB d i
  | d, .free x, _ => hF d x
  | _, .sort _, _ | _, .natLit _, _ | _, .strLit _, _ => trivial
  | _, .const _ _, h => h
  | d, .app _ _, ⟨h1, h2⟩ => ⟨genTerm_allHeads_mapVars hB hF d h1, genTerm_allHeads_mapVars hB hF d h2⟩
  | d, .lam _ _, ⟨h1, h2⟩ => ⟨genTerm_allHeads_mapVars hB hF d h1, genTerm_allHeads_mapVars hB hF (d + 1) h2⟩
  | d, .pi _ _, ⟨h1, h2⟩ => ⟨genTerm_allHeads_mapVars hB hF d h1, genTerm_allHeads_mapVars hB hF (d + 1) h2⟩
  | d, .letE _ _ _, ⟨h1, h2, h3⟩ =>
      ⟨genTerm_allHeads_mapVars hB hF d h1, genTerm_allHeads_mapVars hB hF d h2, genTerm_allHeads_mapVars hB hF (d + 1) h3⟩
  | d, .proj _ _ _, ⟨h1, h2⟩ => ⟨h1, genTerm_allHeads_mapVars hB hF d h2⟩

theorem genTerm_allHeads_shift {Q : GenHead → Prop} {v : GenTerm} (n : Nat)
    (hv : GenTerm.AllHeads Q v) : GenTerm.AllHeads Q (v.shift n) := by
  unfold OpenTermH.shift
  refine genTerm_allHeads_mapVars ?_ ?_ 0 hv
  · intro _ _; trivial
  · intro _ _; trivial

theorem genTerm_allHeads_substOne {Q : GenHead → Prop} {e v : GenTerm} (d : Nat)
    (he : GenTerm.AllHeads Q e) (hv : GenTerm.AllHeads Q v) :
    GenTerm.AllHeads Q (e.substOne v d) := by
  unfold OpenTermH.substOne
  refine genTerm_allHeads_mapVars ?_ ?_ d he
  · intro k i
    by_cases h1 : i < k
    · simp [h1, GenTerm.AllHeads]
    · by_cases h2 : i = k
      · subst h2
        have hlt : ¬ (i < i) := Nat.lt_irrefl i
        simp only [hlt, ↓reduceIte]
        exact genTerm_allHeads_shift i hv
      · simp [h1, h2, GenTerm.AllHeads]
  · intro _ _; trivial

theorem genTerm_allHeads_abstractOne {Q : GenHead → Prop} (x : Nat) {e : GenTerm}
    (he : GenTerm.AllHeads Q e) : GenTerm.AllHeads Q (e.abstractOne x) := by
  unfold OpenTermH.abstractOne
  refine genTerm_allHeads_mapVars ?_ ?_ 0 he
  · intro _ _; trivial
  · intro d j; by_cases h : j = x <;> simp [h, GenTerm.AllHeads]

theorem genTerm_allHeads_bindRaw {Q : GenHead → Prop} (isLam : Bool) {bs : List (OpenBinderH GenHead)}
    {body : GenTerm} (hbs : ∀ b ∈ bs, GenTerm.AllHeads Q b.2) (hb : GenTerm.AllHeads Q body) :
    GenTerm.AllHeads Q (OpenTermH.bindRaw isLam bs body) := by
  induction bs with
  | nil => exact hb
  | cons b bs ih =>
    have h1 := hbs b (List.mem_cons_self ..)
    have h2 := genTerm_allHeads_abstractOne b.1 (ih fun x hx => hbs x (List.mem_cons_of_mem _ hx))
    cases isLam <;> exact ⟨h1, h2⟩

theorem genTerm_allHeads_vars {Q : GenHead → Prop} (bs : List (OpenBinderH GenHead)) :
    ∀ v ∈ OpenTermH.vars bs, GenTerm.AllHeads Q v := by
  intro v hv
  induction bs with
  | nil => cases hv
  | cons b bs ih =>
    rcases List.mem_cons.mp hv with rfl | hv'
    · trivial
    · exact ih hv'

theorem genTerm_allHeads_openBindersT {Q : GenHead → Prop} {e body : GenTerm} {vs : List GenTerm}
    (h : openBindersT e vs = some body)
    (he : GenTerm.AllHeads Q e) (hvs : ∀ v ∈ vs, GenTerm.AllHeads Q v) :
    GenTerm.AllHeads Q body := by
  induction vs generalizing e with
  | nil => cases h; exact he
  | cons v vs ih =>
    cases e with
    | pi _ b =>
      exact ih h (genTerm_allHeads_substOne 0 he.2 (hvs v List.mem_cons_self))
        (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    | lam _ b =>
      exact ih h (genTerm_allHeads_substOne 0 he.2 (hvs v List.mem_cons_self))
        (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
    | bound _ | free _ | sort _ | const _ _ | app _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
      cases h

private def restoreRebuild (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead) (e : GenTerm) :
    Option GenTerm :=
  match e with
  | .app f a =>
    (restoreExprT P template recName f).bind fun f' =>
      (restoreExprT P template recName a).map (OpenTermH.app f')
  | .lam A b =>
    (restoreExprT P template recName A).bind fun A' =>
      (restoreExprT P template recName b).map (OpenTermH.lam A')
  | .pi A b =>
    (restoreExprT P template recName A).bind fun A' =>
      (restoreExprT P template recName b).map (OpenTermH.pi A')
  | .letE A v b =>
    (restoreExprT P template recName A).bind fun A' =>
      (restoreExprT P template recName v).bind fun v' =>
        (restoreExprT P template recName b).map (OpenTermH.letE A' v')
  | .proj n i x =>
    (restoreExprT P template recName x).map (OpenTermH.proj n i)
  | x => some x

private theorem restoreExprT_eq_const (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (e : GenTerm) (n : GenHead) (us : List ULevel) (args : List GenTerm)
    (hsp : e.spine = (.const n us, args)) :
    restoreExprT P template recName e =
      match recName n, template n with
      | some n', _ =>
        (args.attach.mapM fun a => restoreExprT P template recName a.1).map ((OpenTermH.const n' us).apps)
      | none, some t =>
        if P.length ≤ args.length then
          (args.attach.mapM fun a => restoreExprT P template recName a.1).bind fun rs =>
            (instLamsT (OpenTermH.bindRaw true P t) (rs.take P.length)).map (·.apps (rs.drop P.length))
        else none
      | none, none => restoreRebuild P template recName e := by
  cases e with
  | const n₂ us₂ =>
    simp only [OpenTermH.spine, Prod.mk.injEq, OpenTermH.const.injEq] at hsp
    obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hsp
    conv_lhs => unfold restoreExprT
    simp only [OpenTermH.spine]
    cases recName n₂ <;> cases template n₂ <;> rfl
  | app f a =>
    conv_lhs => unfold restoreExprT
    dsimp only
    split
    · rename_i n₂ us₂ args₂ hsp'
      have hpair := hsp'.symm.trans hsp
      have h1 : OpenTermH.const n₂ us₂ = .const n us := congrArg Prod.fst hpair
      injection h1 with hn hus; subst hn; subst hus
      have h2 : args₂ = args := congrArg Prod.snd hpair; subst h2
      cases recName n₂ <;> cases template n₂ <;> rfl
    · rename_i hnot
      exact absurd hsp (hnot n us args)
  | bound _ | free _ | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    simp [OpenTermH.spine] at hsp

private theorem restoreExprT_eq_other (P : List (OpenBinderH GenHead))
    (template : GenHead → Option GenTerm) (recName : GenHead → Option GenHead)
    (e : GenTerm) (hnot : ∀ n us args, e.spine ≠ (.const n us, args)) :
    restoreExprT P template recName e = restoreRebuild P template recName e := by
  cases e with
  | const n us => exact absurd rfl (hnot n us ([]))
  | app f a =>
    conv_lhs => unfold restoreExprT
    dsimp only
    split
    · rename_i n us args hsp; exact absurd hsp (hnot n us args)
    · rfl
  | bound _ | free _ | sort _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
    conv_lhs => unfold restoreExprT
    rfl

theorem restoreExprT_rename (ν : Renaming) (Q : GenHead → Prop) (P : List (OpenBinderH GenHead))
    (template₁ template₂ : GenHead → Option GenTerm)
    (recName₁ recName₂ : GenHead → Option GenHead)
    (hTpl : ∀ h, Q h → template₂ (GenHead.rename ν h) = (template₁ h).map (GenTerm.rename ν))
    (hRec : ∀ h, Q h → recName₂ (GenHead.rename ν h) = (recName₁ h).map (GenHead.rename ν))
    (e : GenTerm) (heQ : GenTerm.AllHeads Q e) :
    restoreExprT (P.map (OpenBinderG.rename ν)) template₂ recName₂ (GenTerm.rename ν e) =
      (restoreExprT P template₁ recName₁ e).map (GenTerm.rename ν) := by
  have hgo : ∀ (k : Nat) (e : GenTerm), sizeOf e ≤ k → GenTerm.AllHeads Q e →
      restoreExprT (P.map (OpenBinderG.rename ν)) template₂ recName₂ (GenTerm.rename ν e) =
        (restoreExprT P template₁ recName₁ e).map (GenTerm.rename ν) := by
    intro k
    induction k with
    | zero => intro e he _; cases e <;> simp at he
    | succ k ih =>
      intro e he hQ
      have hsub : ∀ x : GenTerm, sizeOf x < sizeOf e → GenTerm.AllHeads Q x →
          restoreExprT (P.map (OpenBinderG.rename ν)) template₂ recName₂ (GenTerm.rename ν x) =
            (restoreExprT P template₁ recName₁ x).map (GenTerm.rename ν) :=
        fun x hx hQx => ih x (by omega) hQx
      have hreb :
          restoreRebuild (P.map (OpenBinderG.rename ν)) template₂ recName₂ (GenTerm.rename ν e) =
          (restoreRebuild P template₁ recName₁ e).map (GenTerm.rename ν) := by
        unfold restoreRebuild
        cases e with
        | bound _ | free _ | sort _ | const _ _ | natLit _ | strLit _ => rfl
        | app f a =>
          have hf := hsub f (by decreasing_tactic) hQ.1
          have ha := hsub a (by decreasing_tactic) hQ.2
          rw [show GenTerm.rename ν (.app f a) = .app (GenTerm.rename ν f) (GenTerm.rename ν a) from rfl]
          dsimp only
          rw [hf, ha]
          cases restoreExprT P template₁ recName₁ f <;> cases restoreExprT P template₁ recName₁ a <;> rfl
        | lam A b =>
          have hA := hsub A (by decreasing_tactic) hQ.1
          have hb := hsub b (by decreasing_tactic) hQ.2
          rw [show GenTerm.rename ν (.lam A b) = .lam (GenTerm.rename ν A) (GenTerm.rename ν b) from rfl]
          dsimp only
          rw [hA, hb]
          cases restoreExprT P template₁ recName₁ A <;> cases restoreExprT P template₁ recName₁ b <;> rfl
        | pi A b =>
          have hA := hsub A (by decreasing_tactic) hQ.1
          have hb := hsub b (by decreasing_tactic) hQ.2
          rw [show GenTerm.rename ν (.pi A b) = .pi (GenTerm.rename ν A) (GenTerm.rename ν b) from rfl]
          dsimp only
          rw [hA, hb]
          cases restoreExprT P template₁ recName₁ A <;> cases restoreExprT P template₁ recName₁ b <;> rfl
        | letE A v b =>
          have hA := hsub A (by decreasing_tactic) hQ.1
          have hv := hsub v (by decreasing_tactic) hQ.2.1
          have hb := hsub b (by decreasing_tactic) hQ.2.2
          rw [show GenTerm.rename ν (.letE A v b) =
              .letE (GenTerm.rename ν A) (GenTerm.rename ν v) (GenTerm.rename ν b) from rfl]
          dsimp only
          rw [hA, hv, hb]
          cases restoreExprT P template₁ recName₁ A <;> cases restoreExprT P template₁ recName₁ v <;>
            cases restoreExprT P template₁ recName₁ b <;> rfl
        | proj n i x =>
          have hx := hsub x (by decreasing_tactic) hQ.2
          rw [show GenTerm.rename ν (.proj n i x) = .proj (GenHead.rename ν n) i (GenTerm.rename ν x) from rfl]
          dsimp only
          rw [hx]
          cases restoreExprT P template₁ recName₁ x <;> rfl
      have hsp0 : (GenTerm.rename ν e).spine =
          (GenTerm.rename ν e.spine.1, e.spine.2.map (GenTerm.rename ν)) :=
        openTermH_mapHead_spine (GenHead.rename ν) e
      have hQsp := genTerm_allHeads_spine hQ
      cases hspR : e.spine with
      | mk hd args₁ =>
        cases hd with
        | const n₁ us₁ =>
          rw [hspR] at hsp0 hQsp
          have hspL : (GenTerm.rename ν e).spine =
              (.const (GenHead.rename ν n₁) us₁, args₁.map (GenTerm.rename ν)) := hsp0
          rw [restoreExprT_eq_const _ _ _ _ _ _ _ hspL, restoreExprT_eq_const _ _ _ _ _ _ _ hspR]
          have hatt : ∀ (xs : List GenTerm) (f : GenTerm → Option GenTerm),
              ((xs.map (GenTerm.rename ν)).attach.mapM fun a => f a.1) =
              (xs.attach.mapM fun a => f (GenTerm.rename ν a.1)) := by
            intro xs f
            induction xs with
            | nil => rfl
            | cons x xs ihA =>
              rw [List.map_cons]
              simp only [List.attach_cons, List.mapM_cons, List.mapM_map, Function.comp_def]
              cases f (GenTerm.rename ν x) with
              | none => rfl
              | some y => simp only [Bind.bind, Option.bind, ihA]
          have hrargs :
              ((args₁.map (GenTerm.rename ν)).attach.mapM fun a =>
                restoreExprT (P.map (OpenBinderG.rename ν)) template₂ recName₂ a.1) =
              (args₁.attach.mapM fun a => restoreExprT P template₁ recName₁ a.1).map
                (List.map (GenTerm.rename ν)) := by
            rw [hatt args₁]
            have hlt : ∀ a ∈ args₁, sizeOf a < sizeOf e :=
              fun a ha => OpenTermH.spine_args_lt e a (by rw [hspR]; exact ha)
            have hQargs : ∀ a ∈ args₁, GenTerm.AllHeads Q a := hQsp.2
            clear hsp0 hspL hspR hreb hQsp hatt
            induction args₁ with
            | nil => rfl
            | cons x xs ihArgs =>
              simp only [List.attach_cons, List.mapM_cons, List.mapM_map, Function.comp_def] at ihArgs ⊢
              rw [hsub x (hlt x (List.mem_cons_self ..)) (hQargs x (List.mem_cons_self ..))]
              have htail := ihArgs (fun a ha => hlt a (List.mem_cons_of_mem _ ha))
                (fun a ha => hQargs a (List.mem_cons_of_mem _ ha))
              rw [htail]
              cases restoreExprT P template₁ recName₁ x <;>
                cases (xs.attach.mapM fun a => restoreExprT P template₁ recName₁ a.1) <;> rfl
          simp only [List.length_map]
          rw [hrargs, hRec n₁ hQsp.1, hTpl n₁ hQsp.1]
          cases recName₁ n₁ with
          | some n' =>
            simp only [Option.map_some]
            cases (args₁.attach.mapM fun a => restoreExprT P template₁ recName₁ a.1) with
            | none => rfl
            | some rs =>
              simp only [Option.map_some, GenTerm.rename, openTermH_mapHead_apps]; rfl
          | none =>
            simp only [Option.map_none]
            cases template₁ n₁ with
            | none => exact hreb
            | some t =>
              simp only [Option.map_some]
              split
              · cases (args₁.attach.mapM fun a => restoreExprT P template₁ recName₁ a.1) with
                | none => rfl
                | some rs =>
                  simp only [Option.map_some, Option.bind_some, ← List.map_take, ← List.map_drop]
                  have hbr : OpenTermH.bindRaw true (P.map (OpenBinderG.rename ν)) (GenTerm.rename ν t) =
                      GenTerm.rename ν (OpenTermH.bindRaw true P t) :=
                    (openTermH_mapHead_bindRaw (GenHead.rename ν) true P t).symm
                  rw [hbr, instLamsT_rename]
                  cases instLamsT (OpenTermH.bindRaw true P t) (rs.take P.length) with
                  | none => rfl
                  | some w =>
                    simp only [Option.map_some, GenTerm.rename, openTermH_mapHead_apps]
              · rfl
        | bound _ | free _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _
        | natLit _ | strLit _ =>
          have hnotR : ∀ n₁ us₁ args, e.spine ≠ (.const n₁ us₁, args) := by
            intro n₁ us₁ args h; rw [hspR] at h; cases h
          have hnotL : ∀ n₁ us₁ args, (GenTerm.rename ν e).spine ≠ (.const n₁ us₁, args) := by
            intro n₁ us₁ args h; rw [hsp0, hspR] at h; cases h
          rw [restoreExprT_eq_other _ _ _ _ hnotL, restoreExprT_eq_other _ _ _ _ hnotR]
          exact hreb
  exact hgo (sizeOf e) e le_rfl heQ

theorem restoreBindersT_rename (ν : Renaming) (Q : GenHead → Prop) (P : List (OpenBinderH GenHead))
    (template₁ template₂ : GenHead → Option GenTerm)
    (recName₁ recName₂ : GenHead → Option GenHead)
    (hTpl : ∀ h, Q h → template₂ (GenHead.rename ν h) = (template₁ h).map (GenTerm.rename ν))
    (hRec : ∀ h, Q h → recName₂ (GenHead.rename ν h) = (recName₁ h).map (GenHead.rename ν))
    (e : GenTerm) (heQ : GenTerm.AllHeads Q e) :
    restoreBindersT (P.map (OpenBinderG.rename ν)) template₂ recName₂ (GenTerm.rename ν e) =
      (restoreBindersT P template₁ recName₁ e).map (GenTerm.rename ν) := by
  unfold restoreBindersT
  dsimp only
  have hlam : (match GenTerm.rename ν e with | .lam _ _ => true | _ => false) =
      (match e with | .lam _ _ => true | _ => false) := by
    cases e <;> rfl
  have hvarsP : OpenTermH.vars (P.map (OpenBinderG.rename ν)) =
      (OpenTermH.vars P).map (GenTerm.rename ν) :=
    (openTermH_mapHead_vars (GenHead.rename ν) P).symm
  simp only [hvarsP, openBindersT_rename]
  cases hob : openBindersT e (OpenTermH.vars P) with
  | none => rfl
  | some body =>
    have hbQ := genTerm_allHeads_openBindersT hob heQ (genTerm_allHeads_vars P)
    simp only [Option.map_some, Option.bind_some, restoreExprT_rename ν Q P template₁ template₂ recName₁ recName₂ hTpl hRec body hbQ]
    cases restoreExprT P template₁ recName₁ body with
    | none => rfl
    | some b' =>
      simp only [Option.map_some]
      cases e <;> exact congrArg some (openTermH_mapHead_bindRaw (GenHead.rename ν) _ P b').symm

def GeneratedMemberG.rename (ν : Renaming) (m : GeneratedMemberG) : GeneratedMemberG where
  name := m.name.rename ν
  universes := m.universes
  type := GenTerm.rename ν m.type
  owner := m.owner.rename ν
  nparams := m.nparams
  nindices := m.nindices
  nmotives := m.nmotives
  nminors := m.nminors
  k := m.k
  rules := m.rules.map fun r => (r.1.rename ν, r.2.1, GenTerm.rename ν r.2.2)

theorem generatedMemberG_toMemberT?_rename (ν : Renaming) (m : GeneratedMemberG) :
    (m.rename ν).toMemberT? = m.toMemberT?.map (GeneratedMemberT.rename ν) := by
  unfold GeneratedMemberG.toMemberT? GeneratedMemberG.rename
  cases hn : m.name with
  | name nm =>
    cases ho : m.owner with
    | name ow =>
      simp only [GenHead.rename, genTerm_toTerm?_rename]
      cases GenTerm.toTerm? m.type with
      | none => rfl
      | some ty =>
        simp only [Option.map_some]
        have hrules : ∀ (rls : List (GenHead × Nat × GenTerm)),
            ((rls.map fun (r : GenHead × Nat × GenTerm) => (r.1.rename ν, r.2.1, GenTerm.rename ν r.2.2)).mapM
              fun (p : GenHead × Nat × GenTerm) => do
                let (hd, nf, rhs) := p
                let GenHead.name cn := hd | none
                let rhs' ← GenTerm.toTerm? rhs
                pure (Rule.mk cn nf rhs')) =
            (rls.mapM fun (p : GenHead × Nat × GenTerm) => do
              let (hd, nf, rhs) := p
              let GenHead.name cn := hd | none
              let rhs' ← GenTerm.toTerm? rhs
              pure (Rule.mk cn nf rhs')).map (List.map (Rule.rename ν)) := by
          intro rls
          induction rls with
          | nil => rfl
          | cons rl rls ih =>
            rcases rl with ⟨hd, nf, rhs⟩
            simp only [List.map_cons, List.mapM_cons]
            cases hd with
            | name cn =>
              rw [show GenHead.rename ν (.name cn) = .name (ν.f cn) from rfl, genTerm_toTerm?_rename]
              cases GenTerm.toTerm? rhs with
              | none => rfl
              | some rhs' =>
                simp only [Option.map_some]
                rw [ih]
                cases (rls.mapM fun (p : GenHead × Nat × GenTerm) => do
                  let (hd, nf, rhs) := p
                  let GenHead.name cn := hd | none
                  let rhs' ← GenTerm.toTerm? rhs
                  pure (Rule.mk cn nf rhs')) <;> rfl
            | privFam _ | privCtor _ _ | privRec _ => rfl
        have hrules' := hrules m.rules
        change ((m.rules.map fun (r : GenHead × Nat × GenTerm) => (r.1.rename ν, r.2.1, GenTerm.rename ν r.2.2)).mapM
              fun (p : GenHead × Nat × GenTerm) => do
                let (hd, nf, rhs) := p
                let GenHead.name cn := hd | none
                let rhs' ← GenTerm.toTerm? rhs
                pure (Rule.mk cn nf rhs')).bind _ =
            Option.map (GeneratedMemberT.rename ν)
              ((m.rules.mapM fun (p : GenHead × Nat × GenTerm) => do
                let (hd, nf, rhs) := p
                let GenHead.name cn := hd | none
                let rhs' ← GenTerm.toTerm? rhs
                pure (Rule.mk cn nf rhs')).bind _)
        rw [hrules']
        cases (m.rules.mapM fun (p : GenHead × Nat × GenTerm) => do
          let (hd, nf, rhs) := p
          let GenHead.name cn := hd | none
          let rhs' ← GenTerm.toTerm? rhs
          pure (Rule.mk cn nf rhs')) with
        | none => rfl
        | some rls => simp [GeneratedMemberT.rename]
    | privFam _ | privCtor _ _ | privRec _ => rfl
  | privFam _ | privCtor _ _ | privRec _ => rfl

theorem restoreViewsT_rename (ν : Renaming) (Q : GenHead → Prop) (registryEmpty : Bool) (P : List (OpenBinderH GenHead))
    (template₁ template₂ : GenHead → Option GenTerm)
    (recName₁ recName₂ ownerName₁ ownerName₂ ctorLabel₁ ctorLabel₂ : GenHead → Option GenHead)
    (hTpl : ∀ h, Q h → template₂ (GenHead.rename ν h) = (template₁ h).map (GenTerm.rename ν))
    (hRec : ∀ h, Q h → recName₂ (GenHead.rename ν h) = (recName₁ h).map (GenHead.rename ν))
    (hOwn : ∀ h, ownerName₂ (GenHead.rename ν h) = (ownerName₁ h).map (GenHead.rename ν))
    (hCtor : ∀ h, ctorLabel₂ (GenHead.rename ν h) = (ctorLabel₁ h).map (GenHead.rename ν))
    (G : List GeneratedMemberG)
    (hGQ : ∀ m ∈ G, Q m.name ∧ GenTerm.AllHeads Q m.type ∧ ∀ rl ∈ m.rules, GenTerm.AllHeads Q rl.2.2) :
    RestoreViewsT registryEmpty (P.map (OpenBinderG.rename ν)) template₂ recName₂ ownerName₂ ctorLabel₂
      (G.map (GeneratedMemberG.rename ν)) =
    (RestoreViewsT registryEmpty P template₁ recName₁ ownerName₁ ctorLabel₁ G).map
      (List.map (GeneratedMemberG.rename ν)) := by
  unfold RestoreViewsT
  cases registryEmpty with
  | true => rfl
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    induction G with
    | nil => rfl
    | cons m ms ih =>
      simp only [List.map_cons, List.mapM_cons]
      have ⟨hQmNm, hQmTy, hQmRls⟩ := hGQ m (List.mem_cons_self ..)
      have hty := restoreBindersT_rename ν Q P template₁ template₂ recName₁ recName₂ hTpl hRec m.type hQmTy
      have hrules :
          ((m.rules.map fun r => (r.1.rename ν, r.2.1, GenTerm.rename ν r.2.2)).mapM fun r =>
            (restoreBindersT (P.map (OpenBinderG.rename ν)) template₂ recName₂ r.2.2).map fun rhs =>
              ((ctorLabel₂ r.1).getD r.1, r.2.1, rhs)) =
          (m.rules.mapM fun r =>
            (restoreBindersT P template₁ recName₁ r.2.2).map fun rhs =>
              ((ctorLabel₁ r.1).getD r.1, r.2.1, rhs)).map
            (List.map fun r => (r.1.rename ν, r.2.1, GenTerm.rename ν r.2.2)) := by
        have hgoRls : ∀ (rls : List (GenHead × Nat × GenTerm)),
            (∀ rl ∈ rls, GenTerm.AllHeads Q rl.2.2) →
            ((rls.map fun (r : GenHead × Nat × GenTerm) => (r.1.rename ν, r.2.1, GenTerm.rename ν r.2.2)).mapM
              fun (r : GenHead × Nat × GenTerm) =>
                (restoreBindersT (P.map (OpenBinderG.rename ν)) template₂ recName₂ r.2.2).map fun rhs =>
                  ((ctorLabel₂ r.1).getD r.1, r.2.1, rhs)) =
            (rls.mapM fun (r : GenHead × Nat × GenTerm) =>
              (restoreBindersT P template₁ recName₁ r.2.2).map fun rhs =>
                ((ctorLabel₁ r.1).getD r.1, r.2.1, rhs)).map
              (List.map fun (r : GenHead × Nat × GenTerm) => (r.1.rename ν, r.2.1, GenTerm.rename ν r.2.2)) := by
          intro rls
          induction rls with
          | nil => intro _; rfl
          | cons rl rls ihr =>
            intro hRls
            have hrlTy := restoreBindersT_rename ν Q P template₁ template₂ recName₁ recName₂ hTpl hRec rl.2.2
              (hRls rl List.mem_cons_self)
            have hrlCtor := hCtor rl.1
            simp only [List.map_cons, List.mapM_cons]
            rw [hrlTy, hrlCtor]
            have hget : ((ctorLabel₁ rl.1).map (GenHead.rename ν)).getD (rl.1.rename ν) =
                ((ctorLabel₁ rl.1).getD rl.1).rename ν := by
              cases ctorLabel₁ rl.1 <;> rfl
            rw [hget]
            cases restoreBindersT P template₁ recName₁ rl.2.2 with
            | none => rfl
            | some rhs =>
              simp only [Option.map_some, Bind.bind, Option.bind_some]
              rw [ihr (fun x hx => hRls x (List.mem_cons_of_mem _ hx))]
              generalize (rls.mapM fun (r : GenHead × Nat × GenTerm) =>
                (restoreBindersT P template₁ recName₁ r.2.2).map fun rhs =>
                  ((ctorLabel₁ r.1).getD r.1, r.2.1, rhs)) = rest
              cases rest <;> rfl
        exact hgoRls m.rules hQmRls
      dsimp only [GeneratedMemberG.rename]
      rw [hty, hrules, hRec m.name hQmNm, hOwn m.owner]
      have hgetR : ((recName₁ m.name).map (GenHead.rename ν)).getD (m.name.rename ν) =
          ((recName₁ m.name).getD m.name).rename ν := by cases recName₁ m.name <;> rfl
      have hgetO : ((ownerName₁ m.owner).map (GenHead.rename ν)).getD (m.owner.rename ν) =
          ((ownerName₁ m.owner).getD m.owner).rename ν := by cases ownerName₁ m.owner <;> rfl
      rw [hgetR, hgetO]
      cases restoreBindersT P template₁ recName₁ m.type with
      | none => rfl
      | some ty =>
        simp only [Option.map_some]
        cases (m.rules.mapM fun (r : GenHead × Nat × GenTerm) =>
            (restoreBindersT P template₁ recName₁ r.2.2).map fun rhs =>
              ((ctorLabel₁ r.1).getD r.1, r.2.1, rhs)) with
        | none => rfl
        | some rules =>
          simp only [Option.map_some, Bind.bind, Option.bind_some]
          rw [ih (fun x hx => hGQ x (List.mem_cons_of_mem _ hx))]
          cases (ms.mapM fun (m : GeneratedMemberG) =>
            (restoreBindersT P template₁ recName₁ m.type).bind fun ty =>
              (m.rules.mapM fun (r : GenHead × Nat × GenTerm) =>
                (restoreBindersT P template₁ recName₁ r.2.2).map fun rhs =>
                  ((ctorLabel₁ r.1).getD r.1, r.2.1, rhs)).map fun rules =>
                (GeneratedMemberG.mk ((recName₁ m.name).getD m.name) m.universes ty
                  ((ownerName₁ m.owner).getD m.owner) m.nparams m.nindices m.nmotives m.nminors m.k rules)) <;> rfl

theorem generateViewsT_rename (ν : Renaming) {k : Nat}
    (P : List (OpenBinderH GenHead)) (sorts : Fin k → GenSortT k)
    (blockLevels recLevels : List ULevel) (recNames : List Name) (elim : ULevel) (kFlag : Bool) :
    GenerateViewsT (P.map (OpenBinderG.rename ν)) (fun j => (sorts j).rename ν)
      blockLevels recLevels recNames elim kFlag =
    (GenerateViewsT P sorts blockLevels recLevels recNames elim kFlag).map (GeneratedMemberG.rename ν) := by
  unfold GenerateViewsT
  rw [List.map_map]
  refine List.map_congr_left fun j _ => ?_
  dsimp only [Function.comp_def, GeneratedMemberG.rename, GenSortT.rename]
  have hvars : ∀ bs : List (OpenBinderH GenHead),
      OpenTermH.vars (bs.map (OpenBinderG.rename ν)) = (OpenTermH.vars bs).map (GenTerm.rename ν) :=
    fun bs => (openTermH_mapHead_vars (GenHead.rename ν) bs).symm
  have hmaj : ∀ x : Fin k,
      ((sorts x).majorId, OpenTermH.apps (.const ((sorts x).family.rename ν) blockLevels)
        (OpenTermH.vars (P.map (OpenBinderG.rename ν)) ++ OpenTermH.vars ((sorts x).indices.map (OpenBinderG.rename ν)))) =
      OpenBinderG.rename ν ((sorts x).majorId, OpenTermH.apps (.const (sorts x).family blockLevels)
        (OpenTermH.vars P ++ OpenTermH.vars (sorts x).indices)) := fun x => by
    simp only [OpenBinderG.rename, hvars, ← List.map_append]
    exact congrArg ((sorts x).majorId, ·)
      (openTermH_mapHead_apps (GenHead.rename ν) (.const (sorts x).family blockLevels) _).symm
  have hM : (List.ofFn fun j : Fin k => j).map (fun x =>
      ((sorts x).motiveId, OpenTermH.bindRaw false ((sorts x).indices.map (OpenBinderG.rename ν) ++
        [((sorts x).majorId, OpenTermH.apps (.const ((sorts x).family.rename ν) blockLevels)
          (OpenTermH.vars (P.map (OpenBinderG.rename ν)) ++ OpenTermH.vars ((sorts x).indices.map (OpenBinderG.rename ν))))])
        (.sort elim))) =
      ((List.ofFn fun j : Fin k => j).map (fun x =>
        ((sorts x).motiveId, OpenTermH.bindRaw false ((sorts x).indices ++
          [((sorts x).majorId, OpenTermH.apps (.const (sorts x).family blockLevels)
            (OpenTermH.vars P ++ OpenTermH.vars (sorts x).indices))])
          (.sort elim)))).map (OpenBinderG.rename ν) := by
    rw [List.map_map]
    refine List.map_congr_left fun x _ => ?_
    simp only [Function.comp_def, hmaj x]
    have hlist : (sorts x).indices.map (OpenBinderG.rename ν) ++
        [OpenBinderG.rename ν ((sorts x).majorId, OpenTermH.apps (.const (sorts x).family blockLevels)
          (OpenTermH.vars P ++ OpenTermH.vars (sorts x).indices))] =
        ((sorts x).indices ++ [((sorts x).majorId, OpenTermH.apps (.const (sorts x).family blockLevels)
          (OpenTermH.vars P ++ OpenTermH.vars (sorts x).indices))]).map (OpenBinderG.rename ν) := by
      simp
    dsimp only [OpenBinderG.rename]
    congr 1
    change OpenTermH.bindRaw false ((sorts x).indices.map (OpenBinderG.rename ν) ++
        [OpenBinderG.rename ν ((sorts x).majorId, OpenTermH.apps (.const (sorts x).family blockLevels)
          (OpenTermH.vars P ++ OpenTermH.vars (sorts x).indices))]) (.sort elim) = _
    rw [hlist]
    exact (openTermH_mapHead_bindRaw (GenHead.rename ν) false _ (.sort elim)).symm
  have hminor : ∀ (x : Fin k) (c : GenCtorT k),
      (c.minorId, OpenTermH.bindRaw false ((c.rename ν).fields ++ (c.rename ν).ihs.map fun h =>
        (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
          (h.indices ++ [OpenTermH.apps (.free ((c.rename ν).fields[h.field]).1) (OpenTermH.vars h.args)]))))
        (OpenTermH.apps (.free (sorts x).motiveId) ((c.rename ν).resultIndices ++
          [OpenTermH.apps (.const (c.rename ν).name blockLevels) (OpenTermH.vars (P.map (OpenBinderG.rename ν)) ++ OpenTermH.vars (c.rename ν).fields)]))) =
      OpenBinderG.rename ν (c.minorId, OpenTermH.bindRaw false (c.fields ++ c.ihs.map fun h =>
        (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
          (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))))
        (OpenTermH.apps (.free (sorts x).motiveId) (c.resultIndices ++
          [OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars P ++ OpenTermH.vars c.fields)]))) := by
    intro x c
    simp only [GenCtorT.rename, OpenBinderG.rename]
    congr 1
    have hhs : (c.ihs.map fun ih =>
        ({ field := ih.field.cast (List.length_map (OpenBinderG.rename ν)).symm, target := ih.target, args := ih.args.map (OpenBinderG.rename ν),
           indices := ih.indices.map (GenTerm.rename ν), ihId := ih.ihId } : GenIHT k _)).map
        (fun h => (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
          (h.indices ++ [OpenTermH.apps (.free ((c.fields.map (OpenBinderG.rename ν))[h.field]).1) (OpenTermH.vars h.args)])))) =
        (c.ihs.map fun h => (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
          (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)])))).map
          (OpenBinderG.rename ν) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun h _ => ?_
      simp only [Function.comp_def, OpenBinderG.rename, Fin.getElem_fin, Fin.val_cast, List.getElem_map]
      congr 1
      have hfx : OpenTermH.apps (.free (c.fields[h.field.val]).1) (OpenTermH.vars (h.args.map (OpenBinderG.rename ν))) =
          GenTerm.rename ν (OpenTermH.apps (.free (c.fields[h.field.val]).1) (OpenTermH.vars h.args)) := by
        rw [hvars]; exact (openTermH_mapHead_apps (GenHead.rename ν) (.free _) _).symm
      rw [hfx, ← List.map_singleton, ← List.map_append]
      have happ : OpenTermH.apps (.free (sorts h.target).motiveId)
          ((h.indices ++ [OpenTermH.apps (.free (c.fields[h.field.val]).1) (OpenTermH.vars h.args)]).map (GenTerm.rename ν)) =
          GenTerm.rename ν (OpenTermH.apps (.free (sorts h.target).motiveId)
            (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field.val]).1) (OpenTermH.vars h.args)])) :=
        (openTermH_mapHead_apps (GenHead.rename ν) (.free _) _).symm
      rw [happ]
      exact (openTermH_mapHead_bindRaw (GenHead.rename ν) false h.args _).symm
    rw [hhs, ← List.map_append]
    have hcv : OpenTermH.apps (.const (c.name.rename ν) blockLevels)
        (OpenTermH.vars (P.map (OpenBinderG.rename ν)) ++ OpenTermH.vars (c.fields.map (OpenBinderG.rename ν))) =
        GenTerm.rename ν (OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars P ++ OpenTermH.vars c.fields)) := by
      rw [hvars, hvars, ← List.map_append]
      exact (openTermH_mapHead_apps (GenHead.rename ν) (.const c.name blockLevels) _).symm
    rw [hcv, ← List.map_singleton, ← List.map_append]
    have htgt : OpenTermH.apps (.free (sorts x).motiveId)
        ((c.resultIndices ++ [OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars P ++ OpenTermH.vars c.fields)]).map (GenTerm.rename ν)) =
        GenTerm.rename ν (OpenTermH.apps (.free (sorts x).motiveId)
          (c.resultIndices ++ [OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars P ++ OpenTermH.vars c.fields)])) :=
      (openTermH_mapHead_apps (GenHead.rename ν) (.free _) _).symm
    rw [htgt]
    exact (openTermH_mapHead_bindRaw (GenHead.rename ν) false _ _).symm
  have hm : ((List.ofFn fun j : Fin k => j).flatMap fun x => ((sorts x).ctors.map (GenCtorT.rename ν)).map fun c =>
      (c.minorId, OpenTermH.bindRaw false (c.fields ++ c.ihs.map fun h =>
        (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
          (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))))
        (OpenTermH.apps (.free (sorts x).motiveId) (c.resultIndices ++
          [OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars (P.map (OpenBinderG.rename ν)) ++ OpenTermH.vars c.fields)])))) =
      ((List.ofFn fun j : Fin k => j).flatMap fun x => (sorts x).ctors.map fun c =>
        (c.minorId, OpenTermH.bindRaw false (c.fields ++ c.ihs.map fun h =>
          (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
            (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))))
          (OpenTermH.apps (.free (sorts x).motiveId) (c.resultIndices ++
            [OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars P ++ OpenTermH.vars c.fields)])))).map
        (OpenBinderG.rename ν) := by
    rw [List.map_flatMap]
    refine List.flatMap_congr fun x _ => ?_
    rw [List.map_map, List.map_map]
    exact List.map_congr_left fun c _ => hminor x c
  congr 1
  · rw [hM, hm, hmaj j, ← List.map_singleton,
      ← List.map_append, ← List.map_append, ← List.map_append, ← List.map_append]
    have hbody : OpenTermH.apps (.free (sorts j).motiveId)
        (OpenTermH.vars ((sorts j).indices.map (OpenBinderG.rename ν)) ++ [.free (sorts j).majorId]) =
        GenTerm.rename ν (OpenTermH.apps (.free (sorts j).motiveId)
          (OpenTermH.vars (sorts j).indices ++ [.free (sorts j).majorId])) := by
      rw [hvars]
      have hlist : (OpenTermH.vars (sorts j).indices).map (GenTerm.rename ν) ++ [(OpenTermH.free (sorts j).majorId : GenTerm)] =
          (OpenTermH.vars (sorts j).indices ++ [(OpenTermH.free (sorts j).majorId : GenTerm)]).map (GenTerm.rename ν) := by
        simp [GenTerm.rename, OpenTermH.mapHead]
      rw [hlist]
      exact (openTermH_mapHead_apps (GenHead.rename ν) (.free _) _).symm
    rw [hbody]
    exact (openTermH_mapHead_bindRaw (GenHead.rename ν) false _ _).symm
  · exact List.length_map ..
  · simp [List.length_map]
  · simp
  · rw [List.map_map, List.map_map]
    refine List.map_congr_left fun c _ => ?_
    simp only [Function.comp_def, GenCtorT.rename, List.length_map]
    congr 1; congr 1
    rw [hM, hm, ← List.map_append, ← List.map_append, ← List.map_append]
    let M₀ := (List.ofFn fun j : Fin k => j).map (fun x =>
      ((sorts x).motiveId, OpenTermH.bindRaw false ((sorts x).indices ++
        [((sorts x).majorId, OpenTermH.apps (.const (sorts x).family blockLevels)
          (OpenTermH.vars P ++ OpenTermH.vars (sorts x).indices))]) (.sort elim)))
    let m₀ := (List.ofFn fun j : Fin k => j).flatMap fun x => (sorts x).ctors.map fun c =>
      (c.minorId, OpenTermH.bindRaw false (c.fields ++ c.ihs.map fun h =>
        (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
          (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))))
        (OpenTermH.apps (.free (sorts x).motiveId) (c.resultIndices ++
          [OpenTermH.apps (.const c.name blockLevels) (OpenTermH.vars P ++ OpenTermH.vars c.fields)])))
    have hhs : (c.ihs.map fun ih =>
        ({ field := ih.field.cast (List.length_map (OpenBinderG.rename ν)).symm, target := ih.target, args := ih.args.map (OpenBinderG.rename ν),
           indices := ih.indices.map (GenTerm.rename ν), ihId := ih.ihId } : GenIHT k _)).map
        (fun h => OpenTermH.bindRaw true h.args
          (OpenTermH.apps (.const ((sorts h.target).recName.rename ν) recLevels)
            (OpenTermH.vars (((P ++ M₀) ++ m₀).map (OpenBinderG.rename ν)) ++ h.indices ++
              [OpenTermH.apps (.free ((c.fields.map (OpenBinderG.rename ν))[h.field]).1) (OpenTermH.vars h.args)]))) =
        (c.ihs.map fun h => OpenTermH.bindRaw true h.args
          (OpenTermH.apps (.const (sorts h.target).recName recLevels)
            (OpenTermH.vars ((P ++ M₀) ++ m₀) ++ h.indices ++
              [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))).map (GenTerm.rename ν) := by
      rw [List.map_map, List.map_map]
      refine List.map_congr_left fun h _ => ?_
      simp only [Function.comp_def, Fin.getElem_fin, Fin.val_cast, List.getElem_map, OpenBinderG.rename]
      rw [hvars, hvars]
      have hfx : OpenTermH.apps (.free (c.fields[h.field.val]).1) ((OpenTermH.vars h.args).map (GenTerm.rename ν)) =
          GenTerm.rename ν (OpenTermH.apps (.free (c.fields[h.field.val]).1) (OpenTermH.vars h.args)) :=
        (openTermH_mapHead_apps (GenHead.rename ν) (.free _) _).symm
      rw [hfx, ← List.map_singleton, ← List.map_append, ← List.map_append]
      have happ : OpenTermH.apps (.const (GenHead.rename ν (sorts h.target).recName) recLevels)
          ((OpenTermH.vars ((P ++ M₀) ++ m₀) ++ h.indices ++
            [OpenTermH.apps (.free (c.fields[h.field.val]).1) (OpenTermH.vars h.args)]).map (GenTerm.rename ν)) =
          GenTerm.rename ν (OpenTermH.apps (.const (sorts h.target).recName recLevels)
            (OpenTermH.vars ((P ++ M₀) ++ m₀) ++ h.indices ++
              [OpenTermH.apps (.free (c.fields[h.field.val]).1) (OpenTermH.vars h.args)])) :=
        (openTermH_mapHead_apps (GenHead.rename ν) (.const (sorts h.target).recName recLevels) _).symm
      rw [happ]
      exact (openTermH_mapHead_bindRaw (GenHead.rename ν) true h.args _).symm
    rw [hhs, hvars, ← List.map_append]
    let ihTerms : List GenTerm := c.ihs.map fun h =>
      OpenTermH.bindRaw true h.args
        (OpenTermH.apps (.const (sorts h.target).recName recLevels)
          (OpenTermH.vars ((P ++ M₀) ++ m₀) ++ h.indices ++
            [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))
    have hbody : OpenTermH.apps (.free c.minorId)
        ((OpenTermH.vars c.fields ++ ihTerms).map (GenTerm.rename ν)) =
        GenTerm.rename ν (OpenTermH.apps (.free c.minorId) (OpenTermH.vars c.fields ++ ihTerms)) :=
      (openTermH_mapHead_apps (GenHead.rename ν) (.free c.minorId) (OpenTermH.vars c.fields ++ ihTerms)).symm
    rw [hbody]
    exact (openTermH_mapHead_bindRaw (GenHead.rename ν) true (((P ++ M₀) ++ m₀) ++ c.fields) _).symm

theorem genBinderIdsG_rename (ν : Renaming) {k : Nat}
    (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k) :
    genBinderIdsG (P.map (OpenBinderG.rename ν)) (fun j => (s j).rename ν) =
      genBinderIdsG P s := by
  unfold genBinderIdsG
  simp only [List.map_map, Function.comp_def, OpenBinderG.rename]
  congr 1
  refine List.flatMap_congr fun j _ => ?_
  simp only [GenSortT.rename, List.map_map, Function.comp_def, OpenBinderG.rename, List.flatMap_map]
  congr 1
  refine List.flatMap_congr fun c _ => ?_
  simp only [GenCtorT.rename, List.map_map, Function.comp_def, OpenBinderG.rename, List.flatMap_map]
theorem genInputWFT_rename (ν : Renaming) {k : Nat}
    (P : List (OpenBinderH GenHead)) (s : Fin k → GenSortT k)
    (arity : Fin k → Nat)
    (shape : (j : Fin k) → (c : Fin (s j).ctors.length) →
      Fin ((s j).ctors[c].fields.length) → Option Nat)
    (h : GenInputWFT P s arity shape) :
    GenInputWFT (P.map (OpenBinderG.rename ν)) (fun j => (s j).rename ν) arity
      (fun j c g => shape j (c.cast (by simp [GenSortT.rename]))
        (g.cast (by
          change (((s j).ctors.map (GenCtorT.rename ν))[c.val]).fields.length = _
          simp [GenCtorT.rename]))) := by
  obtain ⟨hnd, hscP, hall⟩ := h
  have hps : (P.map (OpenBinderG.rename ν)).map Prod.fst = P.map Prod.fst := by
    simp [List.map_map, Function.comp_def, OpenBinderG.rename]
  refine ⟨by rw [genBinderIdsG_rename]; exact hnd, binderScopeG_rename ν hscP, fun j => ?_⟩
  obtain ⟨har, hscI, hctors⟩ := hall j
  refine ⟨by simpa [GenSortT.rename] using har, by rw [hps]; exact binderScopeG_rename ν hscI, fun ci => ?_⟩
  have hciLt : ci.val < (s j).ctors.length := by simpa [GenSortT.rename] using ci.isLt
  let c₀ : Fin (s j).ctors.length := ⟨ci.val, hciLt⟩
  have hgetC : ((s j).rename ν).ctors[ci] = ((s j).ctors[c₀]).rename ν := by
    change ((s j).ctors.map (GenCtorT.rename ν))[ci.val] = _
    exact List.getElem_map _
  obtain ⟨hscF, hresLen, hresSc, hihMap, hihs⟩ := hctors c₀
  have hfs : (((s j).rename ν).ctors[ci]).fields.map Prod.fst = ((s j).ctors[c₀]).fields.map Prod.fst := by
    rw [hgetC]; simp [GenCtorT.rename, List.map_map, Function.comp_def, OpenBinderG.rename]
  refine ⟨by rw [hps, hgetC]; exact binderScopeG_rename ν hscF,
    by rw [hgetC]; simpa [GenCtorT.rename] using hresLen,
    fun e he => ?_, ?_, fun ih hih => ?_⟩
  · rw [hgetC] at he
    obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
    rw [hps, hfs]
    exact scopedG_rename ν _ (hresSc e₀ he₀)
  · have hlen : (((s j).rename ν).ctors[ci]).fields.length = ((s j).ctors[c₀]).fields.length := by
      rw [hgetC]; exact List.length_map ..
    have hfr : List.finRange (((s j).rename ν).ctors[ci]).fields.length =
        (List.finRange ((s j).ctors[c₀]).fields.length).map (Fin.cast hlen.symm) := by
      refine List.ext_getElem (by simp [Fin.getElem_fin] at hlen ⊢; exact hlen) fun k hk1 hk2 => ?_
      exact Fin.ext (by simp [List.getElem_map, List.getElem_finRange])
    rw [hfr, List.filter_map]
    have hihMap' : ((((s j).rename ν).ctors[ci]).ihs.map GenIHT.field) =
        (((s j).ctors[c₀]).ihs.map GenIHT.field).map (Fin.cast hlen.symm) := by
      have h1 : (((s j).rename ν).ctors[ci]).ihs.map (fun x => x.field.val) =
          ((s j).ctors[c₀]).ihs.map (fun x => x.field.val) := by
        rw [hgetC]; simp [GenCtorT.rename, List.map_map, Function.comp_def]
      have hihLen : (((s j).rename ν).ctors[ci]).ihs.length = ((s j).ctors[c₀]).ihs.length := by
        have := congrArg List.length h1; simpa using this
      refine List.ext_getElem (by simpa using hihLen) fun k hk1 hk2 => ?_
      apply Fin.ext
      have hk1' : k < (((s j).rename ν).ctors[ci]).ihs.length := by simpa using hk1
      have hk2' : k < ((s j).ctors[c₀]).ihs.length := by simpa using hk2
      have hget1 := congrArg (fun l => l[k]?) h1
      rw [List.getElem?_map, List.getElem?_map, List.getElem?_eq_getElem hk1',
        List.getElem?_eq_getElem hk2'] at hget1
      simpa using hget1
    rw [hihMap', hihMap]
    congr 1
  · have hmem : ∃ (ih₀ : GenIHT k ((s j).ctors[c₀]).fields.length), ih₀ ∈ ((s j).ctors[c₀]).ihs ∧
        ih.field.val = ih₀.field.val ∧ ih.target = ih₀.target ∧
        ih.args = ih₀.args.map (OpenBinderG.rename ν) ∧
        ih.indices = ih₀.indices.map (GenTerm.rename ν) := by
      have h1 : ((((s j).rename ν).ctors[ci]).ihs.map fun x => (x.field.val, x.target, x.args, x.indices)) =
          (((s j).ctors[c₀]).ihs.map fun x => (x.field.val, x.target, x.args.map (OpenBinderG.rename ν), x.indices.map (GenTerm.rename ν))) := by
        rw [hgetC]; simp [GenCtorT.rename, List.map_map, Function.comp_def]
      have hin : (ih.field.val, ih.target, ih.args, ih.indices) ∈
          (((s j).ctors[c₀]).ihs.map fun x => (x.field.val, x.target, x.args.map (OpenBinderG.rename ν), x.indices.map (GenTerm.rename ν))) := by
        rw [← h1]; exact List.mem_map_of_mem hih
      obtain ⟨ih₀, hih₀, heq⟩ := List.mem_map.mp hin
      simp only [Prod.mk.injEq] at heq
      exact ⟨ih₀, hih₀, heq.1.symm, heq.2.1.symm, heq.2.2.1.symm, heq.2.2.2.symm⟩
    obtain ⟨ih₀, hih₀, hfv, htgt, hargs, hind⟩ := hmem
    obtain ⟨hsh, hscA, hindLen, hindSc⟩ := hihs ih₀ hih₀
    have hcEq : (ci.cast (by simp [GenSortT.rename])) = c₀ := Fin.ext rfl
    have hsh0 : shape j (ci.cast (by simp [GenSortT.rename]))
        (ih.field.cast (by
          change (((s j).ctors.map (GenCtorT.rename ν))[ci.val]).fields.length = _
          simp [GenCtorT.rename])) =
        some ih₀.args.length := by
      have hgen : ∀ (c₁ : Fin (s j).ctors.length) (hc1 : c₁ = c₀)
          (heqLen : (((s j).rename ν).ctors[ci]).fields.length = ((s j).ctors[c₁]).fields.length),
          shape j c₁ (ih.field.cast heqLen) = some ih₀.args.length := by
        intro c₁ hc1 heqLen
        subst hc1
        have hfeq : ih.field.cast heqLen = ih₀.field := Fin.ext (by simp [hfv])
        rw [hfeq]; exact hsh
      exact hgen _ (Fin.ext rfl) _
    have hsh' : shape j (ci.cast (by simp [GenSortT.rename]))
        (ih.field.cast (by
          change (((s j).ctors.map (GenCtorT.rename ν))[ci.val]).fields.length = _
          simp [GenCtorT.rename])) =
        some ih.args.length := by
      rw [hsh0, hargs, List.length_map]
    refine ⟨hsh', ?_, by rw [hind, htgt]; simpa using hindLen, fun e he => ?_⟩
    · rw [hps, hfs, hargs, hfv]
      exact binderScopeG_rename ν hscA
    · rw [hind] at he
      obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
      rw [hps, hfs, hargs, hfv]
      simpa [List.map_map, Function.comp_def, OpenBinderG.rename] using scopedG_rename ν _ (hindSc e₀ he₀)

theorem auxTemplate_rename (ν : Renaming) (P : List (OpenBinderH GenHead))
    (key : AuxKeyAt SessionHead Name) (n : Name) :
    auxTemplate (P.map (OpenBinderG.rename ν)) (AuxKeyAt.rename ν key) (ν.f n) =
      GenTerm.rename ν (auxTemplate P key n) := by
  unfold auxTemplate
  have hps : (P.map (OpenBinderG.rename ν)).map Prod.fst = P.map Prod.fst := by
    simp [List.map_map, Function.comp_def, OpenBinderG.rename]
  rw [hps]
  change OpenTermH.openAt (P.map Prod.fst) _ =
    OpenTermH.mapHead (GenHead.rename ν) (OpenTermH.openAt (P.map Prod.fst) _)
  rw [openTermH_mapHead_openAt (GenHead.rename ν)]
  congr 1
  change OpenTerm.toGen _ = GenTerm.rename ν (OpenTerm.toGen _)
  rw [← openTerm_toGen_rename]
  congr 1
  have hfold : ∀ (xs : List OpenTerm) (f : OpenTerm),
      (xs.map (OpenTerm.rename ν)).foldl OpenTermH.app (OpenTerm.rename ν f) =
        OpenTerm.rename ν (xs.foldl OpenTermH.app f) := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x xs ih => intro f; simp only [List.map_cons, List.foldl_cons]; exact ih (.app f x)
  have hmap : ((AuxKeyAt.rename ν key).abstractedParams.map OpenTerm.ofDExpr) =
      (key.abstractedParams.map OpenTerm.ofDExpr).map (OpenTerm.rename ν) := by
    simp [AuxKeyAt.rename, List.map_map, Function.comp_def, openTerm_ofDExpr_rename]
  rw [hmap]
  simp only [AuxKeyAt.rename]
  exact hfold (key.abstractedParams.map OpenTerm.ofDExpr) (.const (.name n) (key.rawLevels.map ULevel.ofRaw))

theorem term_hasConst_rename (ν : Renaming) {n : Name} {ls : List ULevel} :
    ∀ {t : Term}, (t.rename ν).HasConst n ls → ∃ n₀, ν.f n₀ = n ∧ t.HasConst n₀ ls := by
  intro t
  induction t with
  | const n₀ ls₀ => rintro ⟨h1, h2⟩; exact ⟨n₀, h1, rfl, h2⟩
  | app f a ihf iha =>
    rintro (hf | ha)
    · obtain ⟨n₀, hn, h0⟩ := ihf hf; exact ⟨n₀, hn, Or.inl h0⟩
    · obtain ⟨n₀, hn, h0⟩ := iha ha; exact ⟨n₀, hn, Or.inr h0⟩
  | lam t b iht ihb =>
    rintro (ht | hb)
    · obtain ⟨n₀, hn, h0⟩ := iht ht; exact ⟨n₀, hn, Or.inl h0⟩
    · obtain ⟨n₀, hn, h0⟩ := ihb hb; exact ⟨n₀, hn, Or.inr h0⟩
  | pi t b iht ihb =>
    rintro (ht | hb)
    · obtain ⟨n₀, hn, h0⟩ := iht ht; exact ⟨n₀, hn, Or.inl h0⟩
    · obtain ⟨n₀, hn, h0⟩ := ihb hb; exact ⟨n₀, hn, Or.inr h0⟩
  | letE t v b iht ihv ihb =>
    rintro (ht | hv | hb)
    · obtain ⟨n₀, hn, h0⟩ := iht ht; exact ⟨n₀, hn, Or.inl h0⟩
    · obtain ⟨n₀, hn, h0⟩ := ihv hv; exact ⟨n₀, hn, Or.inr (Or.inl h0)⟩
    · obtain ⟨n₀, hn, h0⟩ := ihb hb; exact ⟨n₀, hn, Or.inr (Or.inr h0)⟩
  | proj _ _ s ihs => exact ihs
  | bound _ | free _ | natLit _ | strLit _ | sort _ => exact False.elim

theorem installedPackageT_rename (ν : Renaming) {rs : List Row} {p totalCtors : Nat}
    {G : GeneratedPackageT} (h : InstalledPackageT rs p totalCtors G) :
    InstalledPackageT (rs.map (·.rename ν)) p totalCtors (G.map (GeneratedMemberT.rename ν)) := by
  obtain ⟨hlen, hall⟩ := h
  refine ⟨by simpa using hlen, fun j => ?_⟩
  have hjLt : j.val < G.length := by simpa using j.isLt
  have hgetG : (G.map (GeneratedMemberT.rename ν))[j] = (G[j.val]'hjLt).rename ν := by
    change (G.map (GeneratedMemberT.rename ν))[j.val] = _
    exact List.getElem_map _
  obtain ⟨r, hr, hrNm, hrPs, hrU, hrP, htyLvl, htyIn, rules, hrK, hrulesF⟩ := hall ⟨j.val, hjLt⟩
  refine ⟨r.rename ν, by simp [hr], by rw [hgetG]; simp [Row.rename, GeneratedMemberT.rename, hrNm],
    by rw [hgetG]; simp [Row.rename, GeneratedMemberT.rename, hrPs], hrU, hrP,
    by rw [hgetG]; simp only [Row.rename, GeneratedMemberT.rename]
       rw [← openTerm_rename_toOpen, ← openTerm_rename_toOpen]
       exact openTermH_lvlMapEq_mapHead _ htyLvl,
    term_levelsIn_rename ν _ htyIn, rules.map (·.rename ν),
    by rw [hgetG]; simp [Row.rename, hrK, Kind.rename, GeneratedMemberT.rename], ?_⟩
  rw [hgetG]
  dsimp only [GeneratedMemberT.rename]
  clear hr hrNm hrPs hrU hrP htyLvl htyIn hrK hlen hall hgetG
  generalize hrls : (G[j.val]'hjLt).rules = grls at hrulesF ⊢
  clear hrls
  induction hrulesF with
  | nil => exact .nil
  | cons h1 _ ih =>
    obtain ⟨hc, hnf, hrlLvl, hrlIn, hrlConst⟩ := h1
    refine .cons ⟨by simp [Rule.rename, hc], hnf, ?_, term_levelsIn_rename ν _ hrlIn, ?_⟩ ih
    · simp only [Rule.rename, ← openTerm_rename_toOpen]
      exact openTermH_lvlMapEq_mapHead _ hrlLvl
    · intro n ls hhas hmem
      obtain ⟨n₀, hn₀, hhas₀⟩ := term_hasConst_rename ν hhas
      have hmem₀ : n₀ ∈ G.map (·.name) := by
        simp only [List.mem_map] at hmem ⊢
        obtain ⟨m', ⟨m, hm, rfl⟩, hm'eq⟩ := hmem
        exact ⟨m, hm, ν.inj (hm'eq.trans hn₀.symm)⟩
      exact hrlConst n₀ ls hhas₀ hmem₀

/-! ### 9. Section 6d: `UniformOccsOK`, `GroupOrderOK`, `ZeroCheckNestedOK` -/

theorem term_rename_apps (ν : Renaming) (f : Term) (xs : List Term) :
    (Term.apps f xs).rename ν = Term.apps (f.rename ν) (xs.map (Term.rename ν)) := by
  induction xs generalizing f with
  | nil => rfl
  | cons x xs ih => exact ih (.app f x)

theorem term_uniformOccs_rename (ν : Renaming) {primaryNames ps : List Name} {np d : Nat}
    {t : Term} (h : t.UniformOccs primaryNames ps np d) :
    (t.rename ν).UniformOccs (primaryNames.map ν.f) ps np d := by
  induction h with
  | @occ d n hn =>
    rw [term_rename_apps]
    have hof : (List.ofFn fun q : Fin np => Term.bound (d + (np - 1 - q.val))).map (Term.rename ν) =
        List.ofFn fun q : Fin np => Term.bound (d + (np - 1 - q.val)) := by
      rw [List.map_ofFn]; rfl
    rw [hof]
    exact .occ (List.mem_map_of_mem hn)
  | const hn =>
    exact .const fun hmem => by
      obtain ⟨m, hm, heq⟩ := List.mem_map.mp hmem
      exact hn (ν.inj heq ▸ hm)
  | app _ _ ih1 ih2 => exact .app ih1 ih2
  | lam _ _ ih1 ih2 => exact .lam ih1 ih2
  | pi _ _ ih1 ih2 => exact .pi ih1 ih2
  | letE _ _ _ ih1 ih2 ih3 => exact .letE ih1 ih2 ih3
  | proj ho _ ih =>
    exact .proj (fun hmem => by
      obtain ⟨m, hm, heq⟩ := List.mem_map.mp hmem
      exact ho (ν.inj heq ▸ hm)) ih
  | bound => exact .bound
  | free => exact .free
  | sort => exact .sort
  | natLit hnat =>
    exact .natLit fun n hn hmem => by
      obtain ⟨m, hm, heq⟩ := List.mem_map.mp hmem
      have hfix : ν.f n = n := natLiteralNames_fixed ν n hn
      exact hnat n hn (ν.inj (heq.trans hfix.symm) ▸ hm)
  | strLit hstr =>
    exact .strLit fun n hn hmem => by
      obtain ⟨m, hm, heq⟩ := List.mem_map.mp hmem
      have hfix : ν.f n = n := stringLiteralNames_fixed ν n hn
      exact hstr n hn (ν.inj (heq.trans hfix.symm) ▸ hm)

theorem uniformOccsOK_rename (ν : Renaming) {b : BlockDecl} {syn : BlockSyn b}
    (h : UniformOccsOK b syn) :
    UniformOccsOK (b.rename ν) (syn.rename ν) := by
  intro s c
  have hsLt : s.val < b.types.length := by simpa [BlockDecl.rename] using s.isLt
  have hcLt : c.val < (b.types[s.val]'hsLt).ctors.length := by
    have hc0 := c.isLt
    change c.val < ((b.types.map (IndDecl.rename ν))[s.val]'(by simpa using hsLt)).ctors.length at hc0
    simpa [IndDecl.rename] using hc0
  have hcEq : ((b.rename ν).types[s]).ctors[c] = ((b.types[s.val]'hsLt).ctors[c.val]'hcLt).rename ν := by
    change ((b.types.map (IndDecl.rename ν))[s.val]'(by simpa using hsLt)).ctors[c.val]'(by simpa [IndDecl.rename] using hcLt) = _
    simp [IndDecl.rename]
  obtain ⟨body, hpeel, hu⟩ := h ⟨s.val, hsLt⟩ ⟨c.val, hcLt⟩
  simp only [Fin.getElem_fin] at hpeel
  refine ⟨body.rename ν, ?_, ?_⟩
  · rw [hcEq]
    simp only [BlockDecl.rename, CtorDecl.rename, Signature.rename,
      ← openTerm_rename_toOpen, openTerm_toClosedDExpr_rename]
    have hbind : ((OpenTerm.toClosedDExpr ((b.types[s.val]'hsLt).ctors[c.val]'hcLt).sig.type.toOpen).map (DExpr.rename ν)).bind
        (DExpr.peelPis b.params) =
        ((OpenTerm.toClosedDExpr ((b.types[s.val]'hsLt).ctors[c.val]'hcLt).sig.type.toOpen).bind
          (DExpr.peelPis b.params)).map (DExpr.rename ν) := by
      cases OpenTerm.toClosedDExpr ((b.types[s.val]'hsLt).ctors[c.val]'hcLt).sig.type.toOpen with
      | none => rfl
      | some d => exact dexpr_rename_peelPis ν b.params d
    rw [hbind, hpeel]
  · have hpEq : ((b.rename ν).types.map (·.sig.name)) = (b.types.map (·.sig.name)).map ν.f := by
      simp [BlockDecl.rename, IndDecl.rename, Signature.rename, List.map_map, Function.comp_def]
    rw [hpEq]
    exact term_uniformOccs_rename ν hu

def dedupList {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | a :: rest =>
    let r := dedupList rest
    if a ∈ r then r else a :: r

theorem dedupList_mem {α : Type} [DecidableEq α] :
    ∀ (l : List α) (x : α), x ∈ dedupList l ↔ x ∈ l
  | [], _ => Iff.rfl
  | a :: rest, x => by
    simp only [dedupList]
    split
    · next h =>
      rw [dedupList_mem rest x, List.mem_cons]
      exact ⟨Or.inr, fun hx => hx.elim (fun hxa => hxa ▸ (dedupList_mem rest a).mp h) id⟩
    · simp only [List.mem_cons, dedupList_mem rest x]

theorem dedupList_nodup {α : Type} [DecidableEq α] :
    ∀ (l : List α), (dedupList l).Nodup
  | [] => List.nodup_nil
  | a :: rest => by
    simp only [dedupList]
    split
    · exact dedupList_nodup rest
    · next h => exact List.nodup_cons.mpr ⟨h, dedupList_nodup rest⟩

/-- Prune a `GroupPartition` to the groups actually hit by `groupOf`, then rename along `ν`. -/
theorem groupPartition_prune_rename {rows' : List Row} {ν : Renaming} {sp : List Name}
    {before : List Entry} {d : Decl} {rs : List Row}
    (hH : ∀ r ∈ cone sp before d rs, r.rename ν ∈ rows')
    {reg : Registry} (gp : GroupPartition (logical before) reg)
    (hregS : ∀ a : Fin reg.length, reg[a].key.containerOcc ∈ coneReach sp before d rs) :
    ∃ (gp' : GroupPartition rows' (Registry.rename ν reg))
      (liftG : Fin gp'.ngroups → Fin gp.ngroups),
      Function.Injective liftG ∧
      (∀ a : Fin (Registry.rename ν reg).length,
        liftG (gp'.groupOf a) = gp.groupOf ⟨a.val, by simpa [Registry.rename] using a.isLt⟩) ∧
      (∀ g' : Fin gp'.ngroups,
        gp'.groupNested g' = gp.groupNested (liftG g') ∧
        gp'.groupSibs g' = (gp.groupSibs (liftG g')).map ν.f ∧
        gp'.groupLevels g' = gp.groupLevels (liftG g') ∧
        gp'.groupParams g' = (gp.groupParams (liftG g')).map (DExpr.rename ν) ∧
        ∃ a : Fin reg.length, gp.groupOf a = liftG g') := by
  classical
  let used : List (Fin gp.ngroups) :=
    dedupList ((List.finRange reg.length).map gp.groupOf)
  have husedNodup : used.Nodup := dedupList_nodup _
  have hmemUsed : ∀ g : Fin gp.ngroups, g ∈ used ↔ ∃ a : Fin reg.length, gp.groupOf a = g := by
    intro g
    simp only [used, dedupList_mem, List.mem_map, List.mem_finRange, true_and]
  have hidxOf : ∀ a : Fin reg.length, ∃ g' : Fin used.length, used[g'.val] = gp.groupOf a := by
    intro a
    obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp ((hmemUsed (gp.groupOf a)).mpr ⟨a, rfl⟩)
    exact ⟨⟨k, hk⟩, hget⟩
  let groupOf' : Fin (Registry.rename ν reg).length → Fin used.length := fun a =>
    (hidxOf ⟨a.val, by simpa [Registry.rename] using a.isLt⟩).choose
  have hgroupOf' : ∀ a : Fin (Registry.rename ν reg).length,
      used[(groupOf' a).val] = gp.groupOf ⟨a.val, by simpa [Registry.rename] using a.isLt⟩ := fun a =>
    (hidxOf ⟨a.val, by simpa [Registry.rename] using a.isLt⟩).choose_spec
  have hliftInj : Function.Injective (fun g' : Fin used.length => used[g'.val]) := by
    intro g₁ g₂ heq
    exact List.nodup_iff_injective_getElem.mp husedNodup heq
  have hgetR : ∀ a : Fin (Registry.rename ν reg).length,
      (Registry.rename ν reg)[a] =
        AuxEntryAt.rename ν (reg[a.val]'(by simpa [Registry.rename] using a.isLt)) := fun a => by
    change (reg.map (AuxEntryAt.rename ν))[a.val] = _
    exact List.getElem_map _
  let gp' : GroupPartition rows' (Registry.rename ν reg) :=
    { ngroups := used.length
      groupOf := groupOf'
      groupNested := fun g' => gp.groupNested used[g'.val]
      groupSibs := fun g' => (gp.groupSibs used[g'.val]).map ν.f
      groupLevels := fun g' => gp.groupLevels used[g'.val]
      groupParams := fun g' => (gp.groupParams used[g'.val]).map (DExpr.rename ν)
      entriesOK := fun a => by
        let a₀ : Fin reg.length := ⟨a.val, by simpa [Registry.rename] using a.isLt⟩
        obtain ⟨r, hr, hrNm, hrU, hrP, np, ni, cs, rec, refl, res, idx, hrK, hlv, hps⟩ := gp.entriesOK a₀
        refine ⟨r.rename ν, hosts_of_coneReach hH hr (hrNm ▸ hregS a₀),
          by rw [hgetR a]; simp [Row.rename, AuxEntryAt.rename, AuxKeyAt.rename, hrNm, a₀],
          hrU, hrP, np, ni, cs.map ν.f, rec, refl, res, idx, ?_, ?_, ?_⟩
        · simp [Row.rename, hrK, Kind.rename, hgroupOf' a, a₀]
        · rw [hgetR a]; simp only [Fin.getElem_fin] at hlv; simp [AuxEntryAt.rename, AuxKeyAt.rename, hgroupOf' a, hlv, a₀]
        · rw [hgetR a]; simp only [Fin.getElem_fin] at hps; simp [AuxEntryAt.rename, AuxKeyAt.rename, hgroupOf' a, hps, a₀]
      occ := fun a => by
        let a₀ : Fin reg.length := ⟨a.val, by simpa [Registry.rename] using a.isLt⟩
        have hocc := gp.occ a₀
        simp only [Fin.getElem_fin] at hocc
        rw [hgetR a]
        simp only [AuxEntryAt.rename, AuxKeyAt.rename, hgroupOf' a, List.getElem?_map, hocc, Option.map_some, a₀]
      whole := fun a₁ a₂ hsib hlv hps => by
        let a₁₀ : Fin reg.length := ⟨a₁.val, by simpa [Registry.rename] using a₁.isLt⟩
        let a₂₀ : Fin reg.length := ⟨a₂.val, by simpa [Registry.rename] using a₂.isLt⟩
        have hsib0 : gp.groupSibs (gp.groupOf a₁₀) = gp.groupSibs (gp.groupOf a₂₀) := by
          rw [hgroupOf' a₁, hgroupOf' a₂] at hsib
          exact List.map_injective_iff.mpr ν.inj hsib
        have hlv0 : reg[a₁₀].key.rawLevels = reg[a₂₀].key.rawLevels := by
          rw [hgetR a₁, hgetR a₂] at hlv
          simpa [AuxEntryAt.rename, AuxKeyAt.rename, a₁₀, a₂₀] using hlv
        have hps0 : reg[a₁₀].key.abstractedParams = reg[a₂₀].key.abstractedParams := by
          have hdInj : Function.Injective (DExpr.rename ν) := by
            intro x y h
            induction x generalizing y with
            | bound _ | sort _ | natLit _ | strLit _ => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact h
            | const _ _ => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨sessionHead_rename_inj ν h.1, h.2⟩
            | app _ _ ih1 ih2 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
            | lam _ _ ih1 ih2 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
            | pi _ _ ih1 ih2 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
            | letE _ _ _ ih1 ih2 ih3 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
            | proj _ _ _ ih => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨sessionHead_rename_inj ν h.1, h.2.1, ih h.2.2⟩
          rw [hgetR a₁, hgetR a₂] at hps
          simp only [AuxEntryAt.rename, AuxKeyAt.rename] at hps
          exact List.map_injective_iff.mpr hdInj hps
        have heq := gp.whole a₁₀ a₂₀ hsib0 hlv0 hps0
        exact hliftInj ((hgroupOf' a₁).trans (heq.trans (hgroupOf' a₂).symm))
      complete := fun g' s => by
        have hsLt : s.val < (gp.groupSibs used[g'.val]).length := by simpa using s.isLt
        obtain ⟨a₀, haG, haS⟩ := gp.complete used[g'.val] ⟨s.val, hsLt⟩
        let a : Fin (Registry.rename ν reg).length := ⟨a₀.val, by simp [Registry.rename]⟩
        refine ⟨a, hliftInj ((hgroupOf' a).trans haG), ?_⟩
        rw [hgetR a]
        simpa [AuxEntryAt.rename, AuxKeyAt.rename, a] using haS }
  exact ⟨gp', fun g' => used[g'.val], hliftInj, hgroupOf', fun g' =>
    ⟨rfl, rfl, rfl, rfl, (hmemUsed used[g'.val]).mp (List.getElem_mem g'.isLt)⟩⟩

theorem dexpr_rename_peeledHead (ν : Renaming) :
    ∀ e : DExpr SessionHead,
      DExpr.peeledHead (DExpr.rename ν e) = (DExpr.peeledHead e).map (SessionHead.rename ν)
  | .pi _ b => dexpr_rename_peeledHead ν b
  | .app f a => by
    rw [show DExpr.rename ν (.app f a) = .app (DExpr.rename ν f) (DExpr.rename ν a) from rfl]
    simp only [DExpr.peeledHead]
    have hsp : (DExpr.app (DExpr.rename ν f) (DExpr.rename ν a)).spine =
        (DExpr.rename ν (DExpr.app f a).spine.1, (DExpr.app f a).spine.2.map (DExpr.rename ν)) :=
      dexpr_rename_spine ν (.app f a)
    rw [hsp]
    cases (DExpr.app f a).spine.1 <;> rfl
  | .bound _ | .sort _ | .const _ _ | .lam _ _ | .letE _ _ _ | .proj _ _ _
  | .natLit _ | .strLit _ => rfl

theorem dexpr_rename_piDomainAt (ν : Renaming) :
    ∀ (e : DExpr SessionHead) (k : Nat),
      DExpr.piDomainAt (DExpr.rename ν e) k = (DExpr.piDomainAt e k).map (DExpr.rename ν)
  | .pi _ _, 0 => rfl
  | .pi _ b, k + 1 => dexpr_rename_piDomainAt ν b k
  | .bound _, _ | .sort _, _ | .const _ _, _ | .app _ _, _ | .lam _ _, _
  | .letE _ _ _, _ | .proj _ _ _, _ | .natLit _, _ | .strLit _, _ => rfl

theorem dexpr_mentions_noLit_rename (ν : Renaming) (a' : Nat) :
    ∀ e : DExpr SessionHead,
      (DExpr.rename ν e).Mentions (fun hd => hd = .priv a') (fun _ _ => False) ↔
        e.Mentions (fun hd => hd = .priv a') (fun _ _ => False)
  | .bound _ | .sort _ | .natLit _ | .strLit _ => Iff.rfl
  | .const hd _ => by cases hd <;> simp [DExpr.rename, DExpr.mapHead, DExpr.Mentions, SessionHead.rename]
  | .app f a => or_congr (dexpr_mentions_noLit_rename ν a' f) (dexpr_mentions_noLit_rename ν a' a)
  | .lam t b => or_congr (dexpr_mentions_noLit_rename ν a' t) (dexpr_mentions_noLit_rename ν a' b)
  | .pi t b => or_congr (dexpr_mentions_noLit_rename ν a' t) (dexpr_mentions_noLit_rename ν a' b)
  | .letE t v b =>
      or_congr (dexpr_mentions_noLit_rename ν a' t)
        (or_congr (dexpr_mentions_noLit_rename ν a' v) (dexpr_mentions_noLit_rename ν a' b))
  | .proj o _ s =>
      or_congr (by cases o <;> simp [SessionHead.rename]) (dexpr_mentions_noLit_rename ν a' s)

theorem dexpr_mentionsOutsidePeeledHead_rename (ν : Renaming) (m : Option SessionHead) (a' : Nat)
    (e : DExpr SessionHead) :
    DExpr.MentionsOutsidePeeledHead (m.map (SessionHead.rename ν)) (.priv a') (DExpr.rename ν e) ↔
      DExpr.MentionsOutsidePeeledHead m (.priv a') e := by
  induction e with
  | pi d b _ ihb =>
    exact or_congr (dexpr_mentions_noLit_rename ν a' d) ihb
  | bound _ | sort _ | natLit _ | strLit _ => rfl
  | const hd us =>
    simp only [DExpr.rename, DExpr.mapHead, DExpr.MentionsOutsidePeeledHead, DExpr.spine,
      List.not_mem_nil, false_and, exists_false, or_false]
    have hm : (m.map (SessionHead.rename ν) = some (SessionHead.rename ν hd)) ↔ (m = some hd) := by
      cases m with
      | none => simp
      | some x => simp [(sessionHead_rename_inj ν).eq_iff]
    by_cases h1 : m = some hd
    · simp [h1]
    · have h2 : ¬ (m.map (SessionHead.rename ν) = some (SessionHead.rename ν hd)) := fun hc => h1 (hm.mp hc)
      simp only [h1, h2, ↓reduceIte]
      cases hd <;> simp [SessionHead.rename]
  | app f a _ _ =>
    rw [show DExpr.rename ν (.app f a) = .app (DExpr.rename ν f) (DExpr.rename ν a) from rfl]
    simp only [DExpr.MentionsOutsidePeeledHead]
    have hsp : (DExpr.app (DExpr.rename ν f) (DExpr.rename ν a)).spine =
        (DExpr.rename ν (DExpr.app f a).spine.1, (DExpr.app f a).spine.2.map (DExpr.rename ν)) :=
      dexpr_rename_spine ν (.app f a)
    rw [hsp]
    refine or_congr ?_ ?_
    · cases h1 : (DExpr.app f a).spine.1 with
      | const hd us =>
        dsimp only [DExpr.rename, DExpr.mapHead]
        have hm : (m.map (SessionHead.rename ν) = some (SessionHead.rename ν hd)) ↔ (m = some hd) := by
          cases m with
          | none => simp
          | some x => simp [(sessionHead_rename_inj ν).eq_iff]
        by_cases hc1 : m = some hd
        · simp [hc1]
        · have hc2 : ¬ (m.map (SessionHead.rename ν) = some (SessionHead.rename ν hd)) := fun hc => hc1 (hm.mp hc)
          simp only [hc1, hc2, ↓reduceIte]
          cases hd <;> simp [SessionHead.rename]
      | bound _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ =>
        exact dexpr_mentions_noLit_rename ν a' _
    · simp only [List.mem_map]
      constructor
      · rintro ⟨_, ⟨x, hx, rfl⟩, hxm⟩
        exact ⟨x, hx, (dexpr_mentions_noLit_rename ν a' x).mp hxm⟩
      · rintro ⟨x, hx, hxm⟩
        exact ⟨DExpr.rename ν x, ⟨x, hx, rfl⟩, (dexpr_mentions_noLit_rename ν a' x).mpr hxm⟩
  | lam t b _ _ =>
    exact or_congr (dexpr_mentions_noLit_rename ν a' (.lam t b)) Iff.rfl
  | letE t v b _ _ _ =>
    exact or_congr (dexpr_mentions_noLit_rename ν a' (.letE t v b)) Iff.rfl
  | proj o i s _ =>
    exact or_congr (dexpr_mentions_noLit_rename ν a' (.proj o i s)) Iff.rfl

theorem groupOrderOK_hosts {rows' : List Row} {ν : Renaming} {sp : List Name}
    {before : List Entry} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hH : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows')
    (hgo : GroupOrderOK (logical before) b syn)
    (hregS : ∀ a : Fin syn.registry.length,
      syn.registry[a].key.containerOcc ∈ coneReach sp before (.inductive b.params b.types) rs) :
    GroupOrderOK rows' (b.rename ν) (syn.rename ν) := by
  obtain ⟨gp, pos, hown, hord⟩ := hgo
  obtain ⟨gp', liftG, hliftInj, hgroupOf', hprop⟩ := groupPartition_prune_rename hH gp hregS
  refine ⟨gp', fun g' => pos (liftG g'), ?_, ?_⟩
  · intro g' hnst' param' hparam'
    obtain ⟨hnstEq, hsibEq, _, hpsEq, _⟩ := hprop g'
    rw [hpsEq] at hparam'
    obtain ⟨param, hparam, rfl⟩ := List.mem_map.mp hparam'
    have h0 := hown (liftG g') (hnstEq ▸ hnst') param hparam
    rw [dexpr_rename_spine]
    cases hsp : param.spine with
    | mk hd pfx =>
      rw [hsp] at h0
      cases hd with
      | const ch us =>
        cases ch with
        | name sib =>
          dsimp only [DExpr.rename, DExpr.mapHead, SessionHead.rename]
          intro hsibMem hlenLt hpfxEq
          rw [hsibEq] at hsibMem
          obtain ⟨sib₀, hsib₀, hsibEq'⟩ := List.mem_map.mp hsibMem
          have hsibSame : sib₀ = sib := ν.inj hsibEq'
          subst hsibSame
          apply h0 hsib₀ (by simpa [hpsEq] using hlenLt)
          rw [hpsEq, List.length_map, ← List.map_take] at hpfxEq
          have hdInj : Function.Injective (DExpr.rename ν) := by
            intro x y h
            induction x generalizing y with
            | bound _ | sort _ | natLit _ | strLit _ => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact h
            | const _ _ => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨sessionHead_rename_inj ν h.1, h.2⟩
            | app _ _ ih1 ih2 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
            | lam _ _ ih1 ih2 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
            | pi _ _ ih1 ih2 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2⟩
            | letE _ _ _ ih1 ih2 ih3 => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨ih1 h.1, ih2 h.2.1, ih3 h.2.2⟩
            | proj _ _ _ ih => cases y <;> simp [DExpr.rename, DExpr.mapHead] at h ⊢; exact ⟨sessionHead_rename_inj ν h.1, h.2.1, ih h.2.2⟩
          exact List.map_injective_iff.mpr hdInj hpfxEq
        | priv _ => trivial
      | bound _ | sort _ | app _ _ | lam _ _ | pi _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => trivial
  · intro a₁ a₂ hnst1 hnst2 hne hment
    let a₁₀ : Fin syn.registry.length := ⟨a₁.val, by simpa [BlockSyn.rename, Registry.rename] using a₁.isLt⟩
    let a₂₀ : Fin syn.registry.length := ⟨a₂.val, by simpa [BlockSyn.rename, Registry.rename] using a₂.isLt⟩
    dsimp only
    rw [hgroupOf' a₁, hgroupOf' a₂]
    refine hord a₁₀ a₂₀ ?_ ?_ ?_ ?_
    · rw [← hgroupOf' a₁]; exact (hprop (gp'.groupOf a₁)).1 ▸ hnst1
    · rw [← hgroupOf' a₂]; exact (hprop (gp'.groupOf a₂)).1 ▸ hnst2
    · intro heq; apply hne; exact hliftInj ((hgroupOf' a₁).trans (heq.trans (hgroupOf' a₂).symm))
    · obtain ⟨ct', hct', hm'⟩ := hment
      simp only [BlockSyn.rename, BlockDecl.rename, List.length_map, List.getElem?_map] at hct'
      cases hget : syn.outss[b.types.length + a₁.val]? with
      | none => simp [hget] at hct'
      | some cts =>
        rw [hget] at hct'
        simp only [Option.map_some, Option.getD_some, List.mem_map] at hct'
        obtain ⟨ct, hct, rfl⟩ := hct'
        exact ⟨ct, by simp [hget, hct, a₁₀], (dexpr_mentions_noLit_rename ν a₂.val ct).mp hm'⟩

theorem zeroCheckNestedOK_hosts {rows' : List Row} {ν : Renaming} {sp : List Name}
    {before : List Entry} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (hH : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows')
    (hzero : ZeroCheckNestedOK (logical before) b syn)
    (hregS : ∀ a : Fin syn.registry.length,
      syn.registry[a].key.containerOcc ∈ coneReach sp before (.inductive b.params b.types) rs) :
    ZeroCheckNestedOK rows' (b.rename ν) (syn.rename ν) := by
  obtain ⟨gp, pos, hgroups⟩ := hzero
  obtain ⟨gp', liftG, hliftInj, hgroupOf', hprop⟩ := groupPartition_prune_rename hH gp hregS
  refine ⟨gp', fun g' => pos (liftG g'), fun ⟨hne', hres', g₀', hnstPos'⟩ g' => ?_⟩
  have hne : syn.registry ≠ [] := by
    intro hemp; apply hne'; simp [BlockSyn.rename, Registry.rename, hemp]
  have hnstPos : ∃ g, gp.groupNested g > 0 :=
    ⟨liftG g₀', (hprop g₀').1 ▸ hnstPos'⟩
  obtain ⟨hnstG, hsibG, hlvG, hpsG, aG, haG⟩ := hprop g'
  obtain ⟨tContainers, tSeeds, tOutss, tReg, tParams, tLevels, htSeedsLen, htPin, htCat, htRun,
    famAux, hfamKey, hfamOrd⟩ := hgroups ⟨hne, hres', hnstPos⟩ (liftG g')
  -- Every sibling in `gp.groupSibs (liftG g')` is in `coneReach`, and so are all names in `tSeeds`:
  obtain ⟨rG, hrG, hrGNm, _, _, _, _, _, _, _, _, _, hrGK, _, _⟩ := gp.entriesOK aG
  have hrGCl : rG.name ∈ coneReach sp before (.inductive b.params b.types) rs :=
    hrGNm ▸ hregS aG
  have hsibsCl : ∀ sib ∈ gp.groupSibs (liftG g'),
      sib ∈ coneReach sp before (.inductive b.params b.types) rs := by
    intro sib hsib
    have href : sib ∈ rG.refs := by
      simp only [Row.refs, hrGK, Kind.refs, List.mem_append]
      exact Or.inr (Or.inr (haG ▸ hsib))
    exact coneReach_refs hrG hrGCl href
  have htSeedsCl : ∀ ss ∈ tSeeds, ∀ ct ∈ ss, ∀ m ∈ ct.allNames,
      m ∈ coneReach sp before (.inductive b.params b.types) rs := by
    intro ss hss ct hct m hm
    obtain ⟨s, hsLt, rfl⟩ := List.mem_iff_getElem.mp hss
    have hsLt' : s < (gp.groupSibs (liftG g')).length := htSeedsLen ▸ hsLt
    obtain ⟨rf, hrf, hrfNm, _, _, _, ni, cs, rec, refl, res, idx, hrfK, hfor⟩ := htPin ⟨s, hsLt'⟩
    have hrfCl : rf.name ∈ coneReach sp before (.inductive b.params b.types) rs :=
      hrfNm ▸ hsibsCl _ (List.getElem_mem hsLt')
    have hforCl : ∀ {cns : List Name} {sds : List (DExpr SessionHead)},
        (∀ cn ∈ cns, cn ∈ rf.refs) →
        List.Forall₂ (fun (cn : Name) (seed : DExpr SessionHead) =>
          ∃ rc ∈ logical before, rc.name = cn ∧ rc.params = tLevels ∧
            rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
            ∃ nf, rc.kind = .ctor (gp.groupSibs (liftG g'))[s] tParams nf ∧
            (OpenTerm.toClosedDExpr rc.type.toOpen).bind (DExpr.peelPis tParams) = some seed)
          cns sds →
        ∀ sd ∈ sds, ∀ m ∈ sd.allNames,
          m ∈ coneReach sp before (.inductive b.params b.types) rs := by
      intro cns sds hsub hF
      induction hF with
      | nil => intro _ h; cases h
      | @cons cn sd cns' sds' h1 _ ih =>
        intro sd' hsd' m hm
        rcases List.mem_cons.mp hsd' with rfl | hsd''
        · obtain ⟨rc, hrc, hrcNm, _, _, _, _, _, hrcTy⟩ := h1
          have hrcCl : rc.name ∈ coneReach sp before (.inductive b.params b.types) rs :=
            coneReach_refs hrf hrfCl (hrcNm ▸ hsub cn (List.mem_cons_self ..))
          simp only [Option.bind_eq_some_iff] at hrcTy
          obtain ⟨d0, hd0, hpeel⟩ := hrcTy
          have hm0 := dexpr_peelPis_allNames hpeel m hm
          rw [openTerm_toClosedDExpr_allNames hd0, openTerm_allNames_toOpen] at hm0
          exact coneReach_refs hrc hrcCl (List.mem_append_left _ hm0)
        · exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) sd' hsd'' m hm
    exact hforCl (fun cn hcn => by
      simp only [Row.refs, hrfK, Kind.refs, List.mem_append]; exact Or.inr (Or.inl hcn)) hfor ct hct m hm
  let keepFn : Name → Bool := fun n => (coneClosed sp before (.inductive b.params b.types) rs).contains n
  let tContainers' := (tContainers.filter fun nc => keepFn nc.1).map fun (n, ci) => (ν.f n, ContainerAt.rename ν ci)
  let tSeeds' := tSeeds.map (·.map (DExpr.rename ν))
  let tOutss' := tOutss.map (·.map (DExpr.rename ν))
  let tReg' := Registry.rename ν tReg
  refine ⟨tContainers', tSeeds', tOutss', tReg', tParams, tLevels,
    by simp [tSeeds', hsibG, htSeedsLen], ?_, ?_, ?_, ?_⟩
  · intro s
    have hsLt : s.val < (gp.groupSibs (liftG g')).length := by simpa [hsibG] using s.isLt
    obtain ⟨rf, hrf, hrfNm, hrfPs, hrfU, hrfP, ni, cs, rec, refl, res, idx, hrfK, hfor⟩ := htPin ⟨s.val, hsLt⟩
    have hrfCl : rf.name ∈ coneReach sp before (.inductive b.params b.types) rs :=
      hrfNm ▸ hsibsCl _ (List.getElem_mem hsLt)
    refine ⟨rf.rename ν, hosts_of_coneReach hH hrf hrfCl,
      by simp [Row.rename, hrfNm, hsibG], hrfPs, hrfU, hrfP,
      ni, cs.map ν.f, rec, refl, res, idx,
      by simp [Row.rename, hrfK, Kind.rename, hnstG, hsibG], ?_⟩
    simp only [tSeeds', List.getElem_map]
    have hforTr : ∀ {cns : List Name} {sds : List (DExpr SessionHead)},
        (∀ cn ∈ cns, cn ∈ rf.refs) →
        List.Forall₂ (fun (cn : Name) (seed : DExpr SessionHead) =>
          ∃ rc ∈ logical before, rc.name = cn ∧ rc.params = tLevels ∧
            rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
            ∃ nf, rc.kind = .ctor (gp.groupSibs (liftG g'))[s.val] tParams nf ∧
            (OpenTerm.toClosedDExpr rc.type.toOpen).bind (DExpr.peelPis tParams) = some seed)
          cns sds →
        List.Forall₂ (fun (cn : Name) (seed : DExpr SessionHead) =>
          ∃ rc ∈ rows', rc.name = cn ∧ rc.params = tLevels ∧
            rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
            ∃ nf, rc.kind = .ctor (gp'.groupSibs g')[s] tParams nf ∧
            (OpenTerm.toClosedDExpr rc.type.toOpen).bind (DExpr.peelPis tParams) = some seed)
          (cns.map ν.f) (sds.map (DExpr.rename ν)) := by
      intro cns sds hsub hF
      induction hF with
      | nil => exact .nil
      | @cons cn sd cns' sds' h1 _ ih =>
        obtain ⟨rc, hrc, hrcNm, hrcPs, hrcU, hrcP, nf, hrcK, hrcTy⟩ := h1
        have hrcCl : rc.name ∈ coneReach sp before (.inductive b.params b.types) rs :=
          coneReach_refs hrf hrfCl (hrcNm ▸ hsub cn (List.mem_cons_self ..))
        refine .cons ⟨rc.rename ν, hosts_of_coneReach hH hrc hrcCl,
          by simp [Row.rename, hrcNm], hrcPs, hrcU, hrcP, nf,
          by simp [Row.rename, hrcK, Kind.rename, hsibG], ?_⟩ (ih fun x hx => hsub x (List.mem_cons_of_mem _ hx))
        simp only [Row.rename, ← openTerm_rename_toOpen, openTerm_toClosedDExpr_rename]
        cases htc : OpenTerm.toClosedDExpr rc.type.toOpen with
        | none => simp [htc] at hrcTy
        | some d0 =>
          simp only [htc, Option.bind_some] at hrcTy
          simp only [Option.map_some, Option.bind_some, dexpr_rename_peelPis, hrcTy, Option.map_some]
    exact hforTr (fun cn hcn => by simp only [Row.refs, hrfK, Kind.refs, List.mem_append]; exact Or.inr (Or.inl hcn)) hfor
  · rw [hsibG]
    exact containerCatalogueT_prune_rename keepFn hH htCat
      (fun n hn => mem_coneReach_of_mem_coneClosed (List.contains_iff_mem.mp hn))
      (fun r hr hrS => List.contains_iff_mem.mpr (mem_coneClosed_of_row_mem_coneReach hr hrS)) htSeedsCl
  · rw [hnstG]
    by_cases hnst0 : gp.groupNested (liftG g') = 0
    · simp only [hnst0, ↓reduceIte] at htRun ⊢
      exact ⟨by simp [tReg', Registry.rename, htRun.1], by simp [tOutss', tSeeds', htRun.2]⟩
    · simp only [hnst0, ↓reduceIte] at htRun ⊢
      rw [hsibG]
      have hkeepOfS : ∀ n ci, (n, ci) ∈ tContainers →
          n ∈ coneReach sp before (.inductive b.params b.types) rs → keepFn n = true := by
        intro n ci hmem hn
        obtain ⟨_, _, _, _, _, _, ⟨rf, hrf, hrfNm, _⟩, _⟩ := htCat.2.2.1 (n, ci) hmem
        exact List.contains_iff_mem.mpr (hrfNm ▸ mem_coneClosed_of_row_mem_coneReach hrf (hrfNm.symm ▸ hn))
      exact (replaceQueueAt_prune_rename htCat.1 hkeepOfS
        (fun n ci hmem hn => coneReach_container_entry htCat hmem hn)
        htRun (fun _ h => nomatch h) htSeedsCl).2.2
  · let famAux' : Fin tReg'.length → Fin (syn.rename ν).registry.length := fun τ =>
      ⟨(famAux ⟨τ.val, by simpa [tReg', Registry.rename] using τ.isLt⟩).val,
        by simp [BlockSyn.rename, Registry.rename]⟩
    refine ⟨famAux', ?_, ?_⟩
    · intro τ
      let τ₀ : Fin tReg.length := ⟨τ.val, by simpa [tReg', Registry.rename] using τ.isLt⟩
      have hgetTR : tReg'[τ] = AuxEntryAt.rename ν tReg[τ₀] := by
        change (tReg.map (AuxEntryAt.rename ν))[τ.val] = _; exact List.getElem_map _
      have hgetSR : (syn.rename ν).registry[famAux' τ] = AuxEntryAt.rename ν syn.registry[famAux τ₀] := by
        change (syn.registry.map (AuxEntryAt.rename ν))[(famAux τ₀).val] = _; exact List.getElem_map _
      obtain ⟨hocc, hsort, ⟨ls', hlsM, hlsEq⟩, ⟨ps', hpsM, hpsEq⟩⟩ := hfamKey τ₀
      dsimp only
      rw [hgetTR, hgetSR]
      refine ⟨by simpa [AuxEntryAt.rename, AuxKeyAt.rename] using congrArg ν.f hocc,
        by simpa [AuxEntryAt.rename, AuxKeyAt.rename] using hsort,
        ⟨ls', by simpa [AuxEntryAt.rename, AuxKeyAt.rename, hlvG] using hlsM,
          by simpa [AuxEntryAt.rename, AuxKeyAt.rename] using hlsEq⟩,
        ⟨ps'.map (DExpr.rename ν), ?_,
          by simpa [AuxEntryAt.rename, AuxKeyAt.rename] using congrArg (List.map (DExpr.rename ν)) hpsEq⟩⟩
      simp only [AuxEntryAt.rename, AuxKeyAt.rename, hlvG, hpsG, List.mapM_map, Function.comp_def]
      have hgo : ∀ (xs ys : List (DExpr SessionHead)),
          xs.mapM (fun p => (DExpr.copyLevels tLevels (gp.groupLevels (liftG g')) p).map
            (DExpr.instTerms (gp.groupParams (liftG g')) 0)) = some ys →
          xs.mapM (fun p => (DExpr.copyLevels tLevels (gp.groupLevels (liftG g')) (DExpr.rename ν p)).map
            (DExpr.instTerms ((gp.groupParams (liftG g')).map (DExpr.rename ν)) 0)) =
            some (ys.map (DExpr.rename ν)) := by
        intro xs
        induction xs with
        | nil => intro ys h; cases h; rfl
        | cons x xs ih =>
          intro ys h
          simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq,
            Option.map_eq_some_iff] at h ⊢
          obtain ⟨_, ⟨cp, hcp, rfl⟩, ys', hys', rfl⟩ := h
          refine ⟨_, ⟨DExpr.rename ν cp, by rw [dexpr_rename_copyLevels, hcp]; rfl, rfl⟩,
            ys'.map (DExpr.rename ν), ih ys' hys', ?_⟩
          simp [dexpr_rename_instTerms]
      exact hgo _ _ hpsM
    · intro mem e hmem tIdx c tCt' bCt' htCt' hbCt' k tDom' bDom' htDom' hbDom' matchedHead a' hment'
      let e₀ : Fin syn.registry.length := ⟨e.val, by simpa [BlockSyn.rename, Registry.rename] using e.isLt⟩
      have hgetE : (syn.rename ν).registry[e] = AuxEntryAt.rename ν syn.registry[e₀] := by
        change (syn.registry.map (AuxEntryAt.rename ν))[e.val] = _; exact List.getElem_map _
      let mem₀ : Fin (gp.groupSibs (liftG g')).length ⊕ Fin tReg.length :=
        match mem with
        | .inl s => .inl ⟨s.val, by simpa [hsibG] using s.isLt⟩
        | .inr τ => .inr ⟨τ.val, by simpa [tReg', Registry.rename] using τ.isLt⟩
      have hmem₀ : match mem₀ with
          | .inl s => gp.groupOf e₀ = liftG g' ∧ syn.registry[e₀].key.containerSort = s.val
          | .inr τ => e₀ = famAux τ := by
        cases mem with
        | inl s =>
          have h2 := hmem.2
          rw [hgetE] at h2
          exact ⟨(hgroupOf' e).symm.trans (congrArg liftG hmem.1),
            by simpa [AuxEntryAt.rename, AuxKeyAt.rename] using h2⟩
        | inr τ =>
          exact Fin.ext (by simpa [famAux', e₀] using congrArg Fin.val hmem)
      have htIdxEq : tIdx =
          (match mem₀ with | .inl s => s.val | .inr τ => (gp.groupSibs (liftG g')).length + τ.val) := by
        cases mem <;> simp [tIdx, mem₀, hsibG]
      rw [htIdxEq] at htCt'
      simp only [tOutss', List.getElem?_map, Option.bind_eq_some_iff, Option.map_eq_some_iff] at htCt'
      obtain ⟨_, ⟨ts, hts, rfl⟩, hgetT⟩ := htCt'
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hgetT
      obtain ⟨tCt, htCt, rfl⟩ := hgetT
      simp only [BlockSyn.rename, BlockDecl.rename, List.length_map, List.getElem?_map,
        Option.bind_eq_some_iff, Option.map_eq_some_iff] at hbCt'
      obtain ⟨_, ⟨bs, hbs, rfl⟩, hgetB⟩ := hbCt'
      simp only [List.getElem?_map, Option.map_eq_some_iff] at hgetB
      obtain ⟨bCt, hbCt, rfl⟩ := hgetB
      rw [dexpr_rename_piDomainAt] at htDom' hbDom'
      obtain ⟨tDom, htDom, rfl⟩ := Option.map_eq_some_iff.mp htDom'
      obtain ⟨bDom, hbDom, rfl⟩ := Option.map_eq_some_iff.mp hbDom'
      let a'₀ : Fin syn.registry.length := ⟨a'.val, by simpa [BlockSyn.rename, Registry.rename] using a'.isLt⟩
      dsimp only
      rw [hgroupOf' a']
      have hcall : ∀ (x : DExpr SessionHead) (h : DExpr.MentionsOutsidePeeledHead
          (match DExpr.peeledHead tDom, DExpr.peeledHead bDom with
           | some (.name sib), some (.priv x) =>
               if ∃ hx : x < syn.registry.length,
                   gp.groupOf ⟨x, hx⟩ = liftG g' ∧
                   (gp.groupSibs (liftG g'))[syn.registry[x].key.containerSort]? = some sib
               then some (SessionHead.priv x) else none
           | some (.priv τ), some (.priv x) =>
               if ∃ hτ : τ < tReg.length, (famAux ⟨τ, hτ⟩).val = x
               then some (SessionHead.priv x) else none
           | _, _ => none) (SessionHead.priv a'₀.val) bDom), pos (gp.groupOf a'₀) < pos (liftG g') := by
        intro _ hment0
        cases mem with
        | inl s =>
          dsimp only [mem₀] at hmem₀ hts
          exact hfamOrd (.inl ⟨s.val, by simpa [hsibG] using s.isLt⟩) e₀ hmem₀ c tCt bCt
            (by dsimp only; rw [hts]; exact htCt) (by simp [hbs, hbCt, e₀])
            k tDom bDom htDom hbDom a'₀ hment0
        | inr τ =>
          dsimp only [mem₀] at hmem₀ hts
          exact hfamOrd (.inr ⟨τ.val, by simpa [tReg', Registry.rename] using τ.isLt⟩) e₀ hmem₀ c tCt bCt
            (by dsimp only; rw [hts]; exact htCt) (by simp [hbs, hbCt, e₀])
            k tDom bDom htDom hbDom a'₀ hment0
      refine hcall bDom ?_
      have hmatchEq :
          (match DExpr.peeledHead (DExpr.rename ν tDom), DExpr.peeledHead (DExpr.rename ν bDom) with
           | some (.name sib), some (.priv x) =>
               if ∃ hx : x < (syn.rename ν).registry.length,
                   gp'.groupOf ⟨x, hx⟩ = g' ∧
                   (gp'.groupSibs g')[(syn.rename ν).registry[x].key.containerSort]? = some sib
               then some (SessionHead.priv x) else none
           | some (.priv τ), some (.priv x) =>
               if ∃ hτ : τ < tReg'.length, (famAux' ⟨τ, hτ⟩).val = x
               then some (SessionHead.priv x) else none
           | _, _ => none) =
          (match DExpr.peeledHead tDom, DExpr.peeledHead bDom with
           | some (.name sib), some (.priv x) =>
               if ∃ hx : x < syn.registry.length,
                   gp.groupOf ⟨x, hx⟩ = liftG g' ∧
                   (gp.groupSibs (liftG g'))[syn.registry[x].key.containerSort]? = some sib
               then some (SessionHead.priv x) else none
           | some (.priv τ), some (.priv x) =>
               if ∃ hτ : τ < tReg.length, (famAux ⟨τ, hτ⟩).val = x
               then some (SessionHead.priv x) else none
           | _, _ => none).map (SessionHead.rename ν) := by
        rw [dexpr_rename_peeledHead, dexpr_rename_peeledHead]
        cases DExpr.peeledHead tDom with
        | none => rfl
        | some ht =>
          cases DExpr.peeledHead bDom with
          | none => cases ht <;> rfl
          | some hb =>
            cases ht with
            | name sib =>
              cases hb with
              | name _ => rfl
              | priv x =>
                simp only [Option.map_some, SessionHead.rename]
                have hiff : (∃ hx : x < (syn.rename ν).registry.length,
                      gp'.groupOf ⟨x, hx⟩ = g' ∧
                      (gp'.groupSibs g')[(syn.rename ν).registry[x].key.containerSort]? = some (ν.f sib)) ↔
                    (∃ hx : x < syn.registry.length,
                      gp.groupOf ⟨x, hx⟩ = liftG g' ∧
                      (gp.groupSibs (liftG g'))[syn.registry[x].key.containerSort]? = some sib) := by
                  constructor
                  · rintro ⟨hx, hgx, hget⟩
                    have hx0 : x < syn.registry.length := by simpa [BlockSyn.rename, Registry.rename] using hx
                    refine ⟨hx0, (hgroupOf' ⟨x, hx⟩).symm.trans (congrArg liftG hgx), ?_⟩
                    simp only [hsibG, BlockSyn.rename, Registry.rename, AuxEntryAt.rename, AuxKeyAt.rename,
                      List.getElem_map, List.getElem?_map, Option.map_eq_some_iff] at hget
                    obtain ⟨s0, hs0, hseq⟩ := hget
                    rwa [ν.inj hseq] at hs0
                  · rintro ⟨hx0, hgx, hget⟩
                    have hx : x < (syn.rename ν).registry.length := by simpa [BlockSyn.rename, Registry.rename] using hx0
                    refine ⟨hx, hliftInj ((hgroupOf' ⟨x, hx⟩).trans hgx), ?_⟩
                    simp [hsibG, BlockSyn.rename, Registry.rename, AuxEntryAt.rename, AuxKeyAt.rename, hget]
                by_cases hcond : ∃ hx : x < syn.registry.length,
                    gp.groupOf ⟨x, hx⟩ = liftG g' ∧
                    (gp.groupSibs (liftG g'))[syn.registry[x].key.containerSort]? = some sib
                · simp [hcond, hiff.mpr hcond, SessionHead.rename]
                · simp [hcond, show ¬ _ from fun hc => hcond (hiff.mp hc)]
            | priv τ =>
              cases hb with
              | name _ => rfl
              | priv x =>
                simp only [Option.map_some, SessionHead.rename]
                have hiff : (∃ hτ : τ < tReg'.length, (famAux' ⟨τ, hτ⟩).val = x) ↔
                    (∃ hτ : τ < tReg.length, (famAux ⟨τ, hτ⟩).val = x) := by
                  simp [tReg', Registry.rename, famAux']
                by_cases hcond : ∃ hτ : τ < tReg.length, (famAux ⟨τ, hτ⟩).val = x
                · simp [hcond, hiff.mpr hcond, SessionHead.rename]
                · simp [hcond, show ¬ _ from fun hc => hcond (hiff.mp hc)]
      change DExpr.MentionsOutsidePeeledHead
        (match DExpr.peeledHead (DExpr.rename ν tDom), DExpr.peeledHead (DExpr.rename ν bDom) with
         | some (.name sib), some (.priv x) =>
             if ∃ hx : x < (syn.rename ν).registry.length,
                 gp'.groupOf ⟨x, hx⟩ = g' ∧
                 (gp'.groupSibs g')[(syn.rename ν).registry[x].key.containerSort]? = some sib
             then some (SessionHead.priv x) else none
         | some (.priv τ), some (.priv x) =>
             if ∃ hτ : τ < tReg'.length, (famAux' ⟨τ, hτ⟩).val = x
             then some (SessionHead.priv x) else none
         | _, _ => none) (SessionHead.priv a'.val) (DExpr.rename ν bDom) at hment'
      rw [hmatchEq] at hment'
      exact (dexpr_mentionsOutsidePeeledHead_rename ν _ a'.val bDom).mp hment'

/-! ### 10. Section 6e: `blockLayoutPos_hosts` -/

private theorem blockLayoutPos_hosts_walk_ret {rows' : List Row} {ν : Renaming} {sp : List Name}
    {before : List Entry} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (keepFn : Name → Bool)
    (hlay : BlockLayoutPos (logical before) b syn rs)
    (hH : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows')
    (hkeepU : ∀ n ∈ syn.unaryGadgets, n ∈ coneReach sp before (.inductive b.params b.types) rs → keepFn n = true)
    (hkeepB : ∀ n ∈ syn.binaryGadgets, n ∈ coneReach sp before (.inductive b.params b.types) rs → keepFn n = true)
    (hfieldsCl : ∀ j c, ∀ f ∈ syn.fields j c, ∀ m ∈ f.2.allNames,
      m ∈ coneReach sp before (.inductive b.params b.types) rs) :
    let syn' := (syn.keep keepFn).rename ν
    (∀ (j : Fin (memberCountT (b.rename ν) syn'.registry))
       (c : Fin (ctorsOfT syn'.outss j.val))
       (g : Fin (syn'.fields j c).length),
      FieldWalkAtT rows' syn'.unaryGadgets syn'.binaryGadgets (b.rename ν) syn'.registry
        (syn'.universes.map ULevel.param) syn'.P syn'.arity
        (((syn'.fields j c).take g.val).map Prod.fst)
        (recIdsBeforeT (syn'.fields j c) (syn'.exits j c) g.val)
        ((syn'.fields j c)[g]).2 (syn'.args j c g) (syn'.tails j c g) (syn'.exits j c g)) ∧
    (∀ (j : Fin (memberCountT (b.rename ν) syn'.registry))
       (c : Fin (ctorsOfT syn'.outss j.val)),
      ∃ hd idx,
        memberHeadT (b.rename ν) syn'.registry j.val = some hd ∧
        (syn'.ret j c).spine =
          (.const hd (syn'.universes.map ULevel.param), OpenTermH.vars syn'.P ++ idx) ∧
        idx.length = syn'.arity j.val ∧
        ∀ x ∈ idx,
          OpenTerm.mentions
            (((b.rename ν).types.map fun t => SessionHead.name t.sig.name) ++
              List.ofFn fun a : Fin syn'.registry.length => SessionHead.priv a.val) x = false ∧
          ∀ y ∈ recIdsBeforeT (syn'.fields j c) (syn'.exits j c) (syn'.fields j c).length,
            x.freeIn y = false) := by
  intro syn'
  have hwalk := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hret := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hm : memberCountT (b.rename ν) syn'.registry = memberCountT b syn.registry := by
    simp [syn', BlockSyn.rename, BlockSyn.keep, memberCountT, BlockDecl.rename, Registry.rename]
  have hc : ∀ j, ctorsOfT syn'.outss j = ctorsOfT syn.outss j :=
    ctorsOfT_map syn.outss (DExpr.rename ν)
  have hactEq : (((b.rename ν).types.map fun t => SessionHead.name t.sig.name) ++
      List.ofFn fun a : Fin syn'.registry.length => SessionHead.priv a.val) =
      ((b.types.map fun t => SessionHead.name t.sig.name) ++
        List.ofFn fun a : Fin syn.registry.length => SessionHead.priv a.val).map (SessionHead.rename ν) := by
    simp only [List.map_append, List.map_map, BlockDecl.rename, IndDecl.rename, Signature.rename,
      List.map_ofFn, syn', BlockSyn.rename, BlockSyn.keep, Registry.rename]
    congr 1; refine List.ext_getElem (by simp) fun i _ _ => by simp [SessionHead.rename]
  have hrecIdsEq : ∀ (j : Fin (memberCountT (b.rename ν) syn'.registry))
      (c : Fin (ctorsOfT syn'.outss j.val)) (k : Nat),
      recIdsBeforeT (syn'.fields j c) (syn'.exits j c) k =
        recIdsBeforeT (syn.fields (j.cast hm) (c.cast (hc j.val)))
          (syn.exits (j.cast hm) (c.cast (hc j.val))) k := by
    intro j c k
    unfold recIdsBeforeT
    have hlenF : (syn'.fields j c).length = (syn.fields (j.cast hm) (c.cast (hc j.val))).length :=
      List.length_map _
    have hfr : List.finRange (syn'.fields j c).length =
        (List.finRange (syn.fields (j.cast hm) (c.cast (hc j.val))).length).map (Fin.cast hlenF.symm) := by
      refine List.ext_getElem (by simp [hlenF]) fun i _ _ => by simp
    rw [hfr, List.filterMap_map]
    refine List.filterMap_congr fun i _ => ?_
    simp only [Function.comp_def, Fin.val_cast]
    split
    · simp only [syn', BlockSyn.rename, BlockSyn.keep, OpenBinderT.rename, Fin.getElem_fin,
        Fin.val_cast, List.getElem_map]
      have hcastEq : ∀ (j' : Fin (memberCountT b syn.registry))
          (c' : Fin (ctorsOfT syn.outss j'.val))
          (i' : Fin (syn.fields j' c').length),
          j'.val = j.val → c'.val = c.val → i'.val = i.val →
          syn.exits j' c' i' = syn.exits (j.cast hm) (c.cast (hc j.val)) i := by
        intro j' c' i' hj hc' hi'
        have hjE : j' = j.cast hm := Fin.ext hj
        subst hjE
        have hcE : c' = c.cast (hc j.val) := Fin.ext hc'
        subst hcE
        exact congrArg (syn.exits _ _) (Fin.ext hi')
      have hsub : ∀ (j' : Fin (memberCountT b syn.registry))
          (c' : Fin (ctorsOfT syn.outss j'.val))
          (k : Nat) (hk : k < (syn.fields j' c').length),
          j'.val = j.val → c'.val = c.val → k = i.val →
          (syn.fields j' c')[k].1 = (syn.fields (j.cast hm) (c.cast (hc j.val)))[i.val].1 := by
        intro j' c' k hk hj hc' hkEq
        have hjE : j' = j.cast hm := Fin.ext hj
        subst hjE
        have hcE : c' = c.cast (hc j.val) := Fin.ext hc'
        subst hcE
        subst hkEq
        rfl
      conv_lhs => rw [hcastEq]; any_goals rfl
      conv_rhs => rw [hcastEq]; any_goals rfl
      conv_lhs => rw [hsub]; any_goals rfl
      cases syn.exits (j.cast hm) (c.cast (hc j.val)) i with
      | ordinary => rfl
      | recursive t idx => cases t <;> rfl
    · rfl
  constructor
  · intro j c g
    let j₀ : Fin (memberCountT b syn.registry) := j.cast hm
    let c₀ : Fin (ctorsOfT syn.outss j₀.val) := c.cast (hc j.val)
    have hlenF : (syn'.fields j c).length = (syn.fields j₀ c₀).length := List.length_map _
    let g₀ : Fin (syn.fields j₀ c₀).length := g.cast hlenF
    obtain ⟨hfw, hexit, hnd, hsc⟩ := hwalk j₀ c₀ g₀
    have hAv : ∀ x,
        OpenTerm.mentions (b.types.map (fun t => SessionHead.name t.sig.name) ++
          List.ofFn fun a : Fin syn.registry.length => SessionHead.priv a.val) x = false →
        OpenTerm.mentions ((b.rename ν).types.map (fun t => SessionHead.name t.sig.name) ++
          List.ofFn fun a : Fin syn'.registry.length => SessionHead.priv a.val) (OpenTerm.rename ν x) = false := by
      intro x hx; rw [hactEq, openTerm_mentions_rename]; exact hx
    have hIn : ∀ x, (∀ y ∈ recIdsBeforeT (syn.fields j₀ c₀) (syn.exits j₀ c₀) g₀.val, x.freeIn y = false) →
        ∀ y ∈ recIdsBeforeT (syn'.fields j c) (syn'.exits j c) g.val, (OpenTerm.rename ν x).freeIn y = false := by
      intro x hx y hy
      rw [hrecIdsEq j c g.val] at hy
      rw [OpenTerm.rename, openTermH_freeIn_mapHead]
      exact hx y hy
    have hcastFd : ∀ (j' : Fin (memberCountT b syn.registry)) (c' : Fin (ctorsOfT syn.outss j'.val)),
        j'.val = j₀.val → c'.val = c₀.val → syn.fields j' c' = syn.fields j₀ c₀ := by
      intro j' c' hj' hc'; have := Fin.ext hj'; subst this; exact congrArg (syn.fields j₀) (Fin.ext hc')
    have hcastEx : ∀ (j' : Fin (memberCountT b syn.registry)) (c' : Fin (ctorsOfT syn.outss j'.val))
        (g' : Fin (syn.fields j' c').length),
        j'.val = j₀.val → c'.val = c₀.val → g'.val = g₀.val →
        syn.exits j' c' g' = syn.exits j₀ c₀ g₀ := by
      intro j' c' g' hj' hc' hg'
      have := Fin.ext hj'; subst this; have := Fin.ext hc'; subst this
      exact congrArg (syn.exits j₀ c₀) (Fin.ext hg')
    have hcastArg : ∀ (j' : Fin (memberCountT b syn.registry)) (c' : Fin (ctorsOfT syn.outss j'.val))
        (g' : Fin (syn.fields j' c').length),
        j'.val = j₀.val → c'.val = c₀.val → g'.val = g₀.val →
        syn.args j' c' g' = syn.args j₀ c₀ g₀ := by
      intro j' c' g' hj' hc' hg'
      have := Fin.ext hj'; subst this; have := Fin.ext hc'; subst this
      exact congrArg (syn.args j₀ c₀) (Fin.ext hg')
    have hcastTl : ∀ (j' : Fin (memberCountT b syn.registry)) (c' : Fin (ctorsOfT syn.outss j'.val))
        (g' : Fin (syn.fields j' c').length),
        j'.val = j₀.val → c'.val = c₀.val → g'.val = g₀.val →
        syn.tails j' c' g' = syn.tails j₀ c₀ g₀ := by
      intro j' c' g' hj' hc' hg'
      have := Fin.ext hj'; subst this; have := Fin.ext hc'; subst this
      exact congrArg (syn.tails j₀ c₀) (Fin.ext hg')
    have hfdEq : syn'.fields j c = (syn.fields j₀ c₀).map (OpenBinderT.rename ν) :=
      congrArg (List.map (OpenBinderT.rename ν)) (hcastFd _ _ rfl rfl)
    have hargEq : syn'.args j c g = (syn.args j₀ c₀ g₀).map (OpenBinderT.rename ν) :=
      congrArg (List.map (OpenBinderT.rename ν)) (hcastArg _ _ _ rfl rfl rfl)
    have htlEq : syn'.tails j c g = OpenTerm.rename ν (syn.tails j₀ c₀ g₀) :=
      congrArg (OpenTerm.rename ν) (hcastTl _ _ _ rfl rfl rfl)
    have hgetF : (syn'.fields j c)[g] = OpenBinderT.rename ν (syn.fields j₀ c₀)[g₀] := by
      simp only [Fin.getElem_fin]
      have h1 : ∀ (l : List OpenBinderT) (hl : g.val < l.length),
          l = (syn.fields j₀ c₀).map (OpenBinderT.rename ν) →
          l[g.val]'hl = OpenBinderT.rename ν (syn.fields j₀ c₀)[g₀] := by
        rintro _ hl rfl; exact List.getElem_map _
      exact h1 _ g.isLt hfdEq
    have htakeEq : (syn'.fields j c).take g.val = ((syn.fields j₀ c₀).take g₀.val).map (OpenBinderT.rename ν) :=
      (congrArg (List.take g.val) hfdEq).trans List.map_take.symm
    refine ⟨?_, ?_, ?_, ?_⟩
    · have hstep := (fieldWalkT_prune_rename hH hkeepU hkeepB
        (Avoid' := fun x => OpenTerm.mentions ((b.rename ν).types.map (fun t => SessionHead.name t.sig.name) ++
          List.ofFn fun a : Fin syn'.registry.length => SessionHead.priv a.val) x = false)
        (Indep' := fun x => ∀ y ∈ recIdsBeforeT (syn'.fields j c) (syn'.exits j c) g.val, x.freeIn y = false)
        hAv hIn hfw (hfieldsCl j₀ c₀ _ (List.getElem_mem g₀.isLt))).2.2
      rw [hgetF, hargEq, htlEq]
      exact hstep
    · change ExitAtT (b.rename ν) syn'.registry (syn.universes.map ULevel.param) syn'.P syn'.arity
        (fun x => OpenTerm.mentions ((b.rename ν).types.map (fun t => SessionHead.name t.sig.name) ++
            List.ofFn fun a : Fin syn'.registry.length => SessionHead.priv a.val) x = false ∧
          ∀ y ∈ recIdsBeforeT (syn'.fields j c) (syn'.exits j c) g.val, x.freeIn y = false)
        (syn'.exits j c g) (syn'.tails j c g)
      rw [htlEq]
      let liftEx : FieldExitT b.types.length syn.registry.length → FieldExitT (b.rename ν).types.length syn'.registry.length :=
        fun ex => match ex.rename ν with
          | FieldExitT.ordinary => FieldExitT.ordinary
          | FieldExitT.recursive (.inl s) idx => FieldExitT.recursive (.inl (s.cast (by simp [BlockDecl.rename]))) idx
          | FieldExitT.recursive (.inr a) idx => FieldExitT.recursive (.inr (a.cast (by simp [syn', BlockSyn.rename, BlockSyn.keep, Registry.rename]))) idx
      have hexEq : syn'.exits j c g = liftEx (syn.exits j₀ c₀ g₀) := by
        dsimp only [syn', BlockSyn.rename, BlockSyn.keep, liftEx]
        split <;> (rename_i heq; rw [hcastEx] at heq <;> first | rw [heq] | rfl)
      rw [hexEq]
      dsimp only [liftEx]
      cases hEx : syn.exits j₀ c₀ g₀ with
      | ordinary =>
        rw [hEx] at hexit
        exact ⟨hAv _ hexit.1, hIn _ hexit.2⟩
      | recursive t indices =>
        rw [hEx] at hexit
        obtain ⟨hd, hhd, hsp, hlen, hallC⟩ := hexit
        cases t with
        | inl s =>
          refine ⟨SessionHead.rename ν hd, ?_, ?_, by simpa [syn', BlockSyn.rename, BlockSyn.keep] using hlen, fun x hx => ?_⟩
          · dsimp only [memberHeadT] at hhd ⊢
            simp only [Fin.val_cast]
            simp only [BlockDecl.rename, IndDecl.rename, Signature.rename,
              List.length_map, List.getElem_map,
              s.isLt, ↓reduceDIte, Option.some.injEq] at hhd ⊢
            subst hhd; rfl
          · rw [OpenTerm.rename, openTermH_mapHead_spine, hsp]
            simp only [OpenTermH.mapHead, List.map_append, openTermH_mapHead_vars]
            rfl
          · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
            exact ⟨hAv x₀ (hallC x₀ hx₀).1, hIn x₀ (hallC x₀ hx₀).2⟩
        | inr a =>
          refine ⟨SessionHead.rename ν hd, ?_, ?_,
            by dsimp only; rw [Fin.val_cast]; simpa [syn', BlockSyn.rename, BlockSyn.keep, BlockDecl.rename] using hlen,
            fun x hx => ?_⟩
          · dsimp only [memberHeadT] at hhd ⊢
            simp only [Fin.val_cast]
            have hnot : ¬ b.types.length + a.val < b.types.length := by omega
            simp only [BlockDecl.rename, syn', BlockSyn.rename, BlockSyn.keep,
              Registry.rename, List.length_map, hnot, Nat.add_sub_cancel_left,
              a.isLt, ↓reduceDIte, ↓reduceIte, Option.some.injEq] at hhd ⊢
            subst hhd; rfl
          · rw [OpenTerm.rename, openTermH_mapHead_spine, hsp]
            simp only [OpenTermH.mapHead, List.map_append, openTermH_mapHead_vars]
            rfl
          · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
            exact ⟨hAv x₀ (hallC x₀ hx₀).1, hIn x₀ (hallC x₀ hx₀).2⟩
    · rw [htakeEq, hargEq]
      simpa [syn', BlockSyn.rename, BlockSyn.keep, List.map_map, Function.comp_def,
        OpenBinderT.rename, g₀] using hnd
    · have hxsEq : (syn'.P.map Prod.fst ++ ((syn'.fields j c).take g.val).map Prod.fst) =
          (syn.P.map Prod.fst ++ ((syn.fields j₀ c₀).take g₀.val).map Prod.fst) := by
        rw [htakeEq]
        simp [syn', BlockSyn.rename, BlockSyn.keep, List.map_map, Function.comp_def,
          OpenBinderT.rename, g₀]
      rw [hxsEq, hargEq]
      exact binderScopeT_rename ν hsc
  · intro j c
    let j₀ : Fin (memberCountT b syn.registry) := j.cast hm
    let c₀ : Fin (ctorsOfT syn.outss j₀.val) := c.cast (hc j.val)
    obtain ⟨hd, idx, hhd, hsp, hlen, hclean⟩ := hret j₀ c₀
    refine ⟨SessionHead.rename ν hd, idx.map (OpenTerm.rename ν), ?_, ?_,
      by change (idx.map _).length = syn.arity j.val; simpa [j₀] using hlen, fun x hx => ?_⟩
    · have hjv : j₀.val = j.val := rfl
      rw [hjv] at hhd
      simp only [memberHeadT, BlockDecl.rename, IndDecl.rename, Signature.rename,
        syn', BlockSyn.rename, BlockSyn.keep, Registry.rename, List.length_map, List.getElem_map] at hhd ⊢
      split at hhd
      · simp only [Option.some.injEq] at hhd; subst hhd; simp [*, SessionHead.rename]
      · split at hhd
        · simp only [Option.some.injEq] at hhd; subst hhd; simp [*, SessionHead.rename]
        · cases hhd
    · change (OpenTerm.rename ν (syn.ret j₀ c₀)).spine = _
      rw [OpenTerm.rename, openTermH_mapHead_spine, hsp]
      simp only [OpenTermH.mapHead, List.map_append, openTermH_mapHead_vars]
      rfl
    · obtain ⟨x₀, hx₀, rfl⟩ := List.mem_map.mp hx
      refine ⟨by rw [hactEq, openTerm_mentions_rename]; exact (hclean x₀ hx₀).1, fun y hy => ?_⟩
      have hlenF : (syn'.fields j c).length = (syn.fields j₀ c₀).length := List.length_map _
      rw [hlenF, hrecIdsEq j c (syn.fields j₀ c₀).length] at hy
      rw [OpenTerm.rename, openTermH_freeIn_mapHead]
      exact (hclean x₀ hx₀).2 y hy

private def openTermPiDepth : OpenTerm → Nat
  | .pi _ b => openTermPiDepth b + 1
  | _ => 0

private theorem blockLayoutPos_hosts_genInputWF {ν : Renaming} {b : BlockDecl} {syn : BlockSyn b}
    (keepFn : Name → Bool)
    (hgenInput : GenInputWFT syn.genP syn.genSorts (fun j => syn.arity j.val) (fun j c g =>
      if hc : c.val < ctorsOfT syn.outss j.val then
        if hg : g.val < (syn.fields j ⟨c.val, hc⟩).length then
          match syn.exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
          | .recursive _ _ => some (syn.args j ⟨c.val, hc⟩ ⟨g.val, hg⟩).length
          | .ordinary => none
        else none
      else none))
    (sh' : (j : Fin (memberCountT (b.rename ν) ((syn.keep keepFn).rename ν).registry)) →
      (c : Fin (((syn.keep keepFn).rename ν).genSorts j).ctors.length) →
      Fin ((((syn.keep keepFn).rename ν).genSorts j).ctors[c]).fields.length → Option Nat)
    (hsh' : ∀ j c g,
      sh' j c g =
        if hc : c.val < ctorsOfT ((syn.keep keepFn).rename ν).outss j.val then
          if hg : g.val < (((syn.keep keepFn).rename ν).fields j ⟨c.val, hc⟩).length then
            match ((syn.keep keepFn).rename ν).exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
            | .recursive _ _ => some (((syn.keep keepFn).rename ν).args j ⟨c.val, hc⟩ ⟨g.val, hg⟩).length
            | .ordinary => none
          else none
        else none) :
    let syn' := (syn.keep keepFn).rename ν
    GenInputWFT syn'.genP syn'.genSorts (fun j => syn'.arity j.val) sh' := by
  intro syn'
  have hgi := genInputWFT_rename ν syn.genP syn.genSorts (fun j => syn.arity j.val) _ hgenInput
  have hm : memberCountT (b.rename ν) syn'.registry = memberCountT b syn.registry := by
    simp [memberCountT, BlockDecl.rename, syn', BlockSyn.rename, BlockSyn.keep, Registry.rename]
  have hgenCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
      (P : List (OpenBinderH GenHead)) (s : Fin k₁ → GenSortT k₁)
      (ar : Fin k₁ → Nat)
      (sh : (j : Fin k₁) → (c : Fin (s j).ctors.length) → Fin ((s j).ctors[c].fields.length) → Option Nat),
      GenInputWFT P s ar sh →
      GenInputWFT P
        (fun j : Fin k₂ =>
          let gs := s (j.cast hk.symm)
          { gs with ctors := gs.ctors.map fun gc =>
              { gc with ihs := gc.ihs.map fun ih => { ih with target := ih.target.cast hk } } })
        (fun j => ar (j.cast hk.symm))
        (fun j c g => sh (j.cast hk.symm) (c.cast (by simp)) (g.cast (by simp))) := by
    intro k₁ k₂ hk; subst hk; intro P s ar sh h
    have hmapIh : ∀ {m : Nat} (l : List (GenIHT k₁ m)),
        l.map (fun ih => { ih with target := ih.target }) = l := by
      intro m l; induction l with | nil => rfl | cons x xs ih => cases x; simp [ih]
    have hmapCtor : ∀ (l : List (GenCtorT k₁)),
        l.map (fun gc => { gc with ihs := gc.ihs.map fun ih => { ih with target := ih.target } }) = l := by
      intro l; induction l with
      | nil => rfl
      | cons x xs ih =>
        rw [List.map_cons, ih]
        cases x; simp only [hmapIh]
    have hgoal : ∀ (s' : Fin k₁ → GenSortT k₁) (hs : s' = s)
        (sh' : (j : Fin k₁) → (c : Fin (s' j).ctors.length) → Fin ((s' j).ctors[c]).fields.length → Option Nat),
        (∀ j c g, sh' j c g = sh j (c.cast (by rw [hs])) (g.cast (by subst hs; rfl))) →
        GenInputWFT P s' ar sh' := by
      intro s' hs; subst hs; intro sh' hsh
      have heqSh : sh' = sh := by funext j c g; exact hsh j c g
      rw [heqSh]; exact h
    refine hgoal _ ?_ _ fun j c g => rfl
    funext j; simp only [Fin.cast_refl, id_eq, hmapCtor]
  have h1 := hgenCast hm.symm (syn.genP.map (OpenBinderG.rename ν)) (fun j => (syn.genSorts j).rename ν)
    (fun j => syn.arity j.val) _ hgi
  have hshCongr : ∀ {sh₁ sh₂ : (j : Fin (memberCountT (b.rename ν) syn'.registry)) →
        (c : Fin (syn'.genSorts j).ctors.length) → Fin ((syn'.genSorts j).ctors[c]).fields.length → Option Nat},
      (∀ j c g, sh₁ j c g = sh₂ j c g) →
      GenInputWFT syn'.genP syn'.genSorts (fun j => syn'.arity j.val) sh₂ →
      GenInputWFT syn'.genP syn'.genSorts (fun j => syn'.arity j.val) sh₁ := by
    intro sh₁ sh₂ hEq h
    have : sh₁ = sh₂ := funext fun j => funext fun c => funext fun g => hEq j c g
    exact this ▸ h
  refine hshCongr (fun j c g => ?_) h1
  rw [hsh' j c g]
  dsimp only [Fin.cast]
  let j₀ : Fin (memberCountT b syn.registry) := ⟨j.val, hm ▸ j.isLt⟩
  have hctEq : ctorsOfT syn'.outss j.val = ctorsOfT syn.outss j₀.val :=
    ctorsOfT_map syn.outss (DExpr.rename ν) j.val
  by_cases hc : c.val < ctorsOfT syn.outss j₀.val
  · have hc' : c.val < ctorsOfT syn'.outss j.val := hctEq.symm ▸ hc
    rw [dite_eq_left hc', dite_eq_left hc]
    have hfEq : (syn'.fields j ⟨c.val, hc'⟩).length = (syn.fields j₀ ⟨c.val, hc⟩).length :=
      List.length_map _
    by_cases hg : g.val < (syn.fields j₀ ⟨c.val, hc⟩).length
    · have hg' : g.val < (syn'.fields j ⟨c.val, hc'⟩).length := hfEq.symm ▸ hg
      rw [dite_eq_left hg', dite_eq_left hg]
      have hexEq : ∀ (j' : Fin (memberCountT b syn.registry))
          (c' : Fin (ctorsOfT syn.outss j'.val))
          (g' : Fin (syn.fields j' c').length),
          j'.val = j₀.val → c'.val = c.val → g'.val = g.val →
          syn.exits j' c' g' = syn.exits j₀ ⟨c.val, hc⟩ ⟨g.val, hg⟩ := by
        intro j' c' g' hj hc0 hg0
        have hjE : j' = j₀ := Fin.ext hj; subst hjE
        have hcE : c' = ⟨c.val, hc⟩ := Fin.ext hc0; subst hcE
        exact congrArg (syn.exits j₀ ⟨c.val, hc⟩) (Fin.ext hg0)
      have hargEq : ∀ (j' : Fin (memberCountT b syn.registry))
          (c' : Fin (ctorsOfT syn.outss j'.val))
          (g' : Fin (syn.fields j' c').length),
          j'.val = j₀.val → c'.val = c.val → g'.val = g.val →
          (syn.args j' c' g').length = (syn.args j₀ ⟨c.val, hc⟩ ⟨g.val, hg⟩).length := by
        intro j' c' g' hj hc0 hg0
        have hjE : j' = j₀ := Fin.ext hj; subst hjE
        have hcE : c' = ⟨c.val, hc⟩ := Fin.ext hc0; subst hcE
        exact congrArg (fun x => (syn.args j₀ ⟨c.val, hc⟩ x).length) (Fin.ext hg0)
      dsimp only [syn', BlockSyn.rename, BlockSyn.keep]
      conv_lhs => rw [hexEq]; any_goals rfl
      rw [List.length_map]
      conv_lhs => rw [hargEq]; any_goals rfl
      cases syn.exits j₀ ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
      | ordinary => rfl
      | recursive t idx => cases t <;> rfl
    · have hg' : ¬ g.val < (syn'.fields j ⟨c.val, hc'⟩).length := hfEq.symm ▸ hg
      rw [dite_eq_right hg', dite_eq_right hg]
  · have hc' : ¬ c.val < ctorsOfT syn'.outss j.val := hctEq.symm ▸ hc
    rw [dite_eq_right hc', dite_eq_right hc]

private theorem generateViewsT_allHeads {k : Nat} (Q : GenHead → Prop)
    (genP : List (OpenBinderH GenHead)) (sorts : Fin k → GenSortT k)
    (bl rl : List ULevel) (rn : List Name) (el : ULevel) (kf : Bool)
    (hQP : ∀ b' ∈ genP, GenTerm.AllHeads Q b'.2)
    (hQfam : ∀ j : Fin k, Q (sorts j).family)
    (hQrec : ∀ j : Fin k, Q (sorts j).recName)
    (hQidx : ∀ j : Fin k, ∀ x ∈ (sorts j).indices, GenTerm.AllHeads Q x.2)
    (hQctor : ∀ j : Fin k, ∀ gc ∈ (sorts j).ctors,
      Q gc.name ∧ (∀ x ∈ gc.fields, GenTerm.AllHeads Q x.2) ∧
      (∀ e ∈ gc.resultIndices, GenTerm.AllHeads Q e) ∧
      ∀ ih ∈ gc.ihs, (∀ x ∈ ih.args, GenTerm.AllHeads Q x.2) ∧ ∀ e ∈ ih.indices, GenTerm.AllHeads Q e) :
    ∀ m ∈ GenerateViewsT genP sorts bl rl rn el kf,
      Q m.name ∧ GenTerm.AllHeads Q m.type ∧ ∀ r ∈ m.rules, GenTerm.AllHeads Q r.2.2 := by
  intro m hm
  simp only [GenerateViewsT, List.mem_map, List.mem_ofFn] at hm
  obtain ⟨j, _, rfl⟩ := hm
  have hQpre : ∀ x ∈ genP ++
      ((List.ofFn fun j : Fin k => j).map fun j =>
        ((sorts j).motiveId, OpenTermH.bindRaw false ((sorts j).indices ++
          [((sorts j).majorId, OpenTermH.apps (.const (sorts j).family bl)
            (OpenTermH.vars genP ++ OpenTermH.vars (sorts j).indices))]) (.sort el))) ++
      ((List.ofFn fun j : Fin k => j).flatMap fun j =>
        (sorts j).ctors.map fun c =>
          (c.minorId, OpenTermH.bindRaw false (c.fields ++ c.ihs.map fun h =>
            (h.ihId, OpenTermH.bindRaw false h.args (OpenTermH.apps (.free (sorts h.target).motiveId)
              (h.indices ++ [OpenTermH.apps (.free (c.fields[h.field]).1) (OpenTermH.vars h.args)]))))
            (OpenTermH.apps (.free (sorts j).motiveId) (c.resultIndices ++
              [OpenTermH.apps (.const c.name bl) (OpenTermH.vars genP ++ OpenTermH.vars c.fields)])))),
      GenTerm.AllHeads Q x.2 := by
    intro x hx
    rcases List.mem_append.mp hx with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hQP x h1
      · obtain ⟨j', _, rfl⟩ := List.mem_map.mp h2
        refine genTerm_allHeads_bindRaw false (fun y hy => ?_) trivial
        rcases List.mem_append.mp hy with hi | hm0
        · exact hQidx j' y hi
        · rw [List.mem_singleton.mp hm0]
          exact genTerm_allHeads_apps (hQfam j') (fun v hv => (List.mem_append.mp hv).elim
            (genTerm_allHeads_vars _ v) (genTerm_allHeads_vars _ v))
    · obtain ⟨j', _, hx3⟩ := List.mem_flatMap.mp h3
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hx3
      have ⟨hcNm, hcF, hcR, hcIH⟩ := hQctor j' c hc
      refine genTerm_allHeads_bindRaw false (fun y hy => ?_) (genTerm_allHeads_apps trivial fun v hv => ?_)
      · rcases List.mem_append.mp hy with hf | hih
        · exact hcF y hf
        · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp hih
          refine genTerm_allHeads_bindRaw false (hcIH h hh).1 (genTerm_allHeads_apps trivial fun w hw => ?_)
          rcases List.mem_append.mp hw with hi | hfx
          · exact (hcIH h hh).2 w hi
          · rw [List.mem_singleton.mp hfx]
            exact genTerm_allHeads_apps trivial (genTerm_allHeads_vars _)
      · rcases List.mem_append.mp hv with hr | hcv
        · exact hcR v hr
        · rw [List.mem_singleton.mp hcv]
          exact genTerm_allHeads_apps hcNm (fun w hw => (List.mem_append.mp hw).elim
            (genTerm_allHeads_vars _ w) (genTerm_allHeads_vars _ w))
  refine ⟨hQrec j, ?_, ?_⟩
  · refine genTerm_allHeads_bindRaw false (fun x hx => ?_)
      (genTerm_allHeads_apps trivial fun v hv => (List.mem_append.mp hv).elim (genTerm_allHeads_vars _ v)
        (by intro h; rw [List.mem_singleton.mp h]; trivial))
    rcases List.mem_append.mp hx with h12 | h3
    · rcases List.mem_append.mp h12 with h1 | h2
      · exact hQpre x h1
      · exact hQidx j x h2
    · rw [List.mem_singleton.mp h3]
      exact genTerm_allHeads_apps (hQfam j) (fun v hv => (List.mem_append.mp hv).elim
        (genTerm_allHeads_vars _ v) (genTerm_allHeads_vars _ v))
  · intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    have ⟨_, hcF, _, hcIH⟩ := hQctor j c hc
    refine genTerm_allHeads_bindRaw true (fun x hx => (List.mem_append.mp hx).elim (hQpre x) (hcF x))
      (genTerm_allHeads_apps trivial fun v hv => ?_)
    rcases List.mem_append.mp hv with h1 | h2
    · exact genTerm_allHeads_vars _ v h1
    · obtain ⟨h, hh, rfl⟩ := List.mem_map.mp h2
      refine genTerm_allHeads_bindRaw true (hcIH h hh).1 (genTerm_allHeads_apps (hQrec h.target) fun w hw => ?_)
      rcases List.mem_append.mp hw with h12 | h3
      · rcases List.mem_append.mp h12 with ha | hb
        · exact genTerm_allHeads_vars _ w ha
        · exact (hcIH h hh).2 w hb
      · rw [List.mem_singleton.mp h3]
        exact genTerm_allHeads_apps trivial (genTerm_allHeads_vars _)

private theorem blockLayoutPos_hosts_genRestore_pkg {ν : Renaming}
    {b : BlockDecl} {syn : BlockSyn b} {rs : List Row} (keepFn : Name → Bool)
    (hne : b.types ≠ [])
    (ctorNames : Fin syn.registry.length → List Name)
    (hrecAux : ∀ (b0 : IndDecl), b.types[0]? = some b0 → ∀ a : Fin syn.registry.length,
      ν.f (.str b0.sig.name s!"rec_{a.val + 1}") = .str (ν.f b0.sig.name) s!"rec_{a.val + 1}")
    (hgenSorts : ∀ j : Fin (memberCountT b syn.registry),
      some (syn.genSorts j).family = famHead b syn j.val ∧
      some (syn.genSorts j).recName = recHead b syn j.val ∧
      GenSortOfT (j.val == 0) syn.genP (syn.former j) (syn.genSorts j) ∧
      (syn.genSorts j).ctors.length = ctorsOfT syn.outss j.val ∧
      ∀ (c : Fin (ctorsOfT syn.outss j.val)) (gc : GenCtorT (memberCountT b syn.registry)),
        (syn.genSorts j).ctors[c.val]? = some gc →
        some gc.name = ctorHead b syn j.val c.val ∧
        GenCtorOfT syn.unaryGadgets syn.binaryGadgets syn.genP (syn.expandedRoot j c)
          (fun t => (famHead b syn t).map (.const · (syn.universes.map ULevel.param)))
          (List.ofFn (syn.exits j c))
          (List.ofFn fun g => match syn.exits j c g with
            | .recursive t indices =>
                ((famHead b syn (match t with | .inl s => s.val | .inr a => b.types.length + a.val)).map
                  (.const · (syn.universes.map ULevel.param))).map
                  fun hd =>
                    recShapeT (syn.P.map OpenBinderT.toGen)
                      (((syn.fields j c).take g.val).map OpenBinderT.toGen)
                      ((syn.args j c g).map OpenBinderT.toGen) hd (indices.map OpenTerm.toGen)
            | .ordinary => none)
          j.val gc)
    {pkg : List GeneratedMemberG}
    (hrest : RestoreViewsT syn.registry.isEmpty syn.genP
      (restoreMaps b syn ctorNames).template
      (restoreMaps b syn ctorNames).recName
      (restoreMaps b syn ctorNames).ownerName
      (restoreMaps b syn ctorNames).ctorLabel
      (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag) = some pkg)
    (htoMem : pkg.mapM GeneratedMemberG.toMemberT? = some syn.restored)
    (hinstPkg : InstalledPackageT rs b.types.length (totalCtorsT b) syn.restored) :
    let synK := syn.keep keepFn
    let syn' := synK.rename ν
    let M' := restoreMaps (b.rename ν) syn'
      (fun a => (ctorNames ⟨a.val, by simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename] using a.isLt⟩).map ν.f)
    ∃ pkg' : List GeneratedMemberG,
      RestoreViewsT syn'.registry.isEmpty syn'.genP M'.template M'.recName M'.ownerName M'.ctorLabel
        (GenerateViewsT syn'.genP syn'.genSorts (syn'.universes.map ULevel.param)
          (syn'.recUniverses.map ULevel.param) syn'.recUniverses syn'.elim syn'.kFlag) =
          some pkg' ∧
      pkg'.mapM GeneratedMemberG.toMemberT? = some syn'.restored ∧
      InstalledPackageT (rs.map (·.rename ν)) (b.rename ν).types.length (totalCtorsT (b.rename ν)) syn'.restored := by
  intro synK syn' M'
  have hm : memberCountT (b.rename ν) syn'.registry = memberCountT b syn.registry := by
    simp [memberCountT, BlockDecl.rename, syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename]
  refine ⟨pkg.map (GeneratedMemberG.rename ν), ?_, ?_, ?_⟩
  · have hgenEq : GenerateViewsT syn'.genP syn'.genSorts (syn'.universes.map ULevel.param)
        (syn'.recUniverses.map ULevel.param) syn'.recUniverses syn'.elim syn'.kFlag =
        (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
          (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag).map
          (GeneratedMemberG.rename ν) := by
      have hgenCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
          (P : List (OpenBinderH GenHead)) (s : Fin k₁ → GenSortT k₁)
          (bl rl : List ULevel) (rn : List Name) (el : ULevel) (kf : Bool),
          GenerateViewsT P
            (fun j : Fin k₂ =>
              let gs := s (j.cast hk.symm)
              { gs with ctors := gs.ctors.map fun gc =>
                  { gc with ihs := gc.ihs.map fun ih => { ih with target := ih.target.cast hk } } })
            bl rl rn el kf =
          GenerateViewsT P s bl rl rn el kf := by
        intro k₁ k₂ hk; subst hk; intros; simp
      rw [← generateViewsT_rename ν]
      exact hgenCast hm.symm (syn.genP.map (OpenBinderG.rename ν)) (fun j => (syn.genSorts j).rename ν) _ _ _ _ _
    rw [hgenEq]
    have hRegEmpty : syn'.registry.isEmpty = syn.registry.isEmpty := by
      change (syn.registry.map (AuxEntryAt.rename ν)).isEmpty = _
      cases syn.registry <;> rfl
    rw [hRegEmpty]
    let Q : GenHead → Prop := fun | .privRec a => a < syn.registry.length | _ => True
    have hTpl : ∀ h, Q h → M'.template (GenHead.rename ν h) =
        ((restoreMaps b syn ctorNames).template h).map (GenTerm.rename ν) := by
      intro h _
      cases h with
      | name _ | privRec _ => rfl
      | privFam a =>
        simp only [M', GenHead.rename, restoreMaps, syn', synK, BlockSyn.rename, BlockSyn.keep,
          Registry.rename, List.length_map, List.getElem_map]
        split
        · simp only [Option.map_some, AuxEntryAt.rename]
          exact congrArg some (auxTemplate_rename ν syn.genP syn.registry[a].key syn.registry[a].key.containerOcc)
        · rfl
      | privCtor a c =>
        simp only [M', GenHead.rename, restoreMaps, syn', synK, BlockSyn.rename, BlockSyn.keep,
          Registry.rename, List.length_map, List.getElem_map]
        split
        · simp only [List.getElem?_map, Option.map_map, AuxEntryAt.rename]
          cases (ctorNames ⟨a, _⟩)[c]? with
          | none => rfl
          | some cn => simp [auxTemplate_rename]
        · rfl
    have hRec : ∀ h, Q h → M'.recName (GenHead.rename ν h) =
        ((restoreMaps b syn ctorNames).recName h).map (GenHead.rename ν) := by
      intro h hQ
      cases h with
      | name _ | privFam _ | privCtor _ _ => rfl
      | privRec a =>
        simp only [M', GenHead.rename, restoreMaps, BlockDecl.rename, List.getElem?_map, Option.map_map]
        cases hb0 : b.types[0]? with
        | none => rfl
        | some b0 =>
          simp only [Option.map_some, Function.comp_def, IndDecl.rename, Signature.rename, GenHead.rename]
          rw [hrecAux b0 hb0 ⟨a, hQ⟩]
    have hOwn : ∀ h, M'.ownerName (GenHead.rename ν h) =
        ((restoreMaps b syn ctorNames).ownerName h).map (GenHead.rename ν) := by
      intro h
      cases h with
      | name _ | privCtor _ _ | privRec _ => rfl
      | privFam a =>
        simp only [M', GenHead.rename, restoreMaps, syn', synK, BlockSyn.rename, BlockSyn.keep,
          Registry.rename, List.getElem?_map, Option.map_map]
        cases syn.registry[a]? <;> rfl
    have hCtor : ∀ h, M'.ctorLabel (GenHead.rename ν h) =
        ((restoreMaps b syn ctorNames).ctorLabel h).map (GenHead.rename ν) := by
      intro h
      cases h with
      | name _ | privFam _ | privRec _ => rfl
      | privCtor a c =>
        simp only [M', GenHead.rename, restoreMaps, syn', synK, BlockSyn.rename, BlockSyn.keep,
          Registry.rename, List.length_map, List.getElem?_map]
        split
        · cases (ctorNames ⟨a, _⟩)[c]? <;> rfl
        · rfl
    have hGQ : ∀ m ∈ GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag,
        Q m.name ∧ GenTerm.AllHeads Q m.type ∧ ∀ rl ∈ m.rules, GenTerm.AllHeads Q rl.2.2 := by
      refine generateViewsT_allHeads Q syn.genP syn.genSorts _ _ _ _ _ ?_ ?_ ?_ ?_ ?_
      · have hj0 : 0 < memberCountT b syn.registry := by
          have : 0 < b.types.length := List.length_pos_iff.mpr hne
          simp only [memberCountT]; omega
        obtain ⟨P', _, _, _, hP', _, _⟩ := (hgenSorts ⟨0, hj0⟩).2.2.1
        have hP' := hP' rfl
        intro x hx
        rw [← hP'] at hx
        obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx
        exact genTerm_allHeads_of_toGen (fun _ => trivial) (fun _ => trivial) x₀.2
      · intro j
        have hfam := (hgenSorts j).1
        simp only [famHead, memberHeadT] at hfam
        split at hfam
        · simp only [Option.map_some, Option.some.injEq] at hfam; rw [hfam]; trivial
        · split at hfam
          · simp only [Option.map_some, Option.some.injEq] at hfam; rw [hfam]; trivial
          · simp at hfam
      · intro j
        have hrc := (hgenSorts j).2.1
        simp only [recHead] at hrc
        split at hrc
        · simp only [Option.some.injEq] at hrc; rw [hrc]; trivial
        · split at hrc
          · rename_i hlt; simp only [Option.some.injEq] at hrc; rw [hrc]; exact hlt
          · cases hrc
      · intro j x hx
        obtain ⟨_, idx', _, _, _, hidx', _⟩ := (hgenSorts j).2.2.1
        rw [← hidx'] at hx
        obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx
        exact genTerm_allHeads_of_toGen (fun _ => trivial) (fun _ => trivial) x₀.2
      · intro j gc hgc
        obtain ⟨ci, hciLt, rfl⟩ := List.mem_iff_getElem.mp hgc
        have hciLt' : ci < ctorsOfT syn.outss j.val := (hgenSorts j).2.2.2.1 ▸ hciLt
        obtain ⟨hnm, ⟨own, written, stripped, ret, _, _, _, hstripEq, _, _, hretSp⟩, _, _, _, hihAll⟩ :=
          (hgenSorts j).2.2.2.2 ⟨ci, hciLt'⟩ ((syn.genSorts j).ctors[ci]) (List.getElem?_eq_getElem hciLt)
        refine ⟨?_, ?_, ?_, ?_⟩
        · simp only [ctorHead] at hnm
          split at hnm
          · rename_i hjLt
            cases hct : (b.types[j.val]'hjLt).ctors[ci]? with
            | none => simp [hct] at hnm
            | some ct => simp [hct] at hnm; rw [hnm]; trivial
          · split at hnm
            · simp at hnm; rw [hnm]; trivial
            · cases hnm
        · intro x hx
          rw [← hstripEq] at hx
          obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx
          exact genTerm_allHeads_of_toGen (fun _ => trivial) (fun _ => trivial) x₀.2
        · intro e he
          have hretAll := genTerm_allHeads_of_toGen (Q := Q) (fun _ => trivial) (fun _ => trivial) ret
          have hargsAll := (genTerm_allHeads_spine hretAll).2
          rw [hretSp] at hargsAll
          exact hargsAll e (List.mem_append_right _ he)
        · intro ih hih
          obtain ⟨t, indices, shape, _, _, hsh, hd', hhd', hopen⟩ := hihAll ih hih
          have hshQ : GenTerm.AllHeads Q shape := by
            simp only [List.getElem?_ofFn] at hsh
            split at hsh
            · rename_i hltF
              simp only [Option.some.injEq] at hsh
              cases hEx : syn.exits j ⟨ci, hciLt'⟩ ⟨ih.field.val, hltF⟩ with
              | ordinary => simp [hEx] at hsh
              | recursive t0 idx0 =>
                simp only [hEx, Option.map_eq_some_iff] at hsh
                obtain ⟨hd0, hhd0, rfl⟩ := hsh
                have hhd0Q : GenTerm.AllHeads Q hd0 := by
                  obtain ⟨fh, hfh, rfl⟩ := hhd0
                  cases t0 with
                  | inl s =>
                    dsimp only at hfh
                    simp only [famHead, memberHeadT, s.isLt, ↓reduceDIte, Option.map_some, Option.some.injEq] at hfh
                    subst hfh; trivial
                  | inr a =>
                    dsimp only at hfh
                    have hnot : ¬ b.types.length + a.val < b.types.length := by omega
                    simp only [famHead, memberHeadT, hnot, ↓reduceDIte, Nat.add_sub_cancel_left, a.isLt, ↓reduceIte,
                      Option.map_some, Option.some.injEq] at hfh
                    subst hfh; trivial
                refine genTerm_allHeads_bindRaw false (fun x hx => ?_) (genTerm_allHeads_apps hhd0Q fun y hy => ?_)
                · rcases List.mem_append.mp hx with hx1 | hx2
                  · rcases List.mem_append.mp hx1 with h1 | h2
                    · obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp h1
                      exact genTerm_allHeads_of_toGen (fun _ => trivial) (fun _ => trivial) x₀.2
                    · obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp h2
                      exact genTerm_allHeads_of_toGen (fun _ => trivial) (fun _ => trivial) x₀.2
                  · obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp hx2
                    exact genTerm_allHeads_of_toGen (fun _ => trivial) (fun _ => trivial) x₀.2
                · rcases List.mem_append.mp hy with h1 | h2
                  · exact genTerm_allHeads_vars _ y h1
                  · obtain ⟨x₀, _, rfl⟩ := List.mem_map.mp h2
                    exact genTerm_allHeads_of_toGen (fun _ => trivial) (fun _ => trivial) x₀
            · cases hsh
          have hopenPisQ : ∀ {e res : GenTerm} {vs : List GenTerm},
              e.openPis vs = some res → GenTerm.AllHeads Q e → (∀ v ∈ vs, GenTerm.AllHeads Q v) →
              GenTerm.AllHeads Q res := by
            intro e res vs
            induction vs generalizing e with
            | nil => intro h he _; cases h; exact he
            | cons v vs ihv =>
              intro h he hvs
              cases e with
              | pi _ b =>
                exact ihv h (genTerm_allHeads_substOne 0 he.2 (hvs v (List.mem_cons_self ..)))
                  (fun x hx => hvs x (List.mem_cons_of_mem _ hx))
              | bound _ | free _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _
              | natLit _ | strLit _ => cases h
          have hresQ : GenTerm.AllHeads Q
              (OpenTermH.bindRaw false ih.args (hd'.apps (OpenTermH.vars syn.genP ++ ih.indices))) :=
            hopenPisQ hopen hshQ (fun v hv => (List.mem_append.mp hv).elim
              (genTerm_allHeads_vars _ v) (genTerm_allHeads_vars _ v))
          have habstInv : ∀ (x : Nat) (d0 : Nat) (e : GenTerm),
              GenTerm.AllHeads Q (e.mapVars (fun _ i => .bound i) (fun d j => if j = x then .bound d else .free j) d0) →
              GenTerm.AllHeads Q e := by
            intro x d0 e
            induction e generalizing d0 with
            | bound _ | free _ | sort _ | natLit _ | strLit _ => intro _; trivial
            | const _ _ => exact id
            | app f a ihf iha => intro ⟨h1, h2⟩; exact ⟨ihf d0 h1, iha d0 h2⟩
            | lam t b iht ihb => intro ⟨h1, h2⟩; exact ⟨iht d0 h1, ihb (d0 + 1) h2⟩
            | pi t b iht ihb => intro ⟨h1, h2⟩; exact ⟨iht d0 h1, ihb (d0 + 1) h2⟩
            | letE t v b iht ihv ihb => intro ⟨h1, h2, h3⟩; exact ⟨iht d0 h1, ihv d0 h2, ihb (d0 + 1) h3⟩
            | proj _ _ s ihs => intro ⟨h1, h2⟩; exact ⟨h1, ihs d0 h2⟩
          have hbindInv : ∀ (bs : List (OpenBinderH GenHead)) (body : GenTerm),
              GenTerm.AllHeads Q (OpenTermH.bindRaw false bs body) →
              (∀ x ∈ bs, GenTerm.AllHeads Q x.2) ∧ GenTerm.AllHeads Q body := by
            intro bs
            induction bs with
            | nil => intro body h; exact ⟨fun _ hx => (nomatch hx), h⟩
            | cons b bs ihb =>
              intro body h
              dsimp only [OpenTermH.bindRaw, GenTerm.AllHeads] at h
              have ⟨h3, h4⟩ := ihb body (habstInv b.1 0 _ h.2)
              refine ⟨fun x hx => ?_, h4⟩
              rcases List.mem_cons.mp hx with rfl | hx'
              · exact h.1
              · exact h3 x hx'
          have ⟨hargsQ, hbodyQ⟩ := hbindInv ih.args _ hresQ
          refine ⟨hargsQ, fun e he => ?_⟩
          have happsInv : ∀ (f : GenTerm) (xs : List GenTerm),
              GenTerm.AllHeads Q (f.apps xs) → ∀ x ∈ xs, GenTerm.AllHeads Q x := by
            intro f xs
            induction xs generalizing f with
            | nil => intro _ _ h; cases h
            | cons x xs ihx =>
              intro h y hy
              rcases List.mem_cons.mp hy with rfl | hy'
              · have hbase : ∀ (g : GenTerm) (ys : List GenTerm), GenTerm.AllHeads Q (g.apps ys) → GenTerm.AllHeads Q g := by
                  intro g ys; induction ys generalizing g with
                  | nil => exact id
                  | cons _ _ ihy => intro hy0; exact (ihy _ hy0).1
                exact (hbase _ xs h).2
              · exact ihx _ h y hy'
          exact happsInv _ _ hbodyQ e (List.mem_append_right _ he)
    change RestoreViewsT syn.registry.isEmpty (syn.genP.map (OpenBinderG.rename ν))
      M'.template M'.recName M'.ownerName M'.ctorLabel
      ((GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag).map
        (GeneratedMemberG.rename ν)) = some (pkg.map (GeneratedMemberG.rename ν))
    rw [restoreViewsT_rename ν Q _ _ _ _ _ _ _ _ _ _ hTpl hRec hOwn hCtor _ hGQ, hrest]; rfl
  · have hgo : ∀ (ms : List GeneratedMemberG) (ts : List GeneratedMemberT),
        ms.mapM GeneratedMemberG.toMemberT? = some ts →
        (ms.map (GeneratedMemberG.rename ν)).mapM GeneratedMemberG.toMemberT? =
          some (ts.map (GeneratedMemberT.rename ν)) := by
      intro ms
      induction ms with
      | nil => intro ts h; cases h; rfl
      | cons m ms ih =>
        intro ts h
        simp only [List.map_cons, List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h ⊢
        obtain ⟨t, ht, ts', hts', rfl⟩ := h
        exact ⟨t.rename ν, by rw [generatedMemberG_toMemberT?_rename, ht]; rfl,
          ts'.map (GeneratedMemberT.rename ν), ih ts' hts', rfl⟩
    exact hgo pkg syn.restored htoMem
  · have htc := totalCtorsT_rename ν b
    have hlenT : (b.rename ν).types.length = b.types.length := List.length_map _
    change InstalledPackageT (rs.map (·.rename ν)) (b.rename ν).types.length (totalCtorsT (b.rename ν))
      (syn.restored.map (GeneratedMemberT.rename ν))
    rw [hlenT, htc]
    exact installedPackageT_rename ν hinstPkg

private theorem blockLayoutPos_hosts_genRestore {rows' : List Row} {ν : Renaming} {sp : List Name}
    {before : List Entry} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (keepFn : Name → Bool)
    (hlay : BlockLayoutPos (logical before) b syn rs)
    (hH : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows')
    (hrec : RecStable ν rs)
    (hdeclCl : ∀ s : Fin b.types.length,
      (∀ m ∈ (b.types[s]).sig.type.mentions, m ∈ coneReach sp before (.inductive b.params b.types) rs) ∧
      ∀ c : Fin (b.types[s]).ctors.length,
        ∀ m ∈ ((b.types[s]).ctors[c]).sig.type.mentions, m ∈ coneReach sp before (.inductive b.params b.types) rs)
    (houtssCl : ∀ ss ∈ syn.outss, ∀ ct ∈ ss, ∀ m ∈ ct.allNames,
      m ∈ coneReach sp before (.inductive b.params b.types) rs)
    (hregCl : ∀ ent ∈ syn.registry,
      ent.key.containerOcc ∈ coneReach sp before (.inductive b.params b.types) rs ∧
      (∀ p ∈ ent.key.abstractedParams, ∀ m ∈ p.allNames, m ∈ coneReach sp before (.inductive b.params b.types) rs) ∧
      ∀ ct ∈ ent.specializedCtorBodies, ∀ m ∈ ct.allNames, m ∈ coneReach sp before (.inductive b.params b.types) rs)
    (hkeepU : ∀ n ∈ syn.unaryGadgets, n ∈ coneReach sp before (.inductive b.params b.types) rs → keepFn n = true)
    (hkeepB : ∀ n ∈ syn.binaryGadgets, n ∈ coneReach sp before (.inductive b.params b.types) rs → keepFn n = true) :
    GenRestoreOK rows' (b.rename ν) ((syn.keep keepFn).rename ν) (rs.map (·.rename ν)) := by
  let d : Decl := .inductive b.params b.types
  let synK : BlockSyn b := syn.keep keepFn
  let syn' : BlockSyn (b.rename ν) := synK.rename ν
  obtain ⟨hne, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hexpRoot, hPLen, _, _, hopenCtor, _, hret, hgenRest, _, _, _⟩ := hlay
  obtain ⟨ctorNames, hctorRows, hgenSorts, hgenInput, pkg, hrest, htoMem, hinstPkg⟩ := hgenRest
  have hmapLen : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
      xs.mapM f = some ys → xs.length = ys.length := by
    intro α β f xs
    induction xs with
    | nil => intro ys h; cases h; rfl
    | cons a as ih =>
      intro ys h
      simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at h
      obtain ⟨_, _, bs, hbs, rfl⟩ := h
      exact congrArg Nat.succ (ih hbs)
  have hmapGet : ∀ {α β : Type} {f : α → Option β} {xs : List α} {ys : List β},
      xs.mapM f = some ys → ∀ {i : Nat} {x}, xs[i]? = some x → ∃ y, ys[i]? = some y ∧ f x = some y := by
    intro α β f xs ys hm
    induction xs generalizing ys with
    | nil => intro i x hx; simp at hx
    | cons a as ih =>
      simp only [List.mapM_cons, Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hm
      obtain ⟨b, hb, bs, hbs, rfl⟩ := hm
      intro i x hx
      cases i with
      | zero => simp at hx; subst hx; exact ⟨b, rfl, hb⟩
      | succ i => exact ih hbs hx
  -- First extract `RecStable` equalities for all primary and auxiliary recursor names:
  have hrecPrim : ∀ s : Fin b.types.length,
      ν.f (.str (b.types[s]).sig.name "rec") = .str (ν.f (b.types[s]).sig.name) "rec" := by
    intro s
    let j : Fin (memberCountT b syn.registry) := Fin.castAdd syn.registry.length s
    have hrecS := (hgenSorts j).2.1
    simp only [recHead, s.isLt, ↓reduceDIte, j, Fin.val_castAdd] at hrecS
    have hgenLen : (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag).length =
        memberCountT b syn.registry := by simp [GenerateViewsT]
    have hpkgLen : pkg.length = memberCountT b syn.registry := by
      unfold RestoreViewsT at hrest
      split at hrest
      · cases hrest; exact hgenLen
      · exact (hmapLen hrest).symm.trans hgenLen
    have hrestLen : syn.restored.length = memberCountT b syn.registry :=
      (hmapLen htoMem).symm.trans hpkgLen
    have hpkgGet : ∃ m, pkg[j.val]? = some m ∧ m.name = .name (.str (b.types[s]).sig.name "rec") := by
      have hgenGet : (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
          (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag)[j.val]?.map (·.name) =
          some (.name (.str (b.types[s]).sig.name "rec")) := by
        unfold GenerateViewsT
        simp only [List.getElem?_map, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.map_some]
        exact hrecS
      unfold RestoreViewsT at hrest
      split at hrest
      · cases hrest
        obtain ⟨m, hm, hmn⟩ := Option.map_eq_some_iff.mp hgenGet
        exact ⟨m, hm, hmn⟩
      · obtain ⟨m₀, hm₀, hm₀n⟩ := Option.map_eq_some_iff.mp hgenGet
        obtain ⟨m, hm, hf⟩ := hmapGet hrest hm₀
        simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
        obtain ⟨ty, _, rls, _, rfl⟩ := hf
        refine ⟨_, hm, ?_⟩
        simp [hm₀n, restoreMaps]
    obtain ⟨m, hm, hmn⟩ := hpkgGet
    obtain ⟨mt, hmt, hmtEq⟩ := hmapGet htoMem hm
    have hmtNm : mt.name = .str (b.types[s]).sig.name "rec" := by
      unfold GeneratedMemberG.toMemberT? at hmtEq
      rw [hmn] at hmtEq
      cases ho : m.owner with
      | name ow =>
        rw [ho] at hmtEq
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hmtEq
        obtain ⟨_, _, _, _, rfl⟩ := hmtEq
        rfl
      | privFam _ | privCtor _ _ | privRec _ => rw [ho] at hmtEq; cases hmtEq
    obtain ⟨r, hr, hrNm, _, _, _, _, _, rules, hrK, _⟩ := hinstPkg.2 ⟨j.val, hrestLen.symm ▸ j.isLt⟩
    have hmtG : syn.restored[j.val]'(hrestLen.symm ▸ j.isLt) = mt := by
      rw [List.getElem?_eq_getElem (hrestLen.symm ▸ j.isLt)] at hmt
      exact Option.some.inj hmt
    simp only [Fin.getElem_fin] at hrNm
    rw [hmtG, hmtNm] at hrNm
    rw [← hrNm]
    exact hrec r (List.mem_of_getElem? hr) ⟨_, _, _, _, rules, _, _, hrK⟩ _ "rec" hrNm
  have hrecAux : ∀ (b0 : IndDecl), b.types[0]? = some b0 → ∀ a : Fin syn.registry.length,
      ν.f (.str b0.sig.name s!"rec_{a.val + 1}") = .str (ν.f b0.sig.name) s!"rec_{a.val + 1}" := by
    intro b0 hb0 a
    let j : Fin (memberCountT b syn.registry) := Fin.natAdd b.types.length a
    have hrecA := (hgenSorts j).2.1
    have hnotLt : ¬ b.types.length + a.val < b.types.length := by omega
    have hsubLt : b.types.length + a.val - b.types.length < syn.registry.length := by omega
    simp only [recHead, j, Fin.val_natAdd, hnotLt, ↓reduceDIte, Nat.add_sub_cancel_left, a.isLt, ↓reduceIte] at hrecA
    have hneReg : syn.registry.isEmpty = false := by
      have hpos : 0 < syn.registry.length := Nat.lt_of_le_of_lt (Nat.zero_le _) a.isLt
      cases h : syn.registry with
      | nil => rw [h] at hpos; exact absurd hpos (Nat.not_lt_zero _)
      | cons _ _ => rfl
    have hgenLen : (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag).length =
        memberCountT b syn.registry := by simp [GenerateViewsT]
    unfold RestoreViewsT at hrest
    rw [hneReg] at hrest
    simp only [Bool.false_eq_true, ↓reduceIte] at hrest
    have hpkgLen : pkg.length = memberCountT b syn.registry :=
      (hmapLen hrest).symm.trans hgenLen
    have hrestLen : syn.restored.length = memberCountT b syn.registry :=
      (hmapLen htoMem).symm.trans hpkgLen
    have hgenGet : (GenerateViewsT syn.genP syn.genSorts (syn.universes.map ULevel.param)
        (syn.recUniverses.map ULevel.param) syn.recUniverses syn.elim syn.kFlag)[j.val]?.map (·.name) =
        some (.privRec a.val) := by
      unfold GenerateViewsT
      simp only [List.getElem?_map, List.getElem?_ofFn, j.isLt, ↓reduceDIte, Option.map_some]
      exact hrecA
    obtain ⟨m₀, hm₀, hm₀n⟩ := Option.map_eq_some_iff.mp hgenGet
    obtain ⟨m, hm, hf⟩ := hmapGet hrest hm₀
    simp only [Option.bind_eq_some_iff, Option.map_eq_some_iff] at hf
    obtain ⟨ty, _, rls, _, rfl⟩ := hf
    obtain ⟨mt, hmt, hmtEq⟩ := hmapGet htoMem hm
    have hmn : ((restoreMaps b syn ctorNames).recName m₀.name).getD m₀.name =
        .name (.str b0.sig.name s!"rec_{a.val + 1}") := by
      simp [hm₀n, restoreMaps, hb0]
    have hmtNm : mt.name = .str b0.sig.name s!"rec_{a.val + 1}" := by
      unfold GeneratedMemberG.toMemberT? at hmtEq
      dsimp only at hmtEq
      rw [hmn] at hmtEq
      cases ho : ((restoreMaps b syn ctorNames).ownerName m₀.owner).getD m₀.owner with
      | name ow =>
        rw [ho] at hmtEq
        simp only [Bind.bind, Pure.pure, Option.bind_eq_some_iff, Option.some.injEq] at hmtEq
        obtain ⟨_, _, _, _, rfl⟩ := hmtEq
        rfl
      | privFam _ | privCtor _ _ | privRec _ => rw [ho] at hmtEq; cases hmtEq
    obtain ⟨r, hr, hrNm, _, _, _, _, _, rules, hrK, _⟩ := hinstPkg.2 ⟨j.val, hrestLen.symm ▸ j.isLt⟩
    have hmtG : syn.restored[j.val]'(hrestLen.symm ▸ j.isLt) = mt := by
      rw [List.getElem?_eq_getElem (hrestLen.symm ▸ j.isLt)] at hmt
      exact Option.some.inj hmt
    simp only [Fin.getElem_fin] at hrNm
    rw [hmtG, hmtNm] at hrNm
    rw [← hrNm]
    exact hrec r (List.mem_of_getElem? hr) ⟨_, _, _, _, rules, _, _, hrK⟩ b0.sig.name s!"rec_{a.val + 1}" hrNm
  have hm : memberCountT (b.rename ν) syn'.registry = memberCountT b syn.registry := by
    simp [memberCountT, BlockDecl.rename, syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename]
  refine ⟨fun a => (ctorNames ⟨a.val, by simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename] using a.isLt⟩).map ν.f,
    ?_, ?_, ?_, ?_⟩
  · -- `ctorNames` rows in `P.rows`
    intro a
    let a₀ : Fin syn.registry.length := ⟨a.val, by simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename] using a.isLt⟩
    have hgetR : syn'.registry[a] = AuxEntryAt.rename ν syn.registry[a₀] := by
      change (syn.registry.map (AuxEntryAt.rename ν))[a.val] = _; exact List.getElem_map _
    obtain ⟨row, hrow, hrowNm, np, ni, rec, refl, nst, all, res, idx, hrowK⟩ := hctorRows a₀
    have hrowCl : row.name ∈ coneReach sp before d rs := hrowNm ▸ (hregCl _ (List.getElem_mem a₀.isLt)).1
    exact ⟨row.rename ν, hosts_of_coneReach hH hrow hrowCl,
      by rw [hgetR]; simp [Row.rename, hrowNm, AuxEntryAt.rename, AuxKeyAt.rename],
      np, ni, rec, refl, nst, all.map ν.f, res, idx, by simp [Row.rename, hrowK, Kind.rename, a₀]⟩
  · -- `genSorts`
    intro j
    let j₀ : Fin (memberCountT b syn.registry) := j.cast hm
    have hgsEq : (syn'.genSorts j).family = (syn.genSorts j₀).family.rename ν ∧
        (syn'.genSorts j).recName = (syn.genSorts j₀).recName.rename ν ∧
        (syn'.genSorts j).indices = (syn.genSorts j₀).indices.map (OpenBinderG.rename ν) ∧
        (syn'.genSorts j).ctors.length = (syn.genSorts j₀).ctors.length := by
      refine ⟨rfl, rfl, rfl, ?_⟩
      exact (List.length_map _).trans (List.length_map _)
    obtain ⟨hfam, hrc, hsortOf, hctLen, hctors⟩ := hgenSorts j₀
    refine ⟨?_, ?_, ?_, by
      rw [hgsEq.2.2.2]
      change (syn.genSorts j₀).ctors.length = ctorsOfT (syn.outss.map (List.map (DExpr.rename ν))) j.val
      rw [ctorsOfT_map]; exact hctLen, ?_⟩
    · rw [hgsEq.1]
      have hjv : j₀.val = j.val := rfl
      rw [hjv] at hfam
      simp only [famHead, memberHeadT, BlockDecl.rename, IndDecl.rename, Signature.rename,
        BlockSyn.rename, BlockSyn.keep, Registry.rename, List.length_map, List.getElem_map] at hfam ⊢
      split at hfam
      · simp only [Option.map_some, Option.some.injEq] at hfam; rw [hfam]; simp [*, SessionHead.toGen, GenHead.rename]
      · split at hfam
        · simp only [Option.map_some, Option.some.injEq] at hfam; rw [hfam]; simp [*, SessionHead.toGen, GenHead.rename]
        · simp at hfam
    · rw [hgsEq.2.1]
      have hjv : j₀.val = j.val := rfl
      rw [hjv] at hrc
      simp only [recHead, BlockDecl.rename, IndDecl.rename, Signature.rename,
        BlockSyn.rename, BlockSyn.keep, Registry.rename, List.length_map, List.getElem_map] at hrc ⊢
      split at hrc
      · rename_i hjLt
        simp only [Option.some.injEq] at hrc; rw [hrc]
        simp only [hjLt, ↓reduceDIte, GenHead.rename, Option.some.injEq, GenHead.name.injEq]
        exact hrecPrim ⟨j.val, hjLt⟩
      · split at hrc
        · simp only [Option.some.injEq] at hrc; rw [hrc]; simp [*, GenHead.rename]
        · cases hrc
    · obtain ⟨P', idx', l, hP'fst, hP'first, hidx', htOpen⟩ := hsortOf
      refine ⟨P'.map (OpenBinderT.rename ν), idx'.map (OpenBinderT.rename ν), l, ?_, ?_, ?_, ?_⟩
      · change (P'.map (OpenBinderT.rename ν)).map Prod.fst = (syn.genP.map (OpenBinderG.rename ν)).map Prod.fst
        rw [List.map_map, List.map_map]
        have h1 : Prod.fst ∘ OpenBinderT.rename ν = Prod.fst := funext fun _ => rfl
        have h2 : Prod.fst ∘ OpenBinderG.rename ν = Prod.fst := funext fun _ => rfl
        rw [h1, h2, hP'fst]
      · intro hfirst
        have hP' := hP'first (by simpa [j₀] using hfirst)
        change (P'.map (OpenBinderT.rename ν)).map OpenBinderT.toGen = syn.genP.map (OpenBinderG.rename ν)
        rw [← hP', List.map_map, List.map_map]
        refine List.map_congr_left fun x _ => by simp [OpenBinderT.rename, OpenBinderT.toGen, OpenBinderG.rename, openTerm_toGen_rename]
      · rw [hgsEq.2.2.1, ← hidx', List.map_map, List.map_map]
        refine List.map_congr_left fun x _ => by simp [OpenBinderT.rename, OpenBinderT.toGen, OpenBinderG.rename, openTerm_toGen_rename]
      · rw [← List.map_append]
        exact formerOpensT_rename ν htOpen
    · intro c gc hgc
      let c₀ : Fin (ctorsOfT syn.outss j₀.val) := c.cast (ctorsOfT_map syn.outss (DExpr.rename ν) j.val)
      change (((syn.genSorts j₀).ctors.map (GenCtorT.rename ν)).map fun gc =>
        { gc with ihs := gc.ihs.map fun ih => { ih with target := ih.target.cast hm.symm } })[c.val]? = some gc at hgc
      rw [List.getElem?_map, List.getElem?_map, Option.map_map, Option.map_eq_some_iff] at hgc
      obtain ⟨gc₀, hgc₀, rfl⟩ := hgc
      obtain ⟨hctorHd, hctorOf⟩ := hctors c₀ gc₀ hgc₀
      have hfamRename : ∀ t, famHead (b.rename ν) syn' t = (famHead b syn t).map (GenHead.rename ν) := by
        intro t
        simp only [famHead, memberHeadT, BlockDecl.rename, IndDecl.rename, Signature.rename,
          syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename, List.length_map, List.getElem_map]
        split
        · rfl
        · split <;> rfl
      have hmhRename : ∀ t,
          ((famHead (b.rename ν) syn' t).map (.const · (syn'.universes.map ULevel.param))) =
          ((famHead b syn t).map (.const · (syn.universes.map ULevel.param))).map (GenTerm.rename ν) := by
        intro t
        rw [hfamRename t]
        cases famHead b syn t <;> rfl
      refine ⟨?_, ?_⟩
      · simp only [Function.comp_def, ctorHead, BlockDecl.rename, IndDecl.rename, CtorDecl.rename, Signature.rename,
          syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename, List.length_map, List.getElem_map,
          GenCtorT.rename, c₀, j₀] at hctorHd ⊢
        split at hctorHd
        · rename_i hjLt
          have hjLt' : j.val < b.types.length := by dsimp [Fin.cast] at hjLt; exact hjLt
          simp only [hjLt', ↓reduceDIte, List.getElem?_map, Option.map_map]
          have h1 := congrArg (Option.map (GenHead.rename ν)) hctorHd
          simp only [Option.map_map, Option.map_some] at h1
          dsimp only [Fin.cast] at h1
          have hcomp : (GenHead.rename ν ∘ fun x : CtorDecl => GenHead.name x.sig.name) =
              (fun x : CtorDecl => GenHead.name (ν.f x.sig.name)) := rfl
          rw [hcomp] at h1
          simpa only [GenHead.rename, Function.comp_def] using h1
        · split at hctorHd
          · rename_i hnotLt haLt
            have hnotLt' : ¬ j.val < b.types.length := by dsimp [Fin.cast] at hnotLt; exact hnotLt
            have haLt' : j.val - b.types.length < syn.registry.length := by dsimp [Fin.cast] at haLt; exact haLt
            simp only [hnotLt', ↓reduceDIte, haLt', ↓reduceIte]
            have h1 := congrArg (Option.map (GenHead.rename ν)) hctorHd
            simp only [Option.map_some] at h1
            dsimp only [Fin.cast] at h1
            simpa only [GenHead.rename] using h1
          · cases hctorHd
      · obtain ⟨⟨own, written, stripped, ret, hownP, hrootEq, hforW, hstripEq, hd, hhd, hretSp⟩,
          hexLen, hshLen, hihF, hihAll⟩ := hctorOf
        -- Every `w ∈ written` has all names in `coneReach`:
        have hwritCl : ∀ w ∈ written, ∀ m ∈ w.2.allNames, m ∈ coneReach sp before d rs := by
          intro w hw m hm
          obtain ⟨hownP0, hrootEq0, _, _, _, _, _, _⟩ := hopenCtor j₀ c₀
          have hownLen : own.length = b.params := by
            have hlen1 := congrArg List.length hownP
            simp only [List.length_map] at hlen1
            -- From `hrootEq` and `hrootEq0`, `written` is a list of binders of `expandedRoot`, and
            -- `own.length = syn.genP.length`:
            -- Actually even simpler! `hforW` + `hstripEq` + `hopenCtor`:
            -- Wait: `openTerm_peelPis_bindRaw_allNames` ONLY needs `own.length = b.params`!
            -- Check `own.map Prod.fst = syn.genP.map Prod.fst` AND `(syn.ctorParams j₀ c₀).map Prod.fst = syn.P.map Prod.fst`.
            -- Does `syn.genP.length = syn.P.length`?
            -- Look at `hinstPkg` / `GenerateViewsT` / `RestoreViewsT`? Wait: look at `hihAll`? No, what if `ihs = []`?
            -- Look at `hrootEq`: `syn.expandedRoot j₀ c₀ = bindRaw false own (bindRaw false written ret)`.
            -- And `hopenCtor j₀ c₀`: `syn.expandedRoot j₀ c₀ = bindRaw false (syn.ctorParams j₀ c₀) (bindRaw false (syn.fields j₀ c₀) (syn.ret j₀ c₀))`.
            -- Wait: `hrootEq` has `own.length` `.pi`s + `written.length` `.pi`s, while `hopenCtor` has `b.params` `.pi`s + `(syn.fields j₀ c₀).length` `.pi`s!
            -- And `hexLen` says `(List.ofFn (syn.exits j₀ c₀)).length = gc₀.fields.length`, i.e., `(syn.fields j₀ c₀).length = written.length`!!
            -- AND `syn.ret j₀ c₀` is NOT a `.pi` (its spine head is `.const hd _`), AND `ret` is NOT a `.pi` (its spine head is `hd = .const _ _`)!!
            -- Therefore `own.length + written.length = b.params + (syn.fields j₀ c₀).length`, so `own.length = b.params`!!
            have hpiDepth : ∀ (x0 d0 : Nat) (e0 : OpenTerm),
                openTermPiDepth (e0.mapVars (fun _ i => .bound i) (fun d j => if j = x0 then .bound d else .free j) d0) =
                openTermPiDepth e0 := by
              intro x0 d0 e0
              induction e0 generalizing d0 with
              | pi _ _ _ ihb => exact congrArg (· + 1) (ihb (d0 + 1))
              | free y => dsimp [OpenTermH.mapVars]; split <;> rfl
              | bound _ | sort _ | const _ _ | app _ _ | lam _ _ | letE _ _ _ | proj _ _ _ | natLit _ | strLit _ => rfl
            have hbindDepth : ∀ (l : List OpenBinderT) (u : OpenTerm), (∀ A B, u ≠ .pi A B) →
                openTermPiDepth (OpenTermH.bindRaw false l u) = l.length := by
              intro l; induction l with
              | nil => intro u hu; cases u <;> first | rfl | exact absurd rfl (hu _ _)
              | cons hd tl iht =>
                intro u hu
                change openTermPiDepth (.pi hd.2 ((OpenTermH.bindRaw false tl u).abstractOne hd.1)) = tl.length + 1
                rw [openTermPiDepth]
                exact congrArg (· + 1) ((hpiDepth hd.1 0 _).trans (iht u hu))
            have hpiCount : ∀ (bs : List OpenBinderT) (t : OpenTerm),
                (∀ A B, t ≠ .pi A B) →
                (∀ (bs' : List OpenBinderT) (t' : OpenTerm),
                  (∀ A B, t' ≠ .pi A B) →
                  OpenTermH.bindRaw false bs t = OpenTermH.bindRaw false bs' t' →
                  bs.length = bs'.length) := by
              intro bs t ht bs' t' ht' heq
              have h1 := hbindDepth bs t ht
              have h2 := hbindDepth bs' t' ht'
              rw [← h1, ← h2, heq]
            have hnotPi1 : ∀ A B, ret ≠ .pi A B := by
              intro A B hEq; subst hEq
              simp only [OpenTerm.toGen, OpenTermH.mapHead, OpenTermH.spine, Prod.mk.injEq] at hretSp
              obtain ⟨hd0, hhd0⟩ := Option.map_eq_some_iff.mp hhd
              cases hhd0.2
              exact nomatch hretSp.1
            have hnotPi2 : ∀ A B, syn.ret j₀ c₀ ≠ .pi A B := by
              intro A B hEq
              obtain ⟨_, _, _, hspR, _, _⟩ := hret j₀ c₀
              rw [hEq] at hspR
              simp [OpenTermH.spine] at hspR
            have hbindApp : ∀ (l₁ l₂ : List OpenBinderT) (u : OpenTerm),
                OpenTermH.bindRaw false l₁ (OpenTermH.bindRaw false l₂ u) =
                  OpenTermH.bindRaw false (l₁ ++ l₂) u := by
              intro l₁; induction l₁ with
              | nil => intros; rfl
              | cons x xs _ => intro l₂ u; simp [OpenTermH.bindRaw]
            have htot := hpiCount (own ++ written) ret hnotPi1
              (syn.ctorParams j₀ c₀ ++ syn.fields j₀ c₀) (syn.ret j₀ c₀) hnotPi2
              (by rw [← hbindApp, ← hbindApp, ← hrootEq, ← hrootEq0])
            simp only [List.length_append] at htot
            have hwrLen : written.length = (syn.fields j₀ c₀).length := by
              have h1 := hforW.length_eq
              have h2 := congrArg List.length hstripEq
              simp only [List.length_map] at h2
              simp only [List.length_ofFn] at hexLen
              omega
            have hcpLen : (syn.ctorParams j₀ c₀).length = b.params := by
              have := congrArg List.length hownP0; simp only [List.length_map] at this; exact this.trans hPLen
            omega
          by_cases hregE : syn.registry = []
          · have hexp := (hexpRoot j₀ c₀).1 hregE
            simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hexp
            obtain ⟨ctDecl, ⟨tDecl, htDecl, hctDecl⟩, hEq⟩ := hexp
            have hjLt : j₀.val < b.types.length := by
              cases hget : b.types[j₀.val]? with
              | none => simp [hget] at htDecl
              | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
            have htEq : tDecl = b.types[j₀.val]'hjLt := by
              rw [List.getElem?_eq_getElem hjLt] at htDecl; exact (Option.some.inj htDecl).symm
            subst htEq
            have hcLt : c₀.val < (b.types[j₀.val]'hjLt).ctors.length := by
              cases hget : (b.types[j₀.val]'hjLt).ctors[c₀.val]? with
              | none => simp [hget] at hctDecl
              | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
            have hcEq : ctDecl = (b.types[j₀.val]'hjLt).ctors[c₀.val]'hcLt := by
              rw [List.getElem?_eq_getElem hcLt] at hctDecl; exact (Option.some.inj hctDecl).symm
            subst hcEq
            have hmExp : m ∈ (syn.expandedRoot j₀ c₀).allNames := by
              rw [hrootEq, openTerm_bindRaw_allNames, openTerm_bindRaw_allNames]
              exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, hm⟩))
            rw [← hEq, openTerm_allNames_toOpen] at hmExp
            exact (hdeclCl ⟨j₀.val, hjLt⟩).2 ⟨c₀.val, hcLt⟩ m hmExp
          · obtain ⟨rD, bodyD, hrD, hpeelD, hgetOut⟩ := (hexpRoot j₀ c₀).2 hregE
            obtain ⟨e', hpeelE, he'D⟩ := openTerm_peelPis_of_toClosedDExpr _ hrD hpeelD
            rw [hrootEq] at hpeelE
            obtain ⟨e'', hpeelE'', he''All⟩ := openTerm_peelPis_bindRaw_allNames own
              (OpenTermH.bindRaw false written ret)
            rw [hownLen] at hpeelE''
            have heEq : e' = e'' := Option.some.inj (hpeelE.symm.trans hpeelE'')
            subst heEq
            have hmBody : m ∈ bodyD.allNames := by
              rw [openTerm_toClosedDExpr_allNames he'D, he''All, openTerm_bindRaw_allNames]
              exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨w, hw, hm⟩)
            simp only [Option.bind_eq_some_iff] at hgetOut
            obtain ⟨cts, hcts, hbodyIn⟩ := hgetOut
            exact houtssCl cts (List.mem_of_getElem? hcts) bodyD (List.mem_of_getElem? hbodyIn) m hmBody
        refine ⟨⟨own.map (OpenBinderT.rename ν), written.map (OpenBinderT.rename ν),
            stripped.map (OpenBinderT.rename ν), OpenTerm.rename ν ret,
            by simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, List.map_map, Function.comp_def,
                 OpenBinderT.rename, OpenBinderG.rename] using hownP,
            by change OpenTerm.rename ν (syn.expandedRoot j₀ c₀) = _
               rw [hrootEq, OpenTerm.rename, openTermH_mapHead_bindRaw, openTermH_mapHead_bindRaw]; rfl,
            ?_,
            by simp only [Function.comp_def, ← hstripEq, GenCtorT.rename, List.map_map]
               refine List.map_congr_left fun x _ => by
                 simp [OpenBinderT.rename, OpenBinderT.toGen, OpenBinderG.rename, openTerm_toGen_rename],
            GenTerm.rename ν hd, by
              dsimp only [syn', synK] at hmhRename ⊢
              rw [hmhRename j.val]
              dsimp only at hhd
              have hje : j.val = j₀.val := rfl
              rw [hje, hhd]; rfl, ?_⟩,
          by simpa [Function.comp_def, syn', synK, BlockSyn.rename, BlockSyn.keep, GenCtorT.rename, j₀, c₀] using hexLen,
          by simpa [Function.comp_def, syn', synK, BlockSyn.rename, BlockSyn.keep, GenCtorT.rename, j₀, c₀] using hshLen,
          ?_, ?_⟩
        · -- `List.Forall₂` `UnannotatesT` on `written` / `stripped`
          clear hownP hrootEq hstripEq hretSp hexLen hshLen hihF hihAll
          induction hforW with
          | nil => exact .nil
          | @cons w st ws sts h1 _ ih =>
            refine .cons ⟨h1.1, (unannotatesT_prune_rename hkeepU hkeepB h1.2 (hwritCl w (List.mem_cons_self ..))).2⟩
              (ih fun x hx => hwritCl x (List.mem_cons_of_mem _ hx))
        · rw [openTerm_toGen_rename, GenTerm.rename, openTermH_mapHead_spine, hretSp]
          simp only [Function.comp_def, GenCtorT.rename, List.map_append, openTermH_mapHead_vars]
          rfl
        · -- `ihs.map (·.field.val)` filter equation
          simp only [Function.comp_def, GenCtorT.rename, List.map_map, Fin.val_cast, List.length_map]
          rw [hihF]
          refine List.filter_congr fun g hg => ?_
          have hlenEq : (syn'.fields j c).length = (syn.fields j₀ c₀).length := List.length_map _
          by_cases hgLt : g < (syn.fields j₀ c₀).length
          · have hgLt' : g < (syn'.fields j c).length := hlenEq.symm ▸ hgLt
            dsimp only [syn', synK] at hgLt'
            simp only [List.getElem?_ofFn, hgLt, hgLt', ↓reduceDIte]
            have hcast : ∀ (j' : Fin (memberCountT b syn.registry))
                (c' : Fin (ctorsOfT syn.outss j'.val))
                (g' : Fin (syn.fields j' c').length),
                j'.val = j₀.val → c'.val = c₀.val → g'.val = g →
                syn.exits j' c' g' = syn.exits j₀ c₀ ⟨g, hgLt⟩ := by
              intro j' c' g' hj hc' hg'
              have hjE : j' = j₀ := Fin.ext hj; subst hjE
              have hcE : c' = c₀ := Fin.ext hc'; subst hcE
              exact congrArg (syn.exits j₀ c₀) (Fin.ext hg')
            dsimp only [syn', synK, BlockSyn.rename, BlockSyn.keep]
            conv_rhs => rw [hcast]; any_goals rfl
            cases syn.exits j₀ c₀ ⟨g, hgLt⟩ with
            | ordinary => rfl
            | recursive t idx => cases t <;> rfl
          · have hgLt' : ¬ g < (syn'.fields j c).length := hlenEq.symm ▸ hgLt
            dsimp only [syn', synK] at hgLt'
            simp only [List.getElem?_ofFn, hgLt, hgLt', ↓reduceDIte]
        · -- `∀ ih ∈ gc.ihs`
          intro ih hih
          obtain ⟨ih₁, hih₁, rfl⟩ := List.mem_map.mp hih
          obtain ⟨ih₀, hih₀, rfl⟩ := List.mem_map.mp hih₁
          obtain ⟨t, indices, shape, hex, htgt, hsh, hd', hhd', hopen⟩ := hihAll ih₀ hih₀
          have hexVal : (List.ofFn (syn'.exits j c))[ih₀.field.val]? =
              some (match (FieldExitT.recursive t indices).rename ν with
                | .ordinary => .ordinary
                | .recursive (.inl s) idx => .recursive (.inl (s.cast (by simp [BlockDecl.rename]))) idx
                | .recursive (.inr a) idx => .recursive (.inr (a.cast (by simp [syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename]))) idx) := by
            simp only [List.getElem?_ofFn] at hex ⊢
            split at hex
            · rename_i hlt
              simp only [Option.some.injEq] at hex
              have hlt' : ih₀.field.val < (syn'.fields j c).length := by
                simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, j₀, c₀] using hlt
              dsimp only [syn', synK] at hlt'
              rw [dite_eq_left hlt']
              have hcastEx : ∀ (j' : Fin (memberCountT b syn.registry))
                  (c' : Fin (ctorsOfT syn.outss j'.val))
                  (g' : Fin (syn.fields j' c').length),
                  j'.val = j₀.val → c'.val = c₀.val → g'.val = ih₀.field.val →
                  syn.exits j' c' g' = syn.exits j₀ c₀ ⟨ih₀.field.val, hlt⟩ := by
                intro j' c' g' hj hc' hg'
                have hjE : j' = j₀ := Fin.ext hj; subst hjE
                have hcE : c' = c₀ := Fin.ext hc'; subst hcE
                exact congrArg (syn.exits j₀ c₀) (Fin.ext hg')
              dsimp only [syn', synK, BlockSyn.rename, BlockSyn.keep]
              rw [hcastEx, hex]
              · cases t <;> rfl
              · rfl
              · rfl
              · rfl
            · cases hex
          let t' : Fin (b.rename ν).types.length ⊕ Fin syn'.registry.length :=
            match t with
            | .inl s => .inl (s.cast (by simp [BlockDecl.rename]))
            | .inr a => .inr (a.cast (by simp [syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename]))
          refine ⟨t', indices.map (OpenTerm.rename ν), GenTerm.rename ν shape, ?_, ?_, ?_,
            GenTerm.rename ν hd', ?_, ?_⟩
          · cases t <;> simpa [t', FieldExitT.rename, GenIHT.rename, Fin.val_cast] using hexVal
          · cases t <;> (simp only [t', BlockDecl.rename, Fin.val_cast, List.length_map]; exact htgt)
          · simp only [List.getElem?_ofFn] at hsh ⊢
            split at hsh
            · rename_i hlt
              have hlt' : ih₀.field.val < (syn'.fields j c).length := by
                simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, j₀, c₀] using hlt
              dsimp only [GenIHT.rename, Fin.val_cast, syn', synK] at hlt' ⊢
              simp only [hlt', ↓reduceDIte]
              simp only [Option.some.injEq] at hsh
              have hexEq : syn.exits j₀ c₀ ⟨ih₀.field.val, hlt⟩ = .recursive t indices := by
                simp only [List.getElem?_ofFn, hlt, ↓reduceDIte, Option.some.injEq] at hex; exact hex
              have hcastEx : ∀ (j' : Fin (memberCountT b syn.registry))
                  (c' : Fin (ctorsOfT syn.outss j'.val))
                  (g' : Fin (syn.fields j' c').length),
                  j'.val = j₀.val → c'.val = c₀.val → g'.val = ih₀.field.val →
                  syn.exits j' c' g' = syn.exits j₀ c₀ ⟨ih₀.field.val, hlt⟩ := by
                intro j' c' g' hj hc' hg'
                have hjE : j' = j₀ := Fin.ext hj; subst hjE
                have hcE : c' = c₀ := Fin.ext hc'; subst hcE
                exact congrArg (syn.exits j₀ c₀) (Fin.ext hg')
              have hcastArgs : ∀ (j' : Fin (memberCountT b syn.registry))
                  (c' : Fin (ctorsOfT syn.outss j'.val))
                  (g' : Fin (syn.fields j' c').length),
                  j'.val = j₀.val → c'.val = c₀.val → g'.val = ih₀.field.val →
                  syn.args j' c' g' = syn.args j₀ c₀ ⟨ih₀.field.val, hlt⟩ := by
                intro j' c' g' hj hc' hg'
                have hjE : j' = j₀ := Fin.ext hj; subst hjE
                have hcE : c' = c₀ := Fin.ext hc'; subst hcE
                exact congrArg (syn.args j₀ c₀) (Fin.ext hg')
              have hcastFds : ∀ (j' : Fin (memberCountT b syn.registry))
                  (c' : Fin (ctorsOfT syn.outss j'.val)),
                  j'.val = j₀.val → c'.val = c₀.val →
                  syn.fields j' c' = syn.fields j₀ c₀ := by
                intro j' c' hj hc'
                have hjE : j' = j₀ := Fin.ext hj; subst hjE
                exact congrArg (syn.fields j₀) (Fin.ext hc')
              simp only [BlockSyn.rename, BlockSyn.keep]
              rw [hcastEx, hcastArgs, hexEq]
              rotate_left
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              · rfl
              have htakeF : ∀ (j' : Fin (memberCountT b syn.registry))
                  (c' : Fin (ctorsOfT syn.outss j'.val)),
                  j'.val = j₀.val → c'.val = c₀.val →
                  List.take ih₀.field.val (List.map (OpenBinderT.rename ν) (syn.fields j' c')) =
                    List.take ih₀.field.val (List.map (OpenBinderT.rename ν) (syn.fields j₀ c₀)) :=
                fun j' c' hj hc' => congrArg (List.take _ ∘ List.map (OpenBinderT.rename ν)) (hcastFds j' c' hj hc')
              rw [htakeF]
              rotate_left
              · rfl
              · rfl
              rw [hexEq] at hsh
              cases t with
              | inl s =>
                rw [Option.map_eq_some_iff] at hsh
                obtain ⟨hd1, hhd1, rfl⟩ := hsh
                dsimp only [FieldExitT.rename, Fin.val_cast, famHead]
                have hmhS := hmhRename s.val
                dsimp only [syn', synK, BlockSyn.rename, BlockSyn.keep, famHead] at hmhS
                dsimp only [famHead] at hhd1
                rw [hmhS, hhd1]
                simp only [Option.map_some, Option.some.injEq, recShapeT]
                have htoG : ∀ bs : List OpenBinderT,
                    (bs.map (OpenBinderT.rename ν)).map OpenBinderT.toGen =
                      (bs.map OpenBinderT.toGen).map (OpenBinderG.rename ν) := fun bs => by
                  simp [List.map_map, Function.comp_def, OpenBinderT.rename, OpenBinderT.toGen,
                    OpenBinderG.rename, openTerm_toGen_rename]
                rw [List.map_take, htoG, htoG, htoG, ← List.map_take, ← List.map_append, ← List.map_append]
                have hidxM : (indices.map (OpenTerm.rename ν)).map OpenTerm.toGen =
                    (indices.map OpenTerm.toGen).map (GenTerm.rename ν) := by
                  simp [List.map_map, Function.comp_def, openTerm_toGen_rename]
                have hrenG : OpenBinderG.rename ν = fun b => (b.1, OpenTermH.mapHead (GenHead.rename ν) b.2) := rfl
                have hrenT : GenTerm.rename ν = OpenTermH.mapHead (GenHead.rename ν) := rfl
                rw [hrenG, hidxM, hrenT, ← openTermH_mapHead_vars (GenHead.rename ν), ← List.map_append]
                rw [← openTermH_mapHead_apps (GenHead.rename ν), ← List.map_take]
                exact (openTermH_mapHead_bindRaw (GenHead.rename ν) false _ _).symm
              | inr a =>
                rw [Option.map_eq_some_iff] at hsh
                obtain ⟨hd1, hhd1, rfl⟩ := hsh
                dsimp only [FieldExitT.rename, Fin.val_cast, famHead]
                simp only [BlockDecl.rename, List.length_map]
                have hmhA := hmhRename (b.types.length + a.val)
                dsimp only [syn', synK, BlockSyn.rename, BlockSyn.keep, famHead, BlockDecl.rename] at hmhA
                dsimp only [famHead] at hhd1
                rw [hmhA, hhd1]
                simp only [Option.map_some, Option.some.injEq, recShapeT]
                have htoG : ∀ bs : List OpenBinderT,
                    (bs.map (OpenBinderT.rename ν)).map OpenBinderT.toGen =
                      (bs.map OpenBinderT.toGen).map (OpenBinderG.rename ν) := fun bs => by
                  simp [List.map_map, Function.comp_def, OpenBinderT.rename, OpenBinderT.toGen,
                    OpenBinderG.rename, openTerm_toGen_rename]
                rw [List.map_take, htoG, htoG, htoG, ← List.map_take, ← List.map_append, ← List.map_append]
                have hidxM : (indices.map (OpenTerm.rename ν)).map OpenTerm.toGen =
                    (indices.map OpenTerm.toGen).map (GenTerm.rename ν) := by
                  simp [List.map_map, Function.comp_def, openTerm_toGen_rename]
                have hrenG : OpenBinderG.rename ν = fun b => (b.1, OpenTermH.mapHead (GenHead.rename ν) b.2) := rfl
                have hrenT : GenTerm.rename ν = OpenTermH.mapHead (GenHead.rename ν) := rfl
                rw [hrenG, hidxM, hrenT, ← openTermH_mapHead_vars (GenHead.rename ν), ← List.map_append]
                rw [← openTermH_mapHead_apps (GenHead.rename ν), ← List.map_take]
                exact (openTermH_mapHead_bindRaw (GenHead.rename ν) false _ _).symm
            · cases hsh
          · dsimp only [GenIHT.rename, Fin.val_cast, syn', synK] at hmhRename ⊢
            dsimp only at hhd'
            rw [hmhRename ih₀.target.val, hhd']; rfl
          · dsimp only [Function.comp_def, GenCtorT.rename, GenIHT.rename, Fin.val_cast, syn', synK,
              BlockSyn.rename, BlockSyn.keep, GenTerm.rename]
            have hvars : ∀ bs : List (OpenBinderH GenHead),
                OpenTermH.vars (bs.map (OpenBinderG.rename ν)) =
                (OpenTermH.vars bs).map (OpenTermH.mapHead (GenHead.rename ν)) := fun bs => by
              induction bs with
              | nil => rfl
              | cons b bs _ => simp [OpenTermH.vars, OpenBinderG.rename, OpenTermH.mapHead]
            rw [← List.map_take, hvars, hvars, ← List.map_append,
              ← openTermH_mapHead_openPis (GenHead.rename ν), hopen, Option.map_some,
              openTermH_mapHead_bindRaw (GenHead.rename ν), openTermH_mapHead_apps (GenHead.rename ν),
              List.map_append, openTermH_mapHead_vars (GenHead.rename ν)]
            rfl
  · -- `GenInputWFT`
    exact blockLayoutPos_hosts_genInputWF (ν := ν) keepFn hgenInput _ (fun j c g => by
      by_cases hc : c.val < ctorsOfT ((syn.keep keepFn).rename ν).outss j.val
      · simp only [hc, ↓reduceDIte]
        by_cases hg : g.val < (((syn.keep keepFn).rename ν).fields j ⟨c.val, hc⟩).length
        · simp only [hg, ↓reduceDIte]
          cases ((syn.keep keepFn).rename ν).exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ <;> rfl
        · simp only [hg, ↓reduceDIte]
      · simp only [hc, ↓reduceDIte])
  · -- `RestoreViewsT`, `toMemberT?`, `InstalledPackageT`
    exact blockLayoutPos_hosts_genRestore_pkg keepFn hne ctorNames hrecAux hgenSorts hrest htoMem hinstPkg

private theorem blockLayoutPos_hosts_opened {ν : Renaming} {sp : List Name}
    {before : List Entry} {b : BlockDecl} {syn : BlockSyn b} {rs : List Row}
    (keepFn : Name → Bool)
    (hlay : BlockLayoutPos (logical before) b syn rs)
    (hkeepU : ∀ n ∈ syn.unaryGadgets, n ∈ coneReach sp before (.inductive b.params b.types) rs → keepFn n = true)
    (hkeepB : ∀ n ∈ syn.binaryGadgets, n ∈ coneReach sp before (.inductive b.params b.types) rs → keepFn n = true)
    (hfieldsCl : ∀ j c, ∀ f ∈ syn.fields j c, ∀ m ∈ f.2.allNames,
      m ∈ coneReach sp before (.inductive b.params b.types) rs) :
    let syn' := (syn.keep keepFn).rename ν
    (∀ (s : Fin (b.rename ν).types.length) (c : Fin ((b.rename ν).types[s]).ctors.length),
      syn'.pubRoot s c = (((b.rename ν).types[s]).ctors[c]).sig.type) ∧
    (∀ (j : Fin (memberCountT (b.rename ν) syn'.registry)) (c : Fin (ctorsOfT syn'.outss j.val)),
      (syn'.registry = [] →
        (((b.rename ν).types[j.val]?.bind fun t => t.ctors[c.val]?).map fun ct => ct.sig.type.toOpen) =
          some (syn'.expandedRoot j c)) ∧
      (syn'.registry ≠ [] →
        ∃ rD bodyD,
          OpenTerm.toClosedDExpr (syn'.expandedRoot j c) = some rD ∧
          DExpr.peelPis (b.rename ν).params rD = some bodyD ∧
          (syn'.outss[j.val]?.bind (·[c.val]?)) = some bodyD)) ∧
    syn'.P.length = (b.rename ν).params ∧
    (syn'.P.map Prod.fst).Nodup ∧
    (∀ (s : Fin (b.rename ν).types.length) (c : Fin ((b.rename ν).types[s]).ctors.length),
      (syn'.pubParams s c).map Prod.fst = syn'.P.map Prod.fst ∧
      (syn'.pubRoot s c).toOpen =
        OpenTermH.bindRaw false (syn'.pubParams s c)
          (OpenTermH.bindRaw false (syn'.pubFields s c) (syn'.pubRet s c)) ∧
      (((b.rename ν).types[s]).ctors[c]).fields = (syn'.pubFields s c).length ∧
      (syn'.P.map Prod.fst ++ (syn'.pubFields s c).map Prod.fst).Nodup ∧
      (∀ p ∈ syn'.pubParams s c, p.2.ClosedAt 0) ∧
      (∀ f ∈ syn'.pubFields s c, f.2.ClosedAt 0) ∧
      (syn'.pubRet s c).ClosedAt 0) ∧
    (∀ (j : Fin (memberCountT (b.rename ν) syn'.registry)) (c : Fin (ctorsOfT syn'.outss j.val)),
      OpenedCtorT syn'.unaryGadgets syn'.binaryGadgets (syn'.expandedRoot j c) syn'.P
        (syn'.ctorParams j c) (syn'.fields j c) (syn'.unannotated j c) (syn'.ret j c)) := by
  intro syn'
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hpubRoot,
    hexpRoot, hPLen, hPNd, hpubOpen, hopenCtor, _, _, _, _, _, _⟩ := hlay
  have hm : memberCountT (b.rename ν) syn'.registry = memberCountT b syn.registry := by
    simp [syn', BlockSyn.rename, BlockSyn.keep, memberCountT, BlockDecl.rename, Registry.rename]
  have hc : ∀ j, ctorsOfT syn'.outss j = ctorsOfT syn.outss j :=
    ctorsOfT_map syn.outss (DExpr.rename ν)
  have hp : (b.rename ν).types.length = b.types.length := by simp [BlockDecl.rename]
  have hct : ∀ s : Fin (b.rename ν).types.length,
      ((b.rename ν).types[s]).ctors.length = (b.types[s.cast hp]).ctors.length := fun s => by
    change ((b.types.map (IndDecl.rename ν))[s.val]).ctors.length = (b.types[s.val]).ctors.length
    simp [IndDecl.rename]
  refine ⟨?_, ?_, by simpa [syn', BlockSyn.rename, BlockSyn.keep, BlockDecl.rename] using hPLen,
    by simpa [syn', BlockSyn.rename, BlockSyn.keep, List.map_map, Function.comp_def, OpenBinderT.rename] using hPNd,
    ?_, ?_⟩
  · -- 20. `pubRoot`
    intro s c
    have hgetC : ((b.rename ν).types[s]).ctors[c] = ((b.types[s.cast hp]).ctors[c.cast (hct s)]).rename ν := by
      change ((b.types.map (IndDecl.rename ν))[s.val]'(by simpa [BlockDecl.rename] using s.isLt)).ctors[c.val]'(c.isLt) =
        ((b.types[s.val]'(by simpa [BlockDecl.rename] using s.isLt)).ctors[c.val]'(by
          have h := hct s; have hc0 := c.isLt; simp only [Fin.getElem_fin, Fin.val_cast] at h hc0; omega)).rename ν
      simp [IndDecl.rename]
    change (syn.pubRoot (s.cast hp) (c.cast (hct s))).rename ν = _
    rw [hgetC, hpubRoot (s.cast hp) (c.cast (hct s))]
    rfl
  · -- 21. `expandedRoot`
    intro j c
    let j₀ : Fin (memberCountT b syn.registry) := j.cast hm
    let c₀ : Fin (ctorsOfT syn.outss j₀.val) := c.cast (hc j.val)
    refine ⟨fun hre => ?_, fun hrne => ?_⟩
    · have hre0 : syn.registry = [] := by
        simpa [syn', BlockSyn.rename, BlockSyn.keep, Registry.rename] using hre
      have h1 := (hexpRoot j₀ c₀).1 hre0
      simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at h1
      obtain ⟨ct, ⟨t, ht, hct0⟩, hEq⟩ := h1
      have hjt : (b.rename ν).types[j.val]? = some (t.rename ν) := by
        simp [BlockDecl.rename, List.getElem?_map, show j.val = j₀.val from rfl, ht]
      have hct' : (t.rename ν).ctors[c.val]? = some (ct.rename ν) := by
        simp [IndDecl.rename, List.getElem?_map, show c.val = c₀.val from rfl, hct0]
      change (((b.rename ν).types[j.val]?.bind fun t => t.ctors[c.val]?).map fun ct => ct.sig.type.toOpen) =
        some (OpenTerm.rename ν (syn.expandedRoot j₀ c₀))
      rw [hjt, Option.bind_some, hct', Option.map_some]
      simp only [CtorDecl.rename, Signature.rename, ← openTerm_rename_toOpen, hEq]
    · have hrne0 : syn.registry ≠ [] := fun he => hrne (by simp [syn', BlockSyn.rename, BlockSyn.keep, Registry.rename, he])
      obtain ⟨rD, bodyD, hrD, hpeelD, hget⟩ := (hexpRoot j₀ c₀).2 hrne0
      refine ⟨DExpr.rename ν rD, DExpr.rename ν bodyD,
        by change OpenTerm.toClosedDExpr (OpenTerm.rename ν (syn.expandedRoot j₀ c₀)) = _; rw [openTerm_toClosedDExpr_rename, hrD]; rfl,
        by change DExpr.peelPis b.params (DExpr.rename ν rD) = _; rw [dexpr_rename_peelPis, hpeelD]; rfl, ?_⟩
      simp only [syn', BlockSyn.rename, BlockSyn.keep, List.getElem?_map, Option.bind_eq_some_iff] at hget ⊢
      obtain ⟨cts, hcts, hb⟩ := hget
      exact ⟨cts.map (DExpr.rename ν), by rw [show j.val = j₀.val from rfl, hcts]; rfl,
        by rw [show c.val = c₀.val from rfl, List.getElem?_map, hb]; rfl⟩
  · -- 23. `pubParams`, `pubFields`, `pubRet`
    intro s c
    have hgetC : ((b.rename ν).types[s]).ctors[c] = ((b.types[s.cast hp]).ctors[c.cast (hct s)]).rename ν := by
      change ((b.types.map (IndDecl.rename ν))[s.val]'(by simpa [BlockDecl.rename] using s.isLt)).ctors[c.val]'(c.isLt) =
        ((b.types[s.val]'(by simpa [BlockDecl.rename] using s.isLt)).ctors[c.val]'(by
          have h := hct s; have hc0 := c.isLt; simp only [Fin.getElem_fin, Fin.val_cast] at h hc0; omega)).rename ν
      simp [IndDecl.rename]
    obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hpubOpen (s.cast hp) (c.cast (hct s))
    refine ⟨by simpa [syn', BlockSyn.rename, BlockSyn.keep, List.map_map, Function.comp_def, OpenBinderT.rename] using h1,
      ?_, by rw [hgetC]; simpa [syn', BlockSyn.rename, BlockSyn.keep, CtorDecl.rename] using h3,
      by simpa [syn', BlockSyn.rename, BlockSyn.keep, List.map_map, Function.comp_def, OpenBinderT.rename] using h4,
      fun p hp0 => by obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp0; exact openTermH_closedAt_mapHead _ (h5 p₀ hp₀),
      fun f hf0 => by obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf0; exact openTermH_closedAt_mapHead _ (h6 f₀ hf₀),
      openTermH_closedAt_mapHead _ h7⟩
    change ((syn.pubRoot (s.cast hp) (c.cast (hct s))).rename ν).toOpen =
      OpenTermH.bindRaw false ((syn.pubParams (s.cast hp) (c.cast (hct s))).map (OpenBinderT.rename ν))
        (OpenTermH.bindRaw false ((syn.pubFields (s.cast hp) (c.cast (hct s))).map (OpenBinderT.rename ν))
          (OpenTerm.rename ν (syn.pubRet (s.cast hp) (c.cast (hct s)))))
    rw [← openTerm_rename_toOpen, h2]
    simp only [OpenTerm.rename, openTermH_mapHead_bindRaw]
    rfl
  · -- 24. `OpenedCtorT`
    intro j c
    let j₀ : Fin (memberCountT b syn.registry) := j.cast hm
    let c₀ : Fin (ctorsOfT syn.outss j₀.val) := c.cast (hc j.val)
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hopenCtor j₀ c₀
    refine ⟨by change ((syn.ctorParams j₀ c₀).map (OpenBinderT.rename ν)).map Prod.fst = _; simpa [syn', BlockSyn.rename, BlockSyn.keep, List.map_map, Function.comp_def, OpenBinderT.rename] using h1,
      ?_, by change ((syn.unannotated j₀ c₀).map (OpenTerm.rename ν)).length = ((syn.fields j₀ c₀).map (OpenBinderT.rename ν)).length; simp [h3],
      fun g hu => ?_,
      by change (syn.P.map (OpenBinderT.rename ν)).map Prod.fst ++ ((syn.fields j₀ c₀).map (OpenBinderT.rename ν)).map Prod.fst |>.Nodup; simpa [List.map_map, Function.comp_def, OpenBinderT.rename] using h5,
      fun p hp0 => by obtain ⟨p₀, hp₀, rfl⟩ := List.mem_map.mp hp0; exact openTermH_closedAt_mapHead _ (h6 p₀ hp₀),
      fun f hf0 => by obtain ⟨f₀, hf₀, rfl⟩ := List.mem_map.mp hf0; exact openTermH_closedAt_mapHead _ (h7 f₀ hf₀),
      openTermH_closedAt_mapHead _ h8⟩
    · change OpenTerm.rename ν (syn.expandedRoot j₀ c₀) =
        OpenTermH.bindRaw false ((syn.ctorParams j₀ c₀).map (OpenBinderT.rename ν))
          (OpenTermH.bindRaw false ((syn.fields j₀ c₀).map (OpenBinderT.rename ν))
            (OpenTerm.rename ν (syn.ret j₀ c₀)))
      rw [h2]
      simp only [OpenTerm.rename, openTermH_mapHead_bindRaw]
      rfl
    · have hgLt : g.val < (syn.fields j₀ c₀).length := by
        have h := g.isLt
        change g.val < ((syn.fields j₀ c₀).map (OpenBinderT.rename ν)).length at h
        simpa using h
      have hu0 : g.val < (syn.unannotated j₀ c₀).length := by
        change g.val < ((syn.unannotated j₀ c₀).map (OpenTerm.rename ν)).length at hu
        simpa using hu
      have hstep := unannotatesT_prune_rename (ν := ν) hkeepU hkeepB (h4 ⟨g.val, hgLt⟩ hu0)
        (hfieldsCl j₀ c₀ _ (List.getElem_mem hgLt))
      have hgetF : (syn'.fields j c)[g] = OpenBinderT.rename ν ((syn.fields j₀ c₀)[g.val]'hgLt) := by
        change ((syn.fields j₀ c₀).map (OpenBinderT.rename ν))[g.val] = _; exact List.getElem_map _
      have hgetU : (syn'.unannotated j c)[g.val]'hu = OpenTerm.rename ν ((syn.unannotated j₀ c₀)[g.val]'hu0) := by
        change ((syn.unannotated j₀ c₀).map (OpenTerm.rename ν))[g.val] = _; exact List.getElem_map _
      rw [hgetF, hgetU]
      exact hstep.2

/-- Row-list transport lemma for M6 (`rowsOf_rename`) and M3 (`Checks` via `blockLayoutPos_hosts`).
`syn.keep` drops gadgets/containers outside the cone before renaming by `ν`. -/
theorem blockLayoutPos_rows_rename {sp : List Name} {before : List Entry} {b : BlockDecl}
    {syn : BlockSyn b} {rs : List Row} {rows' : List Row} {ν : Renaming}
    (hlay : BlockLayoutPos (logical before) b syn rs)
    (hH : ∀ r ∈ cone sp before (.inductive b.params b.types) rs, r.rename ν ∈ rows')
    (hrec : RecStable ν rs) :
    BlockLayoutPos rows' (b.rename ν)
      ((syn.keep fun n => (coneClosed sp before (.inductive b.params b.types) rs).contains n).rename ν)
      (rs.map (·.rename ν)) := by
  let d : Decl := .inductive b.params b.types
  have hgo : ∀ (keepFn : Name → Bool),
      (∀ n, keepFn n = true → n ∈ coneReach sp before d rs) →
      (∀ r ∈ logical before, r.name ∈ coneReach sp before d rs → keepFn r.name = true) →
      BlockLayoutPos rows' (b.rename ν) ((syn.keep keepFn).rename ν) (rs.map (·.rename ν)) := by
    intro keepFn hkeepMem hkeepOfRow
    let synK : BlockSyn b := syn.keep keepFn
    let syn' : BlockSyn (b.rename ν) := synK.rename ν
    have hlay0 := hlay
    obtain ⟨hne, hallT, hndU, hpropU, hidxLen, hnonRec, hkFlag, hndRs, hflags, hlenRs,
      hformRs, hctorRs, hgad, hcat, hseedsF, hrq, houtssLen, hprimF, hauxF, hpubRoot,
      hexpRoot, hPLen, hPNd, hpubOpen, hopenCtor, hwalk, hret, hgenRest, hunif, hgrpOrd, hzero⟩ := hlay
    have hm : memberCountT (b.rename ν) syn'.registry = memberCountT b syn.registry := by
      simp [syn', synK, BlockSyn.rename, BlockSyn.keep, memberCountT, BlockDecl.rename, Registry.rename]
    have hc : ∀ j, ctorsOfT syn'.outss j = ctorsOfT syn.outss j :=
      ctorsOfT_map syn.outss (DExpr.rename ν)
    have hp : (b.rename ν).types.length = b.types.length := by simp [BlockDecl.rename]
    have hdeclCl : ∀ s : Fin b.types.length,
        (∀ m ∈ (b.types[s]).sig.type.mentions, m ∈ coneReach sp before d rs) ∧
        ∀ c : Fin (b.types[s]).ctors.length,
          ∀ m ∈ ((b.types[s]).ctors[c]).sig.type.mentions, m ∈ coneReach sp before d rs := by
      intro s
      refine ⟨fun m hm => coneReach_seed ?_, fun c m hm => coneReach_seed ?_⟩
      · apply List.mem_append_left; apply List.mem_append_left
        simp only [d, Decl.mentions, List.mem_flatMap]
        exact ⟨b.types[s], List.getElem_mem s.isLt, List.mem_append_left _ hm⟩
      · apply List.mem_append_left; apply List.mem_append_left
        simp only [d, Decl.mentions, List.mem_flatMap]
        exact ⟨b.types[s], List.getElem_mem s.isLt, List.mem_append_right _
          (List.mem_flatMap.mpr ⟨(b.types[s]).ctors[c], List.getElem_mem c.isLt, hm⟩)⟩
    have hseedsCl : ∀ ss ∈ syn.seeds, ∀ ct ∈ ss, ∀ m ∈ ct.allNames, m ∈ coneReach sp before d rs := by
      have hgoS : ∀ {ts : List IndDecl} {sss : List (List (DExpr SessionHead))},
          (∀ t ∈ ts, ∀ c ∈ t.ctors, ∀ m ∈ c.sig.type.mentions, m ∈ coneReach sp before d rs) →
          List.Forall₂ (fun (i : IndDecl) (ss : List (DExpr SessionHead)) =>
            List.Forall₂ (fun (c : CtorDecl) (seed : DExpr SessionHead) =>
              (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed)
              i.ctors ss) ts sss →
          ∀ ss ∈ sss, ∀ ct ∈ ss, ∀ m ∈ ct.allNames, m ∈ coneReach sp before d rs := by
        intro ts sss hts hF
        induction hF with
        | nil => intro _ h; cases h
        | @cons t ss ts' sss' h1 _ ih =>
          intro ss0 hss0 ct hct m hm0
          rcases List.mem_cons.mp hss0 with rfl | hss'
          · have hsub : ∀ {cs : List CtorDecl} {sds : List (DExpr SessionHead)},
                (∀ c ∈ cs, ∀ m ∈ c.sig.type.mentions, m ∈ coneReach sp before d rs) →
                List.Forall₂ (fun (c : CtorDecl) (seed : DExpr SessionHead) =>
                  (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed) cs sds →
                ∀ sd ∈ sds, ∀ m ∈ sd.allNames, m ∈ coneReach sp before d rs := by
              intro cs sds hcs hFc
              induction hFc with
              | nil => intro _ h; cases h
              | @cons c sd cs' sds' hc1 _ ihc =>
                intro sd0 hsd0 m hm1
                rcases List.mem_cons.mp hsd0 with rfl | hsd'
                · simp only [Option.bind_eq_some_iff] at hc1
                  obtain ⟨d0, hd0, hpeel⟩ := hc1
                  have hm2 := dexpr_peelPis_allNames hpeel m hm1
                  rw [openTerm_toClosedDExpr_allNames hd0, openTerm_allNames_toOpen] at hm2
                  exact hcs c (List.mem_cons_self ..) m hm2
                · exact ihc (fun x hx => hcs x (List.mem_cons_of_mem _ hx)) sd0 hsd' m hm1
            exact hsub (hts t (List.mem_cons_self ..)) h1 ct hct m hm0
          · exact ih (fun x hx => hts x (List.mem_cons_of_mem _ hx)) ss0 hss' ct hct m hm0
      exact hgoS (fun t ht c hc0 m hm0 => by
        obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp ht
        obtain ⟨ci, hci, rfl⟩ := List.mem_iff_getElem.mp hc0
        exact (hdeclCl ⟨s, hs⟩).2 ⟨ci, hci⟩ m hm0) hseedsF
    have hkeepOfS : ∀ n ci, (n, ci) ∈ syn.containers → n ∈ coneReach sp before d rs → keepFn n = true := by
      intro n ci hmem hn
      obtain ⟨hocc, _, _, _, _, _, ⟨rf, hrf, hrfNm, _⟩, _⟩ := hcat.2.2.1 (n, ci) hmem
      exact hrfNm ▸ hkeepOfRow rf hrf (hrfNm.symm ▸ hn)
    obtain ⟨houtssCl, hregCl, hrq'⟩ := replaceQueueAt_prune_rename hcat.1 hkeepOfS
      (fun n ci hmem hn => coneReach_container_entry hcat hmem hn) hrq
      (fun _ h => nomatch h) hseedsCl
    have hkeepU : ∀ n ∈ syn.unaryGadgets, n ∈ coneReach sp before d rs → keepFn n = true := by
      intro n hn hnS
      obtain ⟨r, hr, hrNm, _⟩ := hgad.1 n hn
      exact hrNm ▸ hkeepOfRow r hr (hrNm.symm ▸ hnS)
    have hkeepB : ∀ n ∈ syn.binaryGadgets, n ∈ coneReach sp before d rs → keepFn n = true := by
      intro n hn hnS
      obtain ⟨r, hr, hrNm, _⟩ := hgad.2 n hn
      exact hrNm ▸ hkeepOfRow r hr (hrNm.symm ▸ hnS)
    have hfieldsCl : ∀ j c, ∀ f ∈ syn.fields j c, ∀ m ∈ f.2.allNames, m ∈ coneReach sp before d rs := by
      intro j c f hf m hm0
      obtain ⟨hownP, hrootEq, _, _, _, _, _, _⟩ := hopenCtor j c
      have hownLen : (syn.ctorParams j c).length = b.params := by
        have := congrArg List.length hownP
        simp only [List.length_map] at this
        exact this.trans hPLen
      by_cases hregE : syn.registry = []
      · have hexp := (hexpRoot j c).1 hregE
        simp only [Option.map_eq_some_iff, Option.bind_eq_some_iff] at hexp
        obtain ⟨ctDecl, ⟨tDecl, htDecl, hctDecl⟩, hEq⟩ := hexp
        have hjLt : j.val < b.types.length := by
          cases hget : b.types[j.val]? with
          | none => simp [hget] at htDecl
          | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
        have htEq : tDecl = b.types[j.val]'hjLt := by
          rw [List.getElem?_eq_getElem hjLt] at htDecl; exact (Option.some.inj htDecl).symm
        subst htEq
        have hcLt : c.val < (b.types[j.val]'hjLt).ctors.length := by
          cases hget : (b.types[j.val]'hjLt).ctors[c.val]? with
          | none => simp [hget] at hctDecl
          | some _ => exact (List.getElem?_eq_some_iff.mp hget).1
        have hcEq : ctDecl = (b.types[j.val]'hjLt).ctors[c.val]'hcLt := by
          rw [List.getElem?_eq_getElem hcLt] at hctDecl; exact (Option.some.inj hctDecl).symm
        subst hcEq
        have hmExp : m ∈ (syn.expandedRoot j c).allNames := by
          rw [hrootEq, openTerm_bindRaw_allNames, openTerm_bindRaw_allNames]
          exact List.mem_append_right _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, hm0⟩))
        rw [← hEq, openTerm_allNames_toOpen] at hmExp
        exact (hdeclCl ⟨j.val, hjLt⟩).2 ⟨c.val, hcLt⟩ m hmExp
      · obtain ⟨rD, bodyD, hrD, hpeelD, hgetOut⟩ := (hexpRoot j c).2 hregE
        obtain ⟨e', hpeelE, he'D⟩ := openTerm_peelPis_of_toClosedDExpr _ hrD hpeelD
        rw [hrootEq] at hpeelE
        obtain ⟨e'', hpeelE'', he''All⟩ := openTerm_peelPis_bindRaw_allNames (syn.ctorParams j c)
          (OpenTermH.bindRaw false (syn.fields j c) (syn.ret j c))
        rw [hownLen] at hpeelE''
        have heEq : e' = e'' := Option.some.inj (hpeelE.symm.trans hpeelE'')
        subst heEq
        have hmBody : m ∈ bodyD.allNames := by
          rw [openTerm_toClosedDExpr_allNames he'D, he''All, openTerm_bindRaw_allNames]
          exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨f, hf, hm0⟩)
        simp only [Option.bind_eq_some_iff] at hgetOut
        obtain ⟨cts, hcts, hbodyIn⟩ := hgetOut
        exact houtssCl cts (List.mem_of_getElem? hcts) bodyD (List.mem_of_getElem? hbodyIn) m hmBody
    have ⟨hpubRoot', hexpRoot', hPLen', hPNd', hpubOpen', hopenCtor'⟩ :=
      blockLayoutPos_hosts_opened (ν := ν) keepFn hlay0 hkeepU hkeepB hfieldsCl
    have ⟨hwalk', hret'⟩ := blockLayoutPos_hosts_walk_ret keepFn hlay0 hH hkeepU hkeepB hfieldsCl
    have hgenRest' := blockLayoutPos_hosts_genRestore keepFn hlay0 hH hrec hdeclCl houtssCl hregCl hkeepU hkeepB
    refine ⟨by simp [BlockDecl.rename, hne], ?_, hndU, hpropU,
      by simp [BlockDecl.rename, BlockSyn.rename, BlockSyn.keep, hidxLen],
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      hpubRoot', hexpRoot', hPLen', hPNd', hpubOpen', hopenCtor',
      hwalk', hret', hgenRest', uniformOccsOK_rename (syn := synK) ν hunif,
      groupOrderOK_hosts (syn := synK) hH hgrpOrd (fun a => (hregCl _ (List.getElem_mem a.isLt)).1),
      zeroCheckNestedOK_hosts (syn := synK) hH (by
        have hEq : ∀ (s₁ s₂ : BlockSyn b),
            s₁.registry = s₂.registry → s₁.outss = s₂.outss → s₁.resultLevel = s₂.resultLevel →
            ZeroCheckNestedOK (logical before) b s₁ → ZeroCheckNestedOK (logical before) b s₂ := by
          intro s₁ s₂ h1 h2 h3 hz
          cases s₁; cases s₂; dsimp only at h1 h2 h3; subst h1; subst h2; subst h3
          obtain ⟨gp, pos, hg⟩ := hz
          refine ⟨gp, pos, fun hpre g => ?_⟩
          obtain ⟨tC, tS, tO, tR, tP, tL, hlen, hf, hcat, hrq, famAux, hfam, hdep⟩ := hg hpre g
          refine ⟨tC, tS, tO, tR, tP, tL, hlen, hf, hcat, hrq, famAux, hfam, ?_⟩
          intro mem e hme
          dsimp only
          intro c tCt bCt ht hb k tDom bDom htd hbd a' hment
          cases mem with
          | inl s => exact hdep (.inl s) e hme c tCt bCt ht hb k tDom bDom htd hbd a' (by convert hment)
          | inr τ => exact hdep (.inr τ) e hme c tCt bCt ht hb k tDom bDom htd hbd a' (by convert hment)
        exact hEq syn synK rfl rfl rfl hzero)
        (fun a => (hregCl _ (List.getElem_mem a.isLt)).1)⟩
    · -- 2. `∀ i ∈ (b.rename ν).types, ...`
      intro i hi
      obtain ⟨i₀, hi₀, rfl⟩ := List.mem_map.mp hi
      obtain ⟨hu, hp0, hcs⟩ := hallT i₀ hi₀
      refine ⟨hu, hp0, fun c hc0 => ?_⟩
      obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc0
      exact hcs c₀ hc₀
    · -- 6. `syn'.recursive = false → ...`
      intro hnr
      obtain ⟨hregE, hexAll⟩ := hnonRec hnr
      refine ⟨by simp [BlockSyn.rename, BlockSyn.keep, Registry.rename, hregE], fun j c g => ?_⟩
      simp only [BlockSyn.rename, BlockSyn.keep, hexAll]
      rfl
    · -- 7. `syn'.kFlag = true ↔ ...`
      refine hkFlag.trans ⟨?_, ?_⟩
      · rintro ⟨hm1, hres0, j, c, hct1, hfe⟩
        refine ⟨hm.trans hm1, hres0, j.cast hm.symm, c.cast (hc j.val).symm,
          (hc j.val).trans hct1, ?_⟩
        dsimp only [syn', synK, BlockSyn.rename, BlockSyn.keep]
        have hfeq : ∀ (j' : Fin (memberCountT b syn.registry)) (c' : Fin (ctorsOfT syn.outss j'.val)),
            j'.val = j.val → c'.val = c.val → syn.fields j' c' = syn.fields j c := by
          intro j' c' hj' hc'
          have hjE : j' = j := Fin.ext hj'
          cases hjE
          exact congrArg (syn.fields j) (Fin.ext hc')
        rw [hfeq]
        · rw [hfe]; rfl
        · rfl
        · rfl
      · rintro ⟨hm1, hres0, j, c, hct1, hfe⟩
        refine ⟨hm.symm.trans hm1, hres0, j.cast hm, c.cast (hc j.val),
          (hc j.val).symm.trans hct1, ?_⟩
        change ((syn.fields (j.cast hm) (c.cast (hc j.val))).map (OpenBinderT.rename ν)) = [] at hfe
        simpa using hfe
    · -- 8. `(rs'.map (·.name)).Nodup`
      exact (by simpa [List.map_map, Function.comp_def, Row.rename] using hndRs.map ν.inj :
        ((rs.map (·.rename ν)).map (·.name)).Nodup)
    · -- 9. `∀ r ∈ rs', r.unsafeFlag = false ∧ r.partialFlag = false`
      intro r hr; obtain ⟨r₀, hr₀, rfl⟩ := List.mem_map.mp hr; exact hflags r₀ hr₀
    · -- 10. `rs'.length = ...`
      rw [totalCtorsT_rename]
      simp [BlockSyn.rename, BlockSyn.keep, BlockDecl.rename, memberCountT, Registry.rename, hlenRs]
    · -- 11. Former rows
      intro s
      obtain ⟨r, hr, hsig, idxL, hidx, hrk⟩ := hformRs (s.cast hp)
      have hget : (b.rename ν).types[s] = (b.types[s.cast hp]).rename ν := by
        change (b.types.map (IndDecl.rename ν))[s.val] = _; exact List.getElem_map _
      refine ⟨r.rename ν, by simp only [List.getElem?_map, show s.val = (s.cast hp).val from rfl, hr, Option.map_some], ?_, idxL, hidx, ?_⟩
      · rw [hget]
        exact ⟨by simp only [IndDecl.rename, Signature.rename, Row.rename]; exact congrArg ν.f hsig.1,
          by simp only [IndDecl.rename, Signature.rename, Row.rename]; exact hsig.2.1,
          by simp only [IndDecl.rename, Signature.rename, Row.rename]; exact congrArg (Term.rename ν) hsig.2.2⟩
      · rw [hget]
        simp only [Row.rename, hrk, Kind.rename, BlockDecl.rename, IndDecl.rename, Signature.rename,
          CtorDecl.rename, List.map_map, BlockSyn.rename, BlockSyn.keep, Registry.rename, List.length_map]
        rfl
    · -- 12. Constructor rows
      have hflatEq : ∀ ts : List IndDecl,
          ((ts.map (IndDecl.rename ν)).flatMap fun i => i.ctors.map (i, ·)) =
          (ts.flatMap fun i => i.ctors.map (i, ·)).map (fun p => (p.1.rename ν, p.2.rename ν)) := by
        intro ts
        induction ts with
        | nil => rfl
        | cons t ts ih =>
          simp only [List.map_cons, List.flatMap_cons, List.map_append, ih]
          congr 1; simp [IndDecl.rename, List.map_map, Function.comp_def]
      have htakeEq : (((rs.map (·.rename ν)).drop (b.rename ν).types.length).take (totalCtorsT (b.rename ν))) =
          ((rs.drop b.types.length).take (totalCtorsT b)).map (·.rename ν) := by
        rw [totalCtorsT_rename]
        simp [BlockDecl.rename, List.map_drop, List.map_take]
      rw [htakeEq, show (b.rename ν).types = b.types.map (IndDecl.rename ν) from rfl, hflatEq b.types]
      have hmapF : ∀ {l₁ : List (IndDecl × CtorDecl)} {l₂ : List Row},
          List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
            SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name b.params ic.2.fields) l₁ l₂ →
          List.Forall₂ (fun (ic : IndDecl × CtorDecl) (r : Row) =>
            SigEq ic.2.sig r ∧ r.kind = .ctor ic.1.sig.name (b.rename ν).params ic.2.fields)
            (l₁.map fun p => (p.1.rename ν, p.2.rename ν)) (l₂.map (·.rename ν)) := by
        intro l₁ l₂ h
        induction h with
        | nil => exact .nil
        | cons hhd _ ih =>
          exact .cons ⟨⟨by simp [CtorDecl.rename, Signature.rename, Row.rename, hhd.1.1],
            by simp [CtorDecl.rename, Signature.rename, Row.rename, hhd.1.2.1],
            by simp [CtorDecl.rename, Signature.rename, Row.rename, hhd.1.2.2]⟩,
            by simp [Row.rename, hhd.2, Kind.rename, IndDecl.rename, CtorDecl.rename, Signature.rename,
              BlockDecl.rename]⟩ ih
      exact hmapF hctorRs
    · -- 13. `GadgetsOK`
      refine ⟨fun n' hn' => ?_, fun n' hn' => ?_⟩
      · obtain ⟨n, hnF, rfl⟩ := List.mem_map.mp hn'
        obtain ⟨hn, hkeep⟩ := List.mem_filter.mp hnF
        obtain ⟨r, hr, hrNm, hrU, hrP, p, h, hrPs, hrK⟩ := hgad.1 n hn
        exact ⟨r.rename ν, hosts_of_coneReach hH hr (hrNm ▸ hkeepMem n hkeep),
          by simp [Row.rename, hrNm], hrU, hrP, p, h, hrPs, by simp [Row.rename, hrK, Kind.rename, Term.rename]⟩
      · obtain ⟨n, hnF, rfl⟩ := List.mem_map.mp hn'
        obtain ⟨hn, hkeep⟩ := List.mem_filter.mp hnF
        obtain ⟨r, hr, hrNm, hrU, hrP, p, A, h, hrPs, hrK⟩ := hgad.2 n hn
        exact ⟨r.rename ν, hosts_of_coneReach hH hr (hrNm ▸ hkeepMem n hkeep),
          by simp [Row.rename, hrNm], hrU, hrP, p, A.rename ν, h, hrPs, by simp [Row.rename, hrK, Kind.rename, Term.rename]⟩
    · -- 14. `ContainerCatalogueT`
      have hpMap : (b.rename ν).types.map (·.sig.name) = (b.types.map (·.sig.name)).map ν.f := by
        simp [BlockDecl.rename, IndDecl.rename, Signature.rename, List.map_map, Function.comp_def]
      rw [hpMap]
      exact containerCatalogueT_prune_rename keepFn hH hcat hkeepMem hkeepOfRow hseedsCl
    · -- 15. `List.Forall₂` seeds
      dsimp only [syn', synK, BlockSyn.rename, BlockSyn.keep, BlockDecl.rename]
      have hgoCtors : ∀ {cs : List CtorDecl} {sds : List (DExpr SessionHead)},
          List.Forall₂ (fun c seed => (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed) cs sds →
          List.Forall₂ (fun c seed => (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed)
            (cs.map (CtorDecl.rename ν)) (sds.map (DExpr.rename ν)) := by
        intro cs sds hF
        induction hF with
        | nil => exact .nil
        | cons hc0 _ ihc =>
          refine .cons ?_ ihc
          simp only [CtorDecl.rename, Signature.rename, ← openTerm_rename_toOpen, openTerm_toClosedDExpr_rename]
          cases htc : OpenTerm.toClosedDExpr _ with
          | none => simp [htc] at hc0
          | some d0 =>
            simp only [htc, Option.bind_some] at hc0
            simp only [Option.map_some, Option.bind_some, dexpr_rename_peelPis, hc0, Option.map_some]
      have hgoSeeds : ∀ {ts : List IndDecl} {sds : List (List (DExpr SessionHead))},
          List.Forall₂ (fun i ss =>
            List.Forall₂ (fun c seed => (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed)
              i.ctors ss) ts sds →
          List.Forall₂ (fun i ss =>
            List.Forall₂ (fun c seed => (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed)
              i.ctors ss) (ts.map (IndDecl.rename ν)) (sds.map (·.map (DExpr.rename ν))) := by
        intro ts sds hF
        induction hF with
        | nil => exact .nil
        | cons h1 _ ih => exact .cons (hgoCtors h1) ih
      exact hgoSeeds hseedsF
    · -- 16. `ReplaceQueueAt`
      have hpMap : ((b.rename ν).types.map (·.sig.name)).map SessionHead.name =
          ((b.types.map (·.sig.name)).map ν.f).map SessionHead.name := by
        simp [BlockDecl.rename, IndDecl.rename, Signature.rename, List.map_map, Function.comp_def]
      rw [hpMap]
      exact hrq'
    · -- 17. `syn'.outss.length`
      simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, BlockDecl.rename, memberCountT, Registry.rename] using houtssLen
    · -- 18. Primary formers
      intro s
      obtain ⟨har, hfm⟩ := hprimF (s.cast hp)
      have hget : (b.rename ν).types[s] = (b.types[s.cast hp]).rename ν := by
        change (b.types.map (IndDecl.rename ν))[s.val] = _; exact List.getElem_map _
      refine ⟨by rw [hget]; exact har, ?_⟩
      rw [hget]
      change OpenTerm.rename ν (syn.former _) = _
      have hfm' : ∀ x : Fin (memberCountT b syn.registry), x.val = s.val →
          syn.former x = (b.types[s.cast hp]).sig.type.toOpen := fun x hx =>
        (congrArg syn.former (Fin.ext hx)).trans hfm
      exact (congrArg (OpenTerm.rename ν) (hfm' _ rfl)).trans
        (by simp only [IndDecl.rename, Signature.rename, ← openTerm_rename_toOpen])
    · -- 19. Auxiliary formers
      intro a
      let a₀ : Fin syn.registry.length := ⟨a.val, by simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, Registry.rename] using a.isLt⟩
      have hgetR : syn'.registry[a] = AuxEntryAt.rename ν syn.registry[a₀] := by
        change (syn.registry.map (AuxEntryAt.rename ν))[a.val] = _; exact List.getElem_map _
      obtain ⟨r, hr, hrNm, np, ni, cs, rec, refl, nst, all, res, idx, hrK, har,
        fD, rD, peeled, copied, hfD, hrD, hpeel, hcopy, hfPeel⟩ := hauxF a₀
      have hrCl : r.name ∈ coneReach sp before d rs := hrNm ▸ (hregCl _ (List.getElem_mem a₀.isLt)).1
      refine ⟨r.rename ν, hosts_of_coneReach hH hr hrCl,
        by rw [hgetR]; simp [Row.rename, hrNm, AuxEntryAt.rename, AuxKeyAt.rename],
        np, ni, cs.map ν.f, rec, refl, nst, all.map ν.f, res, idx,
        by simp [Row.rename, hrK, Kind.rename],
        by simpa [syn', synK, BlockSyn.rename, BlockSyn.keep, BlockDecl.rename, a₀] using har,
        DExpr.rename ν fD, DExpr.rename ν rD, DExpr.rename ν peeled, DExpr.rename ν copied, ?_, ?_, ?_, ?_, ?_⟩
      · have h1 : ∀ (x : Fin (memberCountT b syn.registry)), x.val = b.types.length + a₀.val →
            (OpenTerm.rename ν (syn.former x)).toClosedDExpr = some (DExpr.rename ν fD) := by
          intro x hx
          have hx' : x = Fin.natAdd b.types.length a₀ := Fin.ext (hx.trans (Fin.val_natAdd ..).symm)
          rw [hx', openTerm_toClosedDExpr_rename, hfD]; rfl
        exact h1 _ (show ((Fin.natAdd (b.types.map (IndDecl.rename ν)).length a).val) = b.types.length + a.val by
          simp [Fin.natAdd])
      · simp only [Row.rename, ← openTerm_rename_toOpen, openTerm_toClosedDExpr_rename, hrD, Option.map_some]
      · rw [dexpr_rename_peelPis, hpeel]; rfl
      · rw [hgetR]; simp only [Row.rename, AuxEntryAt.rename, AuxKeyAt.rename]
        rw [dexpr_rename_copyLevels, hcopy]; rfl
      · rw [hgetR]; simp only [BlockDecl.rename, AuxEntryAt.rename, AuxKeyAt.rename]
        rw [dexpr_rename_peelPis, hfPeel, Option.map_some, dexpr_rename_instTerms]
  exact hgo (fun n => (coneClosed sp before d rs).contains n)
    (fun n hn => mem_coneReach_of_mem_coneClosed (List.contains_iff_mem.mp hn))
    (fun r hr hrS => List.contains_iff_mem.mpr (mem_coneClosed_of_row_mem_coneReach hr hrS))

/-- Host-transport corollary for M3 (`Checks` on an inductive block) at `rows' := P.rows`. -/
theorem blockLayoutPos_hosts {sp : List Name} {before : List Entry} {b : BlockDecl}
    {syn : BlockSyn b} {rs : List Row}
    (hlay : BlockLayoutPos (logical before) b syn rs) :
    ∀ (P : Pred) (ν : Renaming),
      Hosts P ν (cone sp before (.inductive b.params b.types) rs) →
      RecStable ν rs →
      BlockLayoutPos P.rows (b.rename ν)
        ((syn.keep fun n => (coneClosed sp before (.inductive b.params b.types) rs).contains n).rename ν)
        (rs.map (·.rename ν)) :=
  fun _ _ hH hrec => blockLayoutPos_rows_rename hlay hH hrec

end Model
