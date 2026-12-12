module

public import LeapRefinement.Session.Step

/-!
# Catalogue bookkeeping for `declare`

How the journal's installed keys classify a submission as fresh or duplicate, and how a fresh
submission's physical delta extends the catalogue.
-/

@[expose] public section

open Aeneas Aeneas.Std

namespace Leap.EndStatement

theorem lookupEntries_eq_nil {ij : InputJournal} {names : List U32} :
    lookupEntries ij names = [] ↔ ∀ n ∈ names, ∀ e ∈ ij.installedKeys, e.key ≠ n := by
  simp only [lookupEntries, List.filterMap_eq_nil_iff, List.find?_eq_none, beq_iff_eq]

theorem mem_lookupEntries {ij : InputJournal} {names : List U32} {e : InstalledEntry}
    (h : e ∈ lookupEntries ij names) : e ∈ ij.installedKeys := by
  simp only [lookupEntries, List.mem_filterMap] at h
  obtain ⟨_, _, hf⟩ := h
  exact List.mem_of_find?_eq_some hf

theorem lookupEntries_map_key {ij : InputJournal} {names : List U32}
    (h : ∀ n ∈ names, ∃ e ∈ ij.installedKeys, e.key = n) :
    (lookupEntries ij names).map InstalledEntry.key = names := by
  induction names with
  | nil => rfl
  | cons n ns ih =>
    simp only [lookupEntries, List.filterMap_cons] at ih ⊢
    have ih' := ih (fun m hm => h m (List.mem_cons_of_mem _ hm))
    cases hf : ij.installedKeys.find? (fun e => e.key == n) with
    | none =>
      obtain ⟨e, he, hk⟩ := h n List.mem_cons_self
      rw [List.find?_eq_none] at hf
      exact absurd (beq_iff_eq.mpr hk) (hf e he)
    | some e =>
      have hk := List.find?_some hf
      simp only [beq_iff_eq] at hk
      simp [ih', hk]

theorem freshRowEntries_map_key (e i : Nat) (rows : List (U32 × Kernel.env.Decl)) :
    (freshRowEntries e i rows).map InstalledEntry.key = rows.map Prod.fst := by
  simp only [freshRowEntries, List.map_map]
  conv_rhs => rw [← List.zipIdx_map_fst 0 rows]
  rw [List.map_map]
  rfl

theorem mem_freshRowEntries {e i : Nat} {rows : List (U32 × Kernel.env.Decl)} {x : InstalledEntry}
    (h : x ∈ freshRowEntries e i rows) :
    ∃ pos, rows[pos]? = some (x.key, x.decl) ∧ x.occ = { epoch := e, eventIdx := i, rowInBlock := pos } ∧
      x.settled = false := by
  simp only [freshRowEntries, List.mem_map] at h
  obtain ⟨⟨⟨k, d⟩, pos⟩, hm, rfl⟩ := h
  exact ⟨pos, List.mem_zipIdx_iff_getElem?.mp hm, rfl, rfl⟩

theorem mem_freshRowEntries_of_mem {e i : Nat} {rows : List (U32 × Kernel.env.Decl)}
    {r : U32 × Kernel.env.Decl} (h : r ∈ rows) :
    ∃ x ∈ freshRowEntries e i rows, x.key = r.1 ∧ x.decl = r.2 := by
  obtain ⟨pos, hpos⟩ := List.getElem?_of_mem h
  let x : InstalledEntry :=
    ⟨r.1, ⟨e, i, pos⟩, false, r.2⟩
  refine ⟨x, ?_, rfl, rfl⟩
  simp only [freshRowEntries, List.mem_map]
  exact ⟨(r, pos), List.mem_zipIdx_iff_getElem?.mpr hpos, rfl⟩

/-- Every installed key of a coupled input is a settled row of `H` or a pending row of `Q`. -/
theorem entryStatus_of_mem {H : HistoryCut} {Q : List SubmittedRecord} {e : InstalledEntry}
    (he : e ∈ cutInstalledEntries H ++ pendingEntries Q) : EntryStatusInCut H Q e := by
  rcases List.mem_append.mp he with he | he
  · simp only [cutInstalledEntries, List.mem_map] at he
    obtain ⟨⟨k, o, d, a⟩, hm, rfl⟩ := he
    exact ⟨a, hm⟩
  · simp only [pendingEntries, List.mem_flatMap] at he
    obtain ⟨q, hq, hx⟩ := he
    obtain ⟨pos, hpos, hocc, hset⟩ := mem_freshRowEntries hx
    unfold EntryStatusInCut
    rw [hset]
    exact ⟨q, hq, pos, hpos, hocc⟩

/-- Rows the delta does not name keep their lookup. -/
theorem MapDeltaMatches.unchanged {m m' : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)}
    {installed : List (U32 × Kernel.env.Decl)} {removed : List U32}
    (hd : MapDeltaMatches m m' installed removed) {k : U32}
    (hi : k ∉ installed.map Prod.fst) (hr : k ∉ removed) :
    lookupDeclInMap m' k = lookupDeclInMap m k := by
  by_contra hne
  rcases hd.2.2.2.2.2 k hne with ⟨d, _, hmem⟩ | ⟨_, hmem⟩
  · exact hi (List.mem_map.mpr ⟨(k, d), hmem, rfl⟩)
  · exact hr hmem

theorem MapDeltaMatches.same {m m' : Kernel.storage.Map U32 (alloc.sync.Arc Kernel.env.Decl)}
    (hd : MapDeltaMatches m m' List.nil List.nil) (k : U32) : lookupDeclInMap m' k = lookupDeclInMap m k :=
  hd.unchanged (by simp) (by simp)

/-- A fresh delta at absent keys extends the catalogue by its rows. -/
theorem PhysicalCatalogueEq.extend {inp inp' : Kernel.parse.Input} {ks : List InstalledEntry}
    {installed : List (U32 × Kernel.env.Decl)} {e i : Nat}
    (h : PhysicalCatalogueEq inp ks)
    (hd : MapDeltaMatches inp.env.decls inp'.env.decls installed List.nil)
    (hfresh : ∀ r ∈ installed, lookupDeclInMap inp.env.decls r.1 = Result.ok none) :
    PhysicalCatalogueEq inp' (ks ++ freshRowEntries e i installed) := by
  obtain ⟨hnd, hin, hout⟩ := h
  have hnotin : ∀ x ∈ ks, x.key ∉ installed.map Prod.fst := by
    intro x hx hm
    obtain ⟨r, hr, hrk⟩ := List.mem_map.mp hm
    have h1 := hin x hx
    rw [← hrk, hfresh r hr] at h1
    exact absurd (Result.ok_injective h1) (by simp)
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, freshRowEntries_map_key, List.nodup_append]
    refine ⟨hnd, hd.1, ?_⟩
    intro a ha b hb hab
    subst hab
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp ha
    exact hnotin x hx hb
  · intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · rw [hd.unchanged (hnotin x hx) (by simp)]
      exact hin x hx
    · obtain ⟨pos, hpos, _, _⟩ := mem_freshRowEntries hx
      exact (hd.2.2.2.1 _ (List.mem_of_getElem? hpos)).1
  · intro k d hk
    by_cases hsame : lookupDeclInMap inp'.env.decls k = lookupDeclInMap inp.env.decls k
    · obtain ⟨x, hx, h1, h2⟩ := hout k d (hsame ▸ hk)
      exact ⟨x, List.mem_append_left _ hx, h1, h2⟩
    · rcases hd.2.2.2.2.2 k hsame with ⟨d', hd', hmem⟩ | ⟨hnone, _⟩
      · rw [hk] at hd'
        have hdd := Result.ok_injective hd'
        simp only [Option.some.injEq] at hdd
        subst hdd
        obtain ⟨x, hx, h1, h2⟩ := mem_freshRowEntries_of_mem (e := e) (i := i) hmem
        exact ⟨x, List.mem_append_right _ hx, h1, h2⟩
      · rw [hk] at hnone
        exact absurd (Result.ok_injective hnone) (by simp)

end Leap.EndStatement
