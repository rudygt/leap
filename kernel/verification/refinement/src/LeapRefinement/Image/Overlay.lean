module

public import LeapRefinement.Image.Catalogue

/-!
# The overlay of a mapped catalogue across installs

A step whose declaration map changes by a delta (`MapDeltaMatches`) keeps the mapped description of
its input, with the delta appended to the overlay: a put for each installed row, then an erase for
each removed key (`CatalogueEqAt.delta`). A step that keeps every lookup keeps the description
(`CatalogueEqAt.same`).
-/

@[expose] public section

namespace Leap.Image

open Aeneas Aeneas.Std Result Leap.EndStatement

/-- The updates of a delta: a put for each installed row, then an erase for each removed key. -/
def deltaUpdates (installed : List (U32 × Kernel.env.Decl)) (removed : List U32) :
    List (Update Kernel.env.Decl) :=
  installed.map (fun p => .put p.1 p.2) ++ removed.map .erase

/-- One update of an overlay, read at `k`. -/
def ovStep {α : Type} (k : U32) (old : Readback α) : Update α → Readback α
  | .put k' row => if k' = k then .present row else old
  | .erase k' => if k' = k then .absent else old

theorem evalOverlay_eq {α : Type} (base : U32 → Readback α) (l : List (Update α)) (k : U32) :
    evalOverlay base l k = l.foldl (ovStep k) (base k) := by
  unfold evalOverlay
  congr 1

theorem evalOverlay_append {α : Type} (base : U32 → Readback α) (a b : List (Update α)) (k : U32) :
    evalOverlay base (a ++ b) k = b.foldl (ovStep k) (evalOverlay base a k) := by
  rw [evalOverlay_eq, evalOverlay_eq, List.foldl_append]

/-- Updates at other keys leave a key's value. -/
theorem foldl_other {α : Type} (k : U32) :
    ∀ (l : List (Update α)) (v : Readback α),
      (∀ c ∈ l, match c with | .put k' _ => k' ≠ k | .erase k' => k' ≠ k) →
      l.foldl (ovStep k) v = v
  | [], _, _ => rfl
  | c :: l, v, h => by
    simp only [List.foldl_cons]
    have rest := fun w => foldl_other k l w (fun c' hc' => h c' (by simp [hc']))
    cases c with
    | put k' row =>
      have hc : k' ≠ k := h (.put k' row) (by simp)
      simp only [ovStep, hc, ↓reduceIte]
      exact rest v
    | erase k' =>
      have hc : k' ≠ k := h (.erase k') (by simp)
      simp only [ovStep, hc, ↓reduceIte]
      exact rest v

theorem ValidOverlay.append {base : U32 → Readback Kernel.env.Decl} :
    ∀ (pre a b : List (Update Kernel.env.Decl)),
      ValidOverlay base pre a → ValidOverlay base (pre ++ a) b → ValidOverlay base pre (a ++ b)
  | _, [], _, _, hb => by simpa using hb
  | pre, .put k row :: a, b, ha, hb => by
    obtain ⟨hk, ha⟩ := ha
    exact ⟨hk, ValidOverlay.append (pre ++ [.put k row]) a b ha (by simpa [List.append_assoc] using hb)⟩
  | pre, .erase k :: a, b, ha, hb => by
    obtain ⟨hk, ha⟩ := ha
    exact ⟨hk, ValidOverlay.append (pre ++ [.erase k]) a b ha (by simpa [List.append_assoc] using hb)⟩


theorem puts_absent {α : Type} (k : U32) :
    ∀ (l : List (U32 × α)) (v : Readback α), k ∉ l.map Prod.fst →
      (l.map fun p => Update.put p.1 p.2).foldl (ovStep k) v = v
  | [], _, _ => rfl
  | p :: l, v, h => by
    simp only [List.map_cons, List.foldl_cons, List.mem_cons, not_or] at h ⊢
    have hp : p.1 ≠ k := fun e => h.1 e.symm
    simp only [ovStep, hp, ↓reduceIte]
    exact puts_absent k l v h.2

theorem puts_at {α : Type} (k : U32) (d : α) :
    ∀ (l : List (U32 × α)) (v : Readback α), (l.map Prod.fst).Nodup → (k, d) ∈ l →
      (l.map fun p => Update.put p.1 p.2).foldl (ovStep k) v = .present d
  | [], _, _, h => by simp at h
  | p :: l, v, hnd, h => by
    simp only [List.map_cons, List.foldl_cons, List.nodup_cons] at hnd ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp only [ovStep, ↓reduceIte]
      exact puts_absent k l _ hnd.1
    · have hp : p.1 ≠ k := fun e => hnd.1 (e ▸ List.mem_map.mpr ⟨(k, d), h, rfl⟩)
      simp only [ovStep, hp, ↓reduceIte]
      exact puts_at k d l v hnd.2 h

theorem erases_absent {α : Type} (k : U32) :
    ∀ (l : List U32) (v : Readback α), k ∉ l → (l.map Update.erase).foldl (ovStep k) v = v
  | [], _, _ => rfl
  | k' :: l, v, h => by
    simp only [List.map_cons, List.foldl_cons, List.mem_cons, not_or] at h ⊢
    have hp : k' ≠ k := fun e => h.1 e.symm
    simp only [ovStep, hp, ↓reduceIte]
    exact erases_absent k l v h.2

theorem erases_at {α : Type} (k : U32) :
    ∀ (l : List U32) (v : Readback α), l.Nodup → k ∈ l → (l.map Update.erase).foldl (ovStep k) v = .absent
  | [], _, _, h => by simp at h
  | k' :: l, v, hnd, h => by
    simp only [List.map_cons, List.foldl_cons, List.nodup_cons] at hnd ⊢
    rcases List.mem_cons.mp h with rfl | h
    · simp only [ovStep, ↓reduceIte]
      exact erases_absent k l _ hnd.1
    · have hp : k' ≠ k := fun e => hnd.1 (e ▸ h)
      simp only [ovStep, hp, ↓reduceIte]
      exact erases_at k l v hnd.2 h

theorem valid_puts {base : U32 → Readback Kernel.env.Decl} :
    ∀ (pre : List (Update Kernel.env.Decl)) (l : List (U32 × Kernel.env.Decl)),
      (∀ p ∈ l, p.2.«name» = p.1) → ValidOverlay base pre (l.map fun p => Update.put p.1 p.2)
  | _, [], _ => trivial
  | pre, p :: l, h => ⟨h p (by simp), valid_puts (pre ++ [.put p.1 p.2]) l (fun q hq => h q (by simp [hq]))⟩

theorem valid_erases {base : U32 → Readback Kernel.env.Decl} :
    ∀ (pre : List (Update Kernel.env.Decl)) (l : List U32), l.Nodup →
      (∀ k ∈ l, ∃ d, evalOverlay base pre k = .present d) → ValidOverlay base pre (l.map Update.erase)
  | _, [], _, _ => trivial
  | pre, k :: l, hnd, h => by
    rw [List.nodup_cons] at hnd
    refine ⟨h k (by simp), valid_erases (pre ++ [.erase k]) l hnd.2 (fun k' hk' => ?_)⟩
    obtain ⟨d, hd⟩ := h k' (by simp [hk'])
    have hne : k ≠ k' := fun e => hnd.1 (e ▸ hk')
    refine ⟨d, ?_⟩
    rw [evalOverlay_append]
    simp only [List.foldl_cons, List.foldl_nil, ovStep, hne, ↓reduceIte]
    exact hd

/-- A step whose declaration map changes by a delta keeps the mapped description, with the delta
appended to its overlay. The installed rows sit at their own keys and the removed keys were
present. -/
theorem CatalogueEqAt.delta {inp inp' : Kernel.parse.Input} {bytes : ByteArray} {dir : Directory}
    {ov : List (Update Kernel.env.Decl)} {installed : List (U32 × Kernel.env.Decl)} {removed : List U32}
    (h : CatalogueEqAt inp (.mapped bytes dir ov))
    (hd : MapDeltaMatches inp.env.decls inp'.env.decls installed removed)
    (hname : ∀ p ∈ installed, p.2.«name» = p.1)
    (hpres : ∀ k ∈ removed, ∃ d, lookupDeclInMap inp.env.decls k = Result.ok (some d)) :
    CatalogueEqAt inp' (.mapped bytes dir (ov ++ deltaUpdates installed removed)) := by
  obtain ⟨hv, hobs⟩ := h
  obtain ⟨hnd, hrnd, -, hins, hrem, hother⟩ := hd
  have hdisj : ∀ k ∈ removed, k ∉ installed.map Prod.fst := by
    intro k hk hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    have h1 := (hins p hp).1
    rw [(hrem p.1 hk).1] at h1
    exact absurd (Result.ok_injective h1) (by simp)
  refine ⟨?_, fun k => ?_⟩
  · unfold validOverlayAddresses at hv ⊢
    refine ValidOverlay.append _ _ _ hv ?_
    unfold deltaUpdates
    refine ValidOverlay.append _ _ _ (valid_puts _ _ hname) (valid_erases _ _ hrnd (fun k hk => ?_))
    obtain ⟨d, hdk⟩ := hpres k hk
    refine ⟨d, ?_⟩
    rw [List.nil_append, evalOverlay_append, puts_absent k _ _ (hdisj k hk), ← hobs k]
    exact observe_present.mpr hdk
  · rw [evalOverlay_append, deltaUpdates, List.foldl_append]
    by_cases hi : k ∈ installed.map Prod.fst
    · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hi
      rw [puts_at p.1 p.2 _ _ hnd hp,
        erases_absent _ _ _ (fun hk => hdisj _ hk (List.mem_map.mpr ⟨p, hp, rfl⟩))]
      exact observe_present.mpr (hins p hp).1
    · rw [puts_absent k _ _ hi]
      by_cases hr : k ∈ removed
      · rw [erases_at k _ _ hrnd hr]
        exact observe_absent.mpr (hrem k hr).1
      · rw [erases_absent k _ _ hr, ← hobs k]
        by_contra hne
        rcases hother k (fun e => hne (by rw [e])) with ⟨d, _, hmem⟩ | ⟨_, hmem⟩
        · exact hi (List.mem_map.mpr ⟨(k, d), hmem, rfl⟩)
        · exact hr hmem

/-- A step that keeps every lookup keeps the mapped description. -/
theorem CatalogueEqAt.same {inp inp' : Kernel.parse.Input} {d : CatalogueDesc}
    (h : CatalogueEqAt inp d) (hs : ∀ k, lookupDeclInMap inp'.env.decls k = lookupDeclInMap inp.env.decls k) :
    CatalogueEqAt inp' d := by
  cases d with
  | materialized entries =>
    obtain ⟨hnd, hin, hout⟩ := h
    exact ⟨hnd, fun e he => (hs e.key).trans (hin e he), fun k d hk => hout k d ((hs k).symm.trans hk)⟩
  | mapped b dir ov =>
    obtain ⟨hv, hobs⟩ := h
    exact ⟨hv, fun k => by rw [hs k]; exact hobs k⟩

end Leap.Image
