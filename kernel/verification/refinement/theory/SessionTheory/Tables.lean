module

public import SessionTheory.Interface
public import SessionTheory.Transport
public import SessionTheory.Prefixes

/-!
# The catalogue and the two tables

Theory paper §4.1: the graph of `atName` (T1, T2), names along larger cells (T3), the table
extensions along larger cells and along a step (T4′, T4), readings shrunk to smaller cells (T4″)
and the agreement of the public and checker tables on readings (T5, T6).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

/-! ### T1, T2: the catalogue -/

theorem atName_graph {rows : List NamedPlacement} (hnd : (rows.map (·.name)).Nodup)
    {n : Lean.Name} {o : Placement} :
    atName rows n = some o ↔ ∃ r ∈ rows, r.name = n ∧ r.occurrence = o := by
  induction rows with
  | nil => simp [atName]
  | cons r rs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    obtain ⟨hnot, hnd'⟩ := hnd
    by_cases hr : r.name = n
    · subst hr
      simp only [atName, List.find?_cons, beq_self_eq_true, Option.map_some, Option.some.injEq,
        List.mem_cons]
      constructor
      · rintro rfl; exact ⟨r, .inl rfl, rfl, rfl⟩
      · rintro ⟨r', hr' | hr', hn, ho⟩
        · subst hr'; exact ho.symm ▸ rfl
        · exact absurd ⟨r', hr', hn⟩ hnot
    · have hb : (r.name == n) = false := by simpa using hr
      simp only [atName, List.find?_cons, hb, List.mem_cons] at ih ⊢
      rw [ih hnd']
      constructor
      · rintro ⟨r', hr', h⟩; exact ⟨r', .inr hr', h⟩
      · rintro ⟨r', hr' | hr', hn, ho⟩
        · subst hr'; exact absurd hn hr
        · exact ⟨r', hr', hn, ho⟩

theorem atName_append_left {rows new : List NamedPlacement} {n : Lean.Name} {o : Placement}
    (h : atName rows n = some o) : atName (rows ++ new) n = some o := by
  simp only [atName, Option.map_eq_some_iff] at h ⊢
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, by simp [List.find?_append, hr], rfl⟩

theorem atName_append_new {rows new : List NamedPlacement}
    (hnd : ((rows ++ new).map (·.name)).Nodup) {r : NamedPlacement} (hr : r ∈ new) :
    atName (rows ++ new) r.name = some r.occurrence :=
  (atName_graph hnd).mpr ⟨r, List.mem_append_right _ hr, rfl, rfl⟩

/-! ### T3: names along larger cells -/

theorem nameDenotes_det {keys : Nat → Option (KeyView H)} {s : H} {nm₁ nm₂ : Lean.Name}
    (h₁ : NameDenotes index keys s nm₁) (h₂ : NameDenotes index keys s nm₂) : nm₁ = nm₂ := by
  induction h₁ generalizing nm₂ with
  | root hk => cases h₂ <;> simp_all
  | str hk _ ih =>
    cases h₂ with
    | root hk' => simp_all
    | str hk' hp' => rw [hk] at hk'; cases hk'; rw [ih hp']
    | num hk' => simp_all
  | num hk _ ih =>
    cases h₂ with
    | root hk' => simp_all
    | str hk' => simp_all
    | num hk' hp' => rw [hk] at hk'; cases hk'; rw [ih hp']

theorem decodeName_eq_some {c : Cells H} {s : H} {nm : Lean.Name} :
    decodeName index c s = some nm ↔ NameDenotes index c.key s nm := by
  unfold decodeName
  split
  · rename_i h
    simp only [Option.some.injEq]
    exact ⟨fun e => e ▸ h.choose_spec, fun hn => nameDenotes_det index h.choose_spec hn⟩
  · rename_i h
    simp only [reduceCtorEq, false_iff]
    exact fun hn => h ⟨nm, hn⟩

theorem nameDenotes_mono {a b : Cells H} (hab : CellsLe a b) {i : H} {nm : Lean.Name}
    (h : NameDenotes index a.key i nm) : NameDenotes index b.key i nm := by
  induction h with
  | root hk => exact .root (hab.2.2 _ _ hk)
  | str hk _ ih => exact .str (hab.2.2 _ _ hk) ih
  | num hk _ ih => exact .num (hab.2.2 _ _ hk) ih

theorem decodeName_mono {a b : Cells H} (hab : CellsLe a b) {s : H} {nm : Lean.Name}
    (h : decodeName index a s = some nm) : decodeName index b s = some nm :=
  (decodeName_eq_some index).mpr (nameDenotes_mono index hab ((decodeName_eq_some index).mp h))

/-! ### Maps along the identity prefix -/

theorem envPrefix_refl_sigs {ζ : Sigs} {E : Env ζ} :
    (Env.Prefix.refl (E := E)).sigs = Sigs.Prefix.refl := rfl

@[simp] theorem indBlockDecor_map_refl {ζ : Sigs} {E : Env ζ} {ι : IndSig}
    {η : Head ζ (.inductive ι)} (d : IndBlockDecor E η) :
    d.map (Env.Prefix.refl (E := E)) = d := by
  cases d
  simp only [IndBlockDecor.map]
  congr 1
  funext s c
  exact (Ctx.functor _ _ _).map_id_apply _ _

/-! ### T4′: the tables along larger cells -/

theorem tableExt_cells_pub (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b) :
    TableExt (W.pub index h a) (W.pub index h b) .refl where
  pre_sigs := rfl
  resolve_mono n occ hr := by
    simp only [TWorld.pub, resolveAt, Option.bind_eq_some_iff] at hr ⊢
    obtain ⟨nm, hnm, hat⟩ := hr
    exact ⟨nm, decodeName_mono index hab hnm, hat⟩
  coord_mono occ rc h := by
    simp only [TWorld.pub, envPrefix_refl_sigs, roleCoord_map_refl]; exact h
  support_mono _ _ h := h
  indDecor_mono η d h := by
    change W.indDecor η = some (d.map .refl)
    rw [indBlockDecor_map_refl]; exact h

theorem tableExt_cells (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b) :
    TableExt (W.chk index h a) (W.chk index h b) .refl where
  pre_sigs := rfl
  resolve_mono n occ hr := by
    simp only [TWorld.chk] at hr ⊢
    cases hp : (W.pub index h a).resolve n with
    | none => simp [hp, onCoordinates] at hr
    | some o =>
      rw [hp] at hr
      rw [(tableExt_cells_pub index W h hab).resolve_mono n o hp]
      exact hr
  coord_mono occ rc h := by
    simp only [TWorld.chk, TWorld.pub, envPrefix_refl_sigs, roleCoord_map_refl]; exact h
  support_mono _ _ h := h
  indDecor_mono η d h := by
    change W.indDecor η = some (d.map .refl)
    rw [indBlockDecor_map_refl]; exact h

/-! ### T5, T6: the public and checker tables agree on readings -/

section PubChk

variable (W : TWorld) (h : Cut H) (c : Cells H)

theorem denoteCoord_pub_chk {ℓ : Nat} (rc : RoleCoord (ζ := W.ζ)) (us : List (Level ℓ)) :
    denoteCoord W.E (W.chk index h c) rc us = denoteCoord W.E (W.pub index h c) rc us := rfl

theorem litC_pub_chk {ℓ : Nat} (k : Lean.Name) (us : List (Level ℓ)) :
    litC W.E (W.chk index h c) k us = litC W.E (W.pub index h c) k us := by
  unfold litC
  have hb := onCoordinates_bind W.coord ((W.pub index h c).support k)
  simp only [Option.bind_eq_bind] at hb ⊢
  change ((onCoordinates W.coord ((W.pub index h c).support k)).bind W.coord).bind _ =
    (((W.pub index h c).support k).bind W.coord).bind _
  rw [hb]
  rfl

theorem litN_pub_chk {ℓ : Nat} : ∀ k : Nat,
    litN (ℓ := ℓ) W.E (W.chk index h c) k = litN W.E (W.pub index h c) k
  | 0 => litC_pub_chk index W h c _ _
  | k + 1 => by
    simp only [litN, litC_pub_chk index W h c, litN_pub_chk k]

theorem litL_pub_chk {ℓ : Nat} : ∀ cs : List Char,
    litL (ℓ := ℓ) W.E (W.chk index h c) cs = litL W.E (W.pub index h c) cs
  | [] => by simp only [litL, litC_pub_chk index W h c]
  | ch :: cs => by
    simp only [litL, litC_pub_chk index W h c, litN_pub_chk index W h c, litL_pub_chk cs]

theorem litS_pub_chk {ℓ : Nat} (s : String) :
    litS (ℓ := ℓ) W.E (W.chk index h c) s = litS W.E (W.pub index h c) s := by
  simp only [litS, litC_pub_chk index W h c, litL_pub_chk index W h c]

theorem chk_resolve_of_pub {n : H} {occ : Placement} {rc : RoleCoord (ζ := W.ζ)}
    (hr : (W.pub index h c).resolve n = some occ) (hc : W.coord occ = some rc) :
    (W.chk index h c).resolve n = some occ := by
  simp [TWorld.chk, hr, onCoordinates, hc]

theorem pub_resolve_of_chk {n : H} {occ : Placement}
    (hr : (W.chk index h c).resolve n = some occ) :
    (W.pub index h c).resolve n = some occ := by
  simp only [TWorld.chk, onCoordinates, Option.bind_eq_some_iff] at hr
  obtain ⟨o, ho, hif⟩ := hr
  split at hif
  · cases hif; exact ho
  · cases hif

theorem reads_pub_to_chk {K : HeadRuleSet W.ζ} {nodes : Nat → Option (NodeView H)}
    {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {r : Expr W.ζ ps.length n}
    (hr : ExprDenotes index W.E K (W.pub index h c) nodes levels ps hnodup Ξ φ e r) :
    ExprDenotes index W.E K (W.chk index h c) nodes levels ps hnodup Ξ φ e r := by
  induction hr with
  | bound hlt hc => exact .bound hlt hc
  | free hc hfv => exact .free hc hfv
  | sort hc hu => exact .sort hc hu
  | const hc hres hco hls hdt =>
    exact .const hc (chk_resolve_of_pub index W h c hres hco) hco hls hdt
  | app hc _ _ ihf iha => exact .app hc ihf iha
  | lam hc _ _ iht ihb => exact .lam hc iht ihb
  | pi hc _ _ iht ihb => exact .pi hc iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE hc iht ihv ihb
  | natLit hc hlit => exact .natLit hc (by rw [litN_pub_chk index W h c]; exact hlit)
  | strLit hc hlit => exact .strLit hc (by rw [litS_pub_chk index W h c]; exact hlit)
  | proj hc hres hco hdec huniq hlt hfi _ hsty hst hgp ihs =>
    exact .proj hc (chk_resolve_of_pub index W h c hres hco) hco hdec huniq hlt hfi ihs hsty hst hgp

theorem reads_chk_to_pub {K : HeadRuleSet W.ζ} {nodes : Nat → Option (NodeView H)}
    {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {r : Expr W.ζ ps.length n}
    (hr : ExprDenotes index W.E K (W.chk index h c) nodes levels ps hnodup Ξ φ e r) :
    ExprDenotes index W.E K (W.pub index h c) nodes levels ps hnodup Ξ φ e r := by
  induction hr with
  | bound hlt hc => exact .bound hlt hc
  | free hc hfv => exact .free hc hfv
  | sort hc hu => exact .sort hc hu
  | const hc hres hco hls hdt =>
    exact .const hc (pub_resolve_of_chk index W h c hres) hco hls hdt
  | app hc _ _ ihf iha => exact .app hc ihf iha
  | lam hc _ _ iht ihb => exact .lam hc iht ihb
  | pi hc _ _ iht ihb => exact .pi hc iht ihb
  | letE hc _ _ _ iht ihv ihb => exact .letE hc iht ihv ihb
  | natLit hc hlit => exact .natLit hc (by rw [← litN_pub_chk index W h c]; exact hlit)
  | strLit hc hlit => exact .strLit hc (by rw [← litS_pub_chk index W h c]; exact hlit)
  | proj hc hres hco hdec huniq hlt hfi _ hsty hst hgp ihs =>
    exact .proj hc (pub_resolve_of_chk index W h c hres) hco hdec huniq hlt hfi ihs hsty hst hgp

/-- T5. -/
theorem reads_pub_iff_chk {K : HeadRuleSet W.ζ} {nodes : Nat → Option (NodeView H)}
    {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {r : Expr W.ζ ps.length n} :
    ExprDenotes index W.E K (W.pub index h c) nodes levels ps hnodup Ξ φ e r ↔
      ExprDenotes index W.E K (W.chk index h c) nodes levels ps hnodup Ξ φ e r :=
  ⟨reads_pub_to_chk index W h c, reads_chk_to_pub index W h c⟩

/-- T6. -/
theorem typedRead_pub_iff_chk {K : HeadRuleSet W.ζ} {nodes : Nat → Option (NodeView H)}
    {levels : Nat → Option (LevelView H)} {ps : List H} {hnodup : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {r : Expr W.ζ ps.length n}
    {T : Expr W.ζ ps.length m} :
    TypedRead index W.E K (W.pub index h c) nodes levels ps hnodup Ξ φ e r T ↔
      TypedRead index W.E K (W.chk index h c) nodes levels ps hnodup Ξ φ e r T := by
  unfold TypedRead
  constructor
  · rintro ⟨hr, ht, hall⟩
    exact ⟨reads_pub_to_chk index W h c hr, ht, fun r' h' => hall r' (reads_chk_to_pub index W h c h')⟩
  · rintro ⟨hr, ht, hall⟩
    exact ⟨reads_chk_to_pub index W h c hr, ht, fun r' h' => hall r' (reads_pub_to_chk index W h c h')⟩

end PubChk


/-! ### T4: the tables along a step -/

theorem onCoordinates_eq_some {α : Type} {coord : Placement → Option α} {o : Option Placement}
    {p : Placement} : onCoordinates coord o = some p ↔ o = some p ∧ (coord p).isSome := by
  cases o with
  | none => simp [onCoordinates]
  | some o' =>
    simp only [onCoordinates, Option.bind_some]
    split <;> rename_i hs
    · simp only [Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, hs⟩
      · rintro ⟨rfl, _⟩; rfl
    · simp only [reduceCtorEq, false_iff, not_and, Option.some.injEq]
      rintro rfl; simpa using hs

theorem named_snoc (h : Cut H) (q : RecordView H) :
    (h.snoc q).named index =
      h.named index ++ (q.placed index).map fun r => ⟨r.name, r.occ, decide r.row.Safe⟩ := by
  simp [Cut.named, Cut.rows]

theorem supportAt_append_left {rows new : List NamedPlacement} {sp : List Lean.Name}
    {k : Lean.Name} {o : Placement} (h : supportAt rows sp k = some o) :
    supportAt (rows ++ new) sp k = some o := by
  unfold supportAt at h ⊢
  split at h
  · rw [ite_eq_left ‹_›]; exact atName_append_left h
  · cases h

/-- T4. -/
theorem tableExt_step {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hB : BindingsExtendT W₀ W₁ ext added)
    {a b : Cells H} (hab : CellsLe a b) :
    TableExt (W₀.chk index h a) (W₁.chk index (h.snoc q) b) ext where
  pre_sigs := sigsPrefix_eq _ _
  resolve_mono n occ hr := by
    simp only [TWorld.chk, onCoordinates_eq_some] at hr ⊢
    obtain ⟨hp, hc⟩ := hr
    obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hc
    refine ⟨?_, by rw [hB.2.2.2.1 occ rc hrc]; rfl⟩
    simp only [TWorld.pub, resolveAt, Option.bind_eq_some_iff] at hp ⊢
    obtain ⟨nm, hnm, hat⟩ := hp
    exact ⟨nm, decodeName_mono index hab hnm, by rw [named_snoc]; exact atName_append_left hat⟩
  coord_mono occ rc h := hB.2.2.2.1 occ rc h
  support_mono sp occ hs := by
    simp only [TWorld.chk, onCoordinates_eq_some] at hs ⊢
    obtain ⟨hp, hc⟩ := hs
    obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hc
    refine ⟨?_, by rw [hB.2.2.2.1 occ rc hrc]; rfl⟩
    simp only [TWorld.pub] at hp ⊢
    rw [named_snoc]; exact supportAt_append_left hp
  indDecor_mono η d h := hB.2.2.2.2.2.2 η d h

/-- T4 for the public tables. -/
theorem tableExt_step_pub {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))} (hB : BindingsExtendT W₀ W₁ ext added)
    {a b : Cells H} (hab : CellsLe a b) :
    TableExt (W₀.pub index h a) (W₁.pub index (h.snoc q) b) ext where
  pre_sigs := sigsPrefix_eq _ _
  resolve_mono n occ hp := by
    simp only [TWorld.pub, resolveAt, Option.bind_eq_some_iff] at hp ⊢
    obtain ⟨nm, hnm, hat⟩ := hp
    exact ⟨nm, decodeName_mono index hab hnm, by rw [named_snoc]; exact atName_append_left hat⟩
  coord_mono occ rc h := hB.2.2.2.1 occ rc h
  support_mono sp occ hp := by
    simp only [TWorld.pub] at hp ⊢
    rw [named_snoc]; exact supportAt_append_left hp
  indDecor_mono η d h := hB.2.2.2.2.2.2 η d h

/-! ### T4″: readings shrink to the cells their tree lies in -/

/-- The level tree at `l` lies in `a`. -/
inductive LevelIn (a : Cells H) : H → Prop where
  | zero {l} : a.level (index l) = some .zero → LevelIn a l
  | param {l p} : a.level (index l) = some (.param p) → LevelIn a l
  | succ {l u} : a.level (index l) = some (.succ u) → LevelIn a u → LevelIn a l
  | max {l u v} : a.level (index l) = some (.max u v) → LevelIn a u → LevelIn a v → LevelIn a l
  | imax {l u v} : a.level (index l) = some (.imax u v) → LevelIn a u → LevelIn a v → LevelIn a l

/-- The expression tree at `e` lies in `a`: every node it reaches is occupied in `a`, with the
level trees and the name derivations of the slots those nodes mention. -/
inductive TreeIn (a : Cells H) : H → Prop where
  | bound {e i} : a.node (index e) = some (.bound i) → TreeIn a e
  | free {e x} : a.node (index e) = some (.free x) → TreeIn a e
  | sort {e l} : a.node (index e) = some (.sort l) → LevelIn index a l → TreeIn a e
  | const {e n us} : a.node (index e) = some (.const n us) → (∃ nm, NameDenotes index a.key n nm) →
      (∀ u ∈ us, LevelIn index a u) → TreeIn a e
  | app {e f x} : a.node (index e) = some (.app f x) → TreeIn a f → TreeIn a x → TreeIn a e
  | lam {e t b} : a.node (index e) = some (.lam t b) → TreeIn a t → TreeIn a b → TreeIn a e
  | pi {e t b} : a.node (index e) = some (.pi t b) → TreeIn a t → TreeIn a b → TreeIn a e
  | letE {e t v b} : a.node (index e) = some (.letE t v b) → TreeIn a t → TreeIn a v → TreeIn a b →
      TreeIn a e
  | proj {e o i s} : a.node (index e) = some (.proj o i s) → (∃ nm, NameDenotes index a.key o nm) →
      TreeIn a s → TreeIn a e
  | natLit {e k} : a.node (index e) = some (.natLit k) → TreeIn a e
  | strLit {e s} : a.node (index e) = some (.strLit s) → TreeIn a e

theorem rawUnivDenotes_shrink {a b : Cells H} (hab : CellsLe a b) {ps : List H} {hnd : ps.Nodup}
    {l : H} {r : RawLevel ps.length} (hin : LevelIn index a l)
    (h : RawUnivDenotes index b.level ps hnd l r) : RawUnivDenotes index a.level ps hnd l r := by
  induction h with
  | zero hc =>
    cases hin with
    | zero ha => exact .zero ha
    | param ha | succ ha _ | max ha _ _ | imax ha _ _ => rw [hab.2.1 _ _ ha] at hc; cases hc
  | param hc hp =>
    cases hin with
    | param ha => rw [hab.2.1 _ _ ha] at hc; cases hc; exact .param ha hp
    | zero ha | succ ha _ | max ha _ _ | imax ha _ _ => rw [hab.2.1 _ _ ha] at hc; cases hc
  | succ hc _ ih =>
    cases hin with
    | succ ha hu => rw [hab.2.1 _ _ ha] at hc; cases hc; exact .succ ha (ih hu)
    | zero ha | param ha | max ha _ _ | imax ha _ _ => rw [hab.2.1 _ _ ha] at hc; cases hc
  | max hc _ _ ih₁ ih₂ =>
    cases hin with
    | max ha hu hv => rw [hab.2.1 _ _ ha] at hc; cases hc; exact .max ha (ih₁ hu) (ih₂ hv)
    | zero ha | param ha | succ ha _ | imax ha _ _ => rw [hab.2.1 _ _ ha] at hc; cases hc
  | imax hc _ _ ih₁ ih₂ =>
    cases hin with
    | imax ha hu hv => rw [hab.2.1 _ _ ha] at hc; cases hc; exact .imax ha (ih₁ hu) (ih₂ hv)
    | zero ha | param ha | succ ha _ | max ha _ _ => rw [hab.2.1 _ _ ha] at hc; cases hc

theorem univDenotes_shrink {a b : Cells H} (hab : CellsLe a b) {ps : List H} {hnd : ps.Nodup}
    {l : H} {u : Level ps.length} (hin : LevelIn index a l)
    (h : UnivDenotes index b.level ps hnd l u) : UnivDenotes index a.level ps hnd l u := by
  obtain ⟨r, hr, rfl⟩ := h
  exact ⟨r, rawUnivDenotes_shrink index hab hin hr, rfl⟩

theorem chk_resolve_shrink (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b)
    {n : H} (hn : ∃ nm, NameDenotes index a.key n nm) {occ : Placement}
    (hr : (W.chk index h b).resolve n = some occ) : (W.chk index h a).resolve n = some occ := by
  obtain ⟨nm, hnm⟩ := hn
  have ha : decodeName index a n = some nm := (decodeName_eq_some index).mpr hnm
  have hb : decodeName index b n = some nm := decodeName_mono index hab ha
  simp only [TWorld.chk, TWorld.pub, resolveAt, hb, ha] at hr ⊢
  exact hr

section Congr

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {B₁ B₂ : BindingTable H E pre}
  (hs : ∀ k, B₁.support k = B₂.support k) (hc : ∀ o, B₁.coord o = B₂.coord o)
  (hd : ∀ {ι} (η : Head ζ (.inductive ι)), B₁.indDecor η = B₂.indDecor η)
include hd

theorem denoteCoord_congr {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    denoteCoord E B₁ rc us = denoteCoord E B₂ rc us := by
  cases rc <;> simp only [denoteCoord, hd]

include hs hc

theorem litC_congr {ℓ : Nat} (k : Lean.Name) (us : List (Level ℓ)) :
    litC E B₁ k us = litC E B₂ k us := by
  unfold litC
  rw [hs k]
  cases B₂.support k with
  | none => rfl
  | some o =>
    simp only [Option.bind_eq_bind, Option.bind_some, hc o]
    cases B₂.coord o with
    | none => rfl
    | some rc => exact denoteCoord_congr hd rc us

theorem litN_congr {ℓ : Nat} : ∀ k : Nat, litN (ℓ := ℓ) E B₁ k = litN E B₂ k
  | 0 => litC_congr hs hc hd _ _
  | k + 1 => by simp only [litN, litC_congr hs hc hd, litN_congr k]

theorem litL_congr {ℓ : Nat} : ∀ cs : List Char, litL (ℓ := ℓ) E B₁ cs = litL E B₂ cs
  | [] => by simp only [litL, litC_congr hs hc hd]
  | ch :: cs => by simp only [litL, litC_congr hs hc hd, litN_congr hs hc hd, litL_congr cs]

theorem litS_congr {ℓ : Nat} (s : String) : litS (ℓ := ℓ) E B₁ s = litS E B₂ s := by
  simp only [litS, litC_congr hs hc hd, litL_congr hs hc hd]

end Congr

theorem litN_cells (W : TWorld) (h : Cut H) (a b : Cells H) {ℓ : Nat} (k : Nat) :
    litN (ℓ := ℓ) W.E (W.chk index h a) k = litN W.E (W.chk index h b) k :=
  litN_congr (B₁ := W.chk index h a) (B₂ := W.chk index h b) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) k

theorem litS_cells (W : TWorld) (h : Cut H) (a b : Cells H) {ℓ : Nat} (s : String) :
    litS (ℓ := ℓ) W.E (W.chk index h a) s = litS W.E (W.chk index h b) s :=
  litS_congr (B₁ := W.chk index h a) (B₂ := W.chk index h b) (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) s

theorem forall₂_imp_mem {α β : Type} {R S : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ →
      (∀ a ∈ l₁, ∀ b, R a b → S a b) → List.Forall₂ S l₁ l₂
  | [], [], .nil, _ => .nil
  | _ :: _, _ :: _, .cons hab hr, himp =>
    .cons (himp _ (List.mem_cons_self ..) _ hab)
      (forall₂_imp_mem hr fun a ha b h => himp a (List.mem_cons_of_mem _ ha) b h)

/-- T4″. -/
theorem reads_cells_shrink (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b)
    {K : HeadRuleSet W.ζ} {ps : List H} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {X : Expr W.ζ ps.length n}
    (hin : TreeIn index a e)
    (hr : ExprDenotes index W.E K (W.chk index h b) b.node b.level ps hnd Ξ φ e X) :
    ExprDenotes index W.E K (W.chk index h a) a.node a.level ps hnd Ξ φ e X := by
  induction hr with
  | bound hlt hc =>
    cases hin with
    | bound ha => rw [hab.1 _ _ ha] at hc; cases hc; exact .bound hlt ha
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | free hc hfv =>
    cases hin with
    | free ha => rw [hab.1 _ _ ha] at hc; cases hc; exact .free ha hfv
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | sort hc hu =>
    cases hin with
    | sort ha hl => rw [hab.1 _ _ ha] at hc; cases hc; exact .sort ha (univDenotes_shrink index hab hl hu)
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | const hc hres hco hls hdt =>
    cases hin with
    | const ha hn hus =>
      rw [hab.1 _ _ ha] at hc; cases hc
      refine .const ha (chk_resolve_shrink index W h hab hn hres) hco ?_ hdt
      exact forall₂_imp_mem hls fun u hu _ hd => univDenotes_shrink index hab (hus u hu) hd
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | app hc _ _ ihf iha =>
    cases hin with
    | app ha hf hx => rw [hab.1 _ _ ha] at hc; cases hc; exact .app ha (ihf hf) (iha hx)
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | lam hc _ _ iht ihb =>
    cases hin with
    | lam ha ht hb => rw [hab.1 _ _ ha] at hc; cases hc; exact .lam ha (iht ht) (ihb hb)
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | pi hc _ _ iht ihb =>
    cases hin with
    | pi ha ht hb => rw [hab.1 _ _ ha] at hc; cases hc; exact .pi ha (iht ht) (ihb hb)
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | letE hc _ _ _ iht ihv ihb =>
    cases hin with
    | letE ha ht hv hb => rw [hab.1 _ _ ha] at hc; cases hc; exact .letE ha (iht ht) (ihv hv) (ihb hb)
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | natLit hc hlit =>
    cases hin with
    | natLit ha => rw [hab.1 _ _ ha] at hc; cases hc; exact .natLit ha (by rw [litN_cells index W h a b]; exact hlit)
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | strLit hc hlit =>
    cases hin with
    | strLit ha => rw [hab.1 _ _ ha] at hc; cases hc; exact .strLit ha (by rw [litS_cells index W h a b]; exact hlit)
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc
  | proj hc hres hco hdec huniq hlt hfi _ hsty hst hgp ihs =>
    cases hin with
    | proj ha hn hs =>
      rw [hab.1 _ _ ha] at hc; cases hc
      exact .proj ha (chk_resolve_shrink index W h hab hn hres) hco hdec huniq hlt hfi (ihs hs) hsty hst hgp
    | _ => rename_i ha; rw [hab.1 _ _ ha] at hc; cases hc

/-- T4″ for the public table. -/
theorem reads_cells_shrink_pub (W : TWorld) (h : Cut H) {a b : Cells H} (hab : CellsLe a b)
    {K : HeadRuleSet W.ζ} {ps : List H} {hnd : ps.Nodup} {n m : Nat}
    {Ξ : LocalTele W.ζ ps.length n m} {φ : H → Option (Var n)} {e : H} {X : Expr W.ζ ps.length n}
    (hin : TreeIn index a e)
    (hr : ExprDenotes index W.E K (W.pub index h b) b.node b.level ps hnd Ξ φ e X) :
    ExprDenotes index W.E K (W.pub index h a) a.node a.level ps hnd Ξ φ e X :=
  reads_chk_to_pub index W h a
    (reads_cells_shrink index W h hab hin (reads_pub_to_chk index W h b hr))

end Leap.SessionTheory
