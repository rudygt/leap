module

public import SessionTheory.Block

@[expose] public section

/-!
# Erasing the presented rule clause

The presented rule clause binds the source presentation to the lists the rule inspection selects. The
signed structural clause follows with those very lists as its IH witnesses: its tree comparisons hold
by reflexivity on occupied, decodable trees, and its recursor comparison is supplied by the reading of
the inspected recursor head.
-/

namespace Leap.SessionTheory

open Metalean Leap.EndStatement

set_option autoImplicit false

variable {H : Type} (index : H → Nat)

/-- Peeling `k` binders returns `k` domains. -/
theorem peelRawLamsWithDoms_length {nodes : Nat → Option (NodeView H)} :
    ∀ {k e ds b}, peelRawLamsWithDoms index nodes k e = some (ds, b) → ds.length = k
  | 0, e, ds, b, h => by simp [peelRawLamsWithDoms] at h; simp [← h.1]
  | k + 1, e, ds, b, h => by
    simp only [peelRawLamsWithDoms] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨ds', b'⟩, hp, he⟩ := h
      simp only [Prod.mk.injEq] at he
      rw [← he.1, List.length_cons, peelRawLamsWithDoms_length hp]
    · simp at h

variable {index}

/-- A decoded universe tree is structurally equal to itself. -/
theorem RawUnivTreeDenotes.treeEq_refl {c : Cells H} {l : H} {u : RawUniv}
    (h : RawUnivTreeDenotes index c l u) : UnivTreeEq index c c l l := by
  induction h with
  | zero hl => exact .zero hl hl
  | param hl hn => exact .param hl hl ⟨_, hn, hn⟩
  | succ hl _ ih => exact .succ hl hl ih
  | max hl _ _ ih1 ih2 => exact .max hl hl ih1 ih2
  | imax hl _ _ ih1 ih2 => exact .imax hl hl ih1 ih2

/-- A decoded tree is structurally equal to itself when every head it reads names a key. -/
theorem DExprDenotes.treeEq_refl {Hd : Type} {head : H → Hd → Prop} {c : Cells H}
    (hhead : ∀ n hd, head n hd → ∃ nm, NameDenotes index c.key n nm) {e : H} {d : DExpr Hd}
    (h : DExprDenotes index head c e d) : ExprTreeEq index c c e e := by
  induction h with
  | bound hn => exact .bound hn hn
  | sort hn hu => exact .sort hn hn hu.treeEq_refl
  | const hn hh hus =>
    obtain ⟨nm, hnm⟩ := hhead _ _ hh
    refine .const hn hn ⟨nm, hnm, hnm⟩ ?_
    clear hn
    induction hus with
    | nil => exact .nil
    | cons hu _ ih => exact .cons hu.treeEq_refl ih
  | app hn _ _ ih1 ih2 => exact .app hn hn ih1 ih2
  | lam hn _ _ ih1 ih2 => exact .lam hn hn ih1 ih2
  | pi hn _ _ ih1 ih2 => exact .pi hn hn ih1 ih2
  | letE hn _ _ _ ih1 ih2 ih3 => exact .letE hn hn ih1 ih2 ih3
  | proj hn hh _ ih =>
    obtain ⟨nm, hnm⟩ := hhead _ _ hh
    exact .proj hn hn ⟨nm, hnm, hnm⟩ ih
  | natLit hn => exact .natLit hn hn
  | strLit hn => exact .strLit hn hn

/-- The handles of a successful decoding are each structurally equal to themselves. -/
theorem TreesAtLevelsEq.treeEq_refl {Hd : Type} {head : H → Hd → Prop} {c : Cells H}
    (hhead : ∀ n hd, head n hd → ∃ nm, NameDenotes index c.key n nm) {ps : List Lean.Name}
    {hs : List H} {ys : List (DExpr Hd)} (h : TreesAtLevelsEq ps (decodeTrees index head c hs) ys) :
    List.Forall₂ (ExprTreeEq index c c) hs hs := by
  obtain ⟨zs, hz, _⟩ := h
  unfold decodeTrees at hz
  split at hz
  · next hd =>
    obtain ⟨ds, hds⟩ := hd
    clear hz
    induction hds with
    | nil => exact .nil
    | cons hx _ ih => exact .cons (hx.treeEq_refl hhead) ih
  · simp at hz

/-- The signed structural rule clause follows from the presented one, with the lists the inspection
selects as IH witnesses. -/
theorem PresentedRuleRhs.erase {ζ₀ : Sigs} {E₀ : Env ζ₀} {ι : IndSig} {I : Inductive ζ₀ ι}
    {decor : IndBlockDecor (E₀.snoc (.inductive I)) .here} {c₁ : Cells H}
    {Hd : Type} {head : H → Hd → Prop} {pres : SourcePresentation Hd} {psNames : List Lean.Name}
    {recHead : ι.SortIdx → H → Prop} {recNameFor : ι.SortIdx → H} {psRec : List H}
    {idx : ι.SortIdx} {c : Fin (ι.allNctors idx)} {rhs : H}
    (hhead : ∀ n hd, head n hd → ∃ nm, NameDenotes index c₁.key n nm)
    (hrec : ∀ t n, recHead t n → NameHandleEq index c₁.key c₁.key n (recNameFor t))
    (h : PresentedRuleRhs index decor c₁ head pres psNames recHead psRec idx c rhs) :
    ∃ ihSpecs : Fin (ι.allCtorNIhs idx c) → List H × List H,
      (∀ q : Fin (ι.allCtorNIhs idx c),
        let coreIdx := publicIhCoreIdx decor idx c q
        (ihSpecs q).1.length = ι.allCtorIhArity idx c coreIdx ∧
        (ihSpecs q).2.length = ι.allNindices (ι.allCtorIhTarget idx c coreIdx) ∧
        TreesAtLevelsEq psNames (decodeTrees index head c₁ (ihSpecs q).1)
          (pres.domains (sortMember ι idx) c.val q.val) ∧
        TreesAtLevelsEq psNames (decodeTrees index head c₁ (ihSpecs q).2)
          (pres.indices (sortMember ι idx) c.val q.val)) ∧
      OrientedRuleRhs index decor c₁ recNameFor psRec idx c ihSpecs rhs := by
  obtain ⟨outerDoms, body, hpeel, hrest⟩ := h
  rcases hsp : rawAppSpine index c₁.node c₁.nodeCount body with ⟨hd, args⟩
  rw [hsp] at hrest
  obtain ⟨hhd, hlen, hargs, hq⟩ := hrest
  choose ihNode ihDoms ihBody hq using hq
  let nP := ι.nparams + (ι.nsorts + ι.nnested) + (Fin.sum ι.nctors + Fin.sum ι.auxNctors)
  let sel : Fin (ι.allCtorNIhs idx c) → List H × List H := fun q =>
    (ihDoms q, (((rawAppSpine index c₁.node c₁.nodeCount (ihBody q)).2.drop nP).take
      (ι.allNindices (ι.allCtorIhTarget idx c (publicIhCoreIdx decor idx c q)))))
  refine ⟨sel, fun q => ?_, outerDoms, body, hpeel, ?_⟩
  · obtain ⟨_, hpq, hdq, hr⟩ := hq q
    rcases hrsp : rawAppSpine index c₁.node c₁.nodeCount (ihBody q) with ⟨rHd, rArgs⟩
    rw [hrsp] at hr
    obtain ⟨_, hrlen, _, hiq, _⟩ := hr
    refine ⟨peelRawLamsWithDoms_length index hpq, ?_, hdq, ?_⟩
    · simp only [sel, hrsp, List.length_take, List.length_drop, hrlen]
      omega
    · simpa only [sel, hrsp] using hiq
  · rw [hsp]
    refine ⟨hhd, hlen, hargs, fun q => ?_⟩
    obtain ⟨hnode, hpq, hdq, hr⟩ := hq q
    refine ⟨ihNode q, ihDoms q, ihBody q, hnode, hpq, TreesAtLevelsEq.treeEq_refl hhead hdq, ?_⟩
    rcases hrsp : rawAppSpine index c₁.node c₁.nodeCount (ihBody q) with ⟨rHd, rArgs⟩
    rw [hrsp] at hr
    obtain ⟨⟨rName, us, hrn, hrh, hus⟩, hrlen, hrb, hiq, hmaj⟩ := hr
    refine ⟨⟨rName, us, hrn, hrec _ _ hrh, hus⟩, hrlen, hrb, ?_, hmaj⟩
    simpa only [sel, hrsp] using TreesAtLevelsEq.treeEq_refl hhead hiq

end Leap.SessionTheory
