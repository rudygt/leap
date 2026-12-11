import Layered.Session.Reach
import SessionTheory.Tables

/-!
# The footprint of a check lies in its cut

A check's footprint is generated from its key names and the context's spellings and closed under the physical row edges. When every row of the cut is the physical row at its name, the keys and spellings name rows of the cut, and the cut's rows are closed under mention, every physical row the footprint reaches is a row of the cut; a safe one is a row of a safe record.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe

namespace Layered.Session

/-- A constant or projection owner named below a term slot of a row, read physically, is mentioned by the row in its own cells. -/
theorem below_of_cterm {Wp : Layered.Nbe.World} {a : CapturedArenas} {rc : Cells U32} {root : U32}
    (hnode : ∀ e nd, Wp.node e = some nd ↔ a.nodes e.val = some nd) (hle : CellsLe rc (av a))
    (htree : ∀ e, Below index rc root e → ∃ nd, rc.node (index e) = some nd) {e m : U32}
    (hb : Below index rc root e) (h : CTermNames Wp.node e m) :
    ∃ x, Below index rc root x ∧
      ((∃ ls, rc.node (index x) = some (.const m ls)) ∨ (∃ i y, rc.node (index x) = some (.proj m i y))) := by
  have hcell : ∀ {e : U32} {X : expr_ast.Node}, Below index rc root e → Wp.node e = some X →
      rc.node (index e) = some (nodeV X) := by
    intro e X hbe hX
    obtain ⟨y, hy⟩ := htree e hbe
    have hav : (av a).node (index e) = some (nodeV X) := by
      simp only [av, index]
      rw [(hnode e X).mp hX]
      rfl
    rw [hle.1 _ _ hy] at hav
    rw [hy, hav]
  induction h with
  | const hX => exact ⟨_, hb, .inl ⟨_, hcell hb hX⟩⟩
  | projOwner hX => exact ⟨_, hb, .inr ⟨_, _, hcell hb hX⟩⟩
  | projRecv hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | appL hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | appR hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | lamDom hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | lamBody hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | piDom hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | piBody hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | letTy hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | letVal hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))
  | letBody hX _ ih => exact ih (.child hb (hcell hb hX) (by simp [NodeView.children, nodeV]))

/-- A physical row edge from the physical row of a cut row names a slot that row mentions in its own cells. -/
theorem mentions_of_edge {Wp : Layered.Nbe.World} {a : CapturedArenas} {r : PlacedRow U32} {n m : U32}
    {d : DeclInfo} (hnode : ∀ e nd, Wp.node e = some nd ↔ a.nodes e.val = some nd) (hle : CellsLe r.cells (av a))
    (htree : RowView.treeIn index r.cells r.row) (hd : Wp.decl n = some d) (hview : viewRow d = RowView.toInfo r.row)
    (he : CRowEdge Wp n m) : RowView.mentions index r.cells r.row m := by
  have hty : r.row.ty = d.ty := (congrArg InfoView.ty hview).symm
  have hkind : r.row.kind = kindV d.kind := (congrArg InfoView.kind hview).symm
  have hterm : ∀ root ∈ RowView.termRoots r.row, CTermNames Wp.node root m → RowView.mentions index r.cells r.row m :=
    fun root hroot hc => .inl ⟨root, hroot, below_of_cterm hnode hle (htree root hroot) .root hc⟩
  cases he with
  | ty hd' hc =>
    rw [hd] at hd'; cases hd'
    exact hterm _ (by simp [RowView.termRoots, hty]) hc
  | defVal hd' _ hk hc =>
    rw [hd] at hd'; cases hd'
    exact hterm _ (by simp [RowView.termRoots, hkind, hk, kindV]) hc
  | recRuleCtor hd' hk hr =>
    rw [hd] at hd'; cases hd'
    exact .inr (by rw [hkind, hk]; exact .inr ⟨ruleV _, List.mem_map_of_mem hr, rfl⟩)
  | recRuleRhs hd' hk hr hc =>
    rw [hd] at hd'; cases hd'
    refine hterm _ ?_ hc
    simp only [RowView.termRoots, hkind, hk, kindV, List.mem_cons, List.mem_map]
    exact .inr ⟨ruleV _, ⟨_, hr, rfl⟩, rfl⟩
  | ctorInduct hd' hk =>
    rw [hd] at hd'; cases hd'
    exact .inr (by rw [hkind, hk]; rfl)
  | recInduct hd' hk =>
    rw [hd] at hd'; cases hd'
    exact .inr (by rw [hkind, hk]; exact .inl rfl)
  | indCtor hd' hk hc =>
    rw [hd] at hd'; cases hd'
    exact .inr (by rw [hkind, hk]; exact .inl hc)
  | indAll hd' hk hm =>
    rw [hd] at hd'; cases hd'
    exact .inr (by rw [hkind, hk]; exact .inr hm)

/-- The footprint of a check reaches only rows in its closed list, and its safe rows are rows of safe records. -/
theorem footIn_of_closed_rows {rows : List (PlacedRow U32)} {a : CapturedArenas} {Wp : Layered.Nbe.World} {g : GenContextC}
    {K : U32 → Prop} (hclosed : ∀ r ∈ rows, RowView.treeIn index r.cells r.row ∧
      ∀ m, RowView.mentions index r.cells r.row m →
        ∃ r' ∈ rows, decodeName index r.cells m = some r'.name) (hle : ∀ r ∈ rows, CellsLe r.cells (av a))
    (hnode : ∀ e nd, Wp.node e = some nd ↔ a.nodes e.val = some nd)
    (hall : ∀ r ∈ rows, ∀ s, decodeName index (av a) s = some r.name →
      ∃ d, Wp.decl s = some d ∧ viewRow d = RowView.toInfo r.row)
    (hkeys : ∀ n, K n → (∃ d, Wp.decl n = some d) → ∃ r ∈ rows, decodeName index (av a) n = some r.name)
    (hspell : ∀ sp n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
      ∃ r ∈ rows, decodeName index (av a) n = some r.name)
    (hsafe : ∀ r ∈ rows, RowView.Safe r.row → r.safeRecord = true) :
    ∀ n d, CFootprint Wp g K n → Wp.decl n = some d → d.Safe →
      ∃ r ∈ rows, r.safeRecord = true ∧ decodeName index (av a) n = some r.name := by
  have hrow : ∀ n, CFootprint Wp g K n → ∀ d, Wp.decl n = some d →
      ∃ r ∈ rows, decodeName index (av a) n = some r.name ∧ viewRow d = RowView.toInfo r.row := by
    have hfun : ∀ {n d} {r : PlacedRow U32}, r ∈ rows → Wp.decl n = some d →
        decodeName index (av a) n = some r.name → viewRow d = RowView.toInfo r.row := by
      intro n d r hr hd hn
      obtain ⟨d', hd', hv⟩ := hall r hr n hn
      rw [hd] at hd'; cases hd'
      exact hv
    intro n hfp
    induction hfp with
    | ofKey hk =>
      intro d hd
      obtain ⟨r, hr, hn⟩ := hkeys _ hk ⟨d, hd⟩
      exact ⟨r, hr, hn, hfun hr hd hn⟩
    | ofSpelling hs =>
      intro d hd
      obtain ⟨sp, -, hsp⟩ := hs
      obtain ⟨r, hr, hn⟩ := hspell sp _ hsp ⟨d, hd⟩
      exact ⟨r, hr, hn, hfun hr hd hn⟩
    | @step n m _ he ih =>
      intro dm hdm
      have hdn : ∃ d, Wp.decl n = some d := by cases he <;> exact ⟨_, ‹_›⟩
      obtain ⟨dn, hdn⟩ := hdn
      obtain ⟨r, hr, _, hv⟩ := ih dn hdn
      obtain ⟨htree, hment⟩ := hclosed r hr
      obtain ⟨r', hr', hn'⟩ := hment m (mentions_of_edge hnode (hle r hr) htree hdn hv he)
      have hn'' := decodeName_mono index (hle r hr) hn'
      exact ⟨r', hr', hn'', hfun hr' hdm hn''⟩
  intro n d hfp hd hs
  obtain ⟨r, hr, hn, hv⟩ := hrow n hfp d hd
  have hrs : RowView.Safe r.row := by
    have hu := congrArg InfoView.unsafeFlag hv
    have hp := congrArg InfoView.partialFlag hv
    simp only [viewRow, RowView.toInfo] at hu hp
    exact ⟨hu ▸ hs.1, hp ▸ hs.2⟩
  exact ⟨r, hr, hsafe r hr hrs, hn⟩

/-- The footprint of a check reaches only rows of the cut, and its safe rows are rows of safe records. -/
theorem footIn_of_closed {h : Cut U32} {a : CapturedArenas} {Wp : Layered.Nbe.World} {g : GenContextC}
    {K : U32 → Prop} (hclosed : RowsClosed index h) (hle : ∀ r ∈ h.rows index, CellsLe r.cells (av a))
    (hnode : ∀ e nd, Wp.node e = some nd ↔ a.nodes e.val = some nd)
    (hall : ∀ r ∈ h.rows index, ∀ s, decodeName index (av a) s = some r.name →
      ∃ d, Wp.decl s = some d ∧ viewRow d = RowView.toInfo r.row)
    (hkeys : ∀ n, K n → (∃ d, Wp.decl n = some d) → ∃ r ∈ h.rows index, decodeName index (av a) n = some r.name)
    (hspell : ∀ sp n, g.resolve sp = some n → (∃ d, Wp.decl n = some d) →
      ∃ r ∈ h.rows index, decodeName index (av a) n = some r.name)
    (hsafe : ∀ r ∈ h.rows index, RowView.Safe r.row → r.safeRecord = true) :
    ∀ n d, CFootprint Wp g K n → Wp.decl n = some d → d.Safe →
      ∃ r ∈ h.rows index, r.safeRecord = true ∧ decodeName index (av a) n = some r.name :=
  footIn_of_closed_rows (fun r hr => ⟨(hclosed r hr).1, (hclosed r hr).2.1⟩)
    hle hnode hall hkeys hspell hsafe

end Layered.Session
