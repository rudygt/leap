import Layered.Session.Agree
import Layered.Session.Spelling

/-!
# Declared rows closed by a cut

When every declared row of an input is a named row of a well-formed, closed cut whose cells lie below the input's cells, the names the declared rows reach are declared. A declared row is a placed row of the cut with the row's view; its roots and block metadata are the view's term roots and kind metadata; the cells at and below a root are the row's own cells; a slot the row mentions decodes to a row of the cut, whose key is that slot, since one slot denotes each name; and a literal's support name is the name of a row of the cut, whose slot the name's text maps to.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel Leap.EndStatement Leap.SessionTheory
open Layered.Check Layered.Nbe Layered.Nbe.Physical Layered.Terms Leap.Refinement.Levels

namespace Layered.Session

/-! ### Placed rows and named rows -/

/-- A row of a record whose key decodes at the record's cells is placed. -/
theorem placed_of_mem {q : RecordView U32} (hlen : (q.placed index).length = q.rows.length) {k : U32}
    {r : RowView U32} {i : Nat} (hi : ((k, r), i) ∈ q.rows.zipIdx) :
    ∃ y ∈ q.placed index, y.row = r ∧ y.cells = q.after ∧ decodeName index q.after k = some y.name := by
  have hlen' : (q.placed index).length = q.rows.zipIdx.length := by rw [List.length_zipIdx]; exact hlen
  unfold RecordView.placed at hlen' ⊢
  obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (List.filterMap_length_eq_length.mp hlen' _ hi)
  refine ⟨y, List.mem_filterMap.mpr ⟨_, hi, hy⟩, ?_⟩
  dsimp only at hy
  obtain ⟨nm, hnm, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ⟨rfl, rfl, hnm⟩

/-- A placed row is a row of its record, at the record's cells, named by its key there. -/
theorem named_of_placed {q : RecordView U32} {y : PlacedRow U32} (hy : y ∈ q.placed index) :
    ∃ k i, ((k, y.row), i) ∈ q.rows.zipIdx ∧ y.cells = q.after ∧ decodeName index q.after k = some y.name := by
  unfold RecordView.placed at hy
  obtain ⟨⟨⟨k, r⟩, i⟩, hi, hy⟩ := List.mem_filterMap.mp hy
  dsimp only at hy
  obtain ⟨nm, hnm, rfl⟩ := Option.map_eq_some_iff.mp hy
  exact ⟨k, i, hi, rfl, hnm⟩

theorem qv_rows (q : SubmittedRecord) : (qv q).rows = q.rows.rows.map fun x => (x.1, rowV x.2) := rfl

/-- A named row of a well-formed cut is one of its placed rows. -/
theorem placed_of_named {H : HistoryCut} (hwf : CutWF index (v H)) {k : U32} {o : Occurrence} {d : env.Decl}
    {a : CapturedArenas} (h : (k, o, d, a) ∈ cutNamedRows H) :
    ∃ r ∈ (v H).rows index, r.row = rowV d ∧ r.cells = av a ∧ decodeName index (av a) k = some r.name := by
  induction H with
  | fresh _ => simp [cutNamedRows] at h
  | snoc H q ih =>
    have hwf' : CutWF index ((v H).snoc (qv q)) := hwf
    change ∃ r ∈ (v H).rows index ++ (qv q).placed index,
      r.row = rowV d ∧ r.cells = av a ∧ decodeName index (av a) k = some r.name
    simp only [cutNamedRows, List.mem_append, List.mem_map] at h
    rcases h with h | ⟨⟨⟨k', d'⟩, i⟩, hi, he⟩
    · obtain ⟨r, hr, h1⟩ := ih hwf'.pred h
      exact ⟨r, List.mem_append_left _ hr, h1⟩
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl, rfl⟩ := he
      have hi' : ((k', rowV d'), i) ∈ (qv q).rows.zipIdx := by
        rw [qv_rows, List.zipIdx_map]
        exact List.mem_map.mpr ⟨((k', d'), i), hi, rfl⟩
      obtain ⟨y, hy, h1, h2, h3⟩ := placed_of_mem hwf'.length hi'
      exact ⟨y, List.mem_append_right _ hy, h1, h2, h3⟩

/-- A placed row of a cut is one of its named rows. -/
theorem named_of_cut {H : HistoryCut} {r : PlacedRow U32} (hr : r ∈ (v H).rows index) :
    ∃ k o d a, (k, o, d, a) ∈ cutNamedRows H ∧ r.row = rowV d ∧ r.cells = av a ∧
      decodeName index (av a) k = some r.name := by
  induction H with
  | fresh _ => simp [v, Cut.rows] at hr
  | snoc H q ih =>
    have hr' : r ∈ (v H).rows index ++ (qv q).placed index := hr
    rcases List.mem_append.mp hr' with hr | hr
    · obtain ⟨k, o, d, a, hm, h1⟩ := ih hr
      exact ⟨k, o, d, a, by simp only [cutNamedRows]; exact List.mem_append_left _ hm, h1⟩
    · obtain ⟨k, i, hi, h2, h3⟩ := named_of_placed hr
      rw [qv_rows, List.zipIdx_map] at hi
      obtain ⟨⟨⟨k', d⟩, i'⟩, hi0, he⟩ := List.mem_map.mp hi
      simp only [Prod.map, id, Prod.mk.injEq] at he
      obtain ⟨⟨rfl, hrow⟩, rfl⟩ := he
      refine ⟨k', { epoch := q.epoch, eventIdx := q.captured.eventIdx, rowInBlock := i' }, d, q.rows.postArenas, ?_,
        hrow.symm, h2, h3⟩
      simp only [cutNamedRows]
      exact List.mem_append_right _ (List.mem_map.mpr ⟨((k', d), i'), hi0, rfl⟩)

/-! ### Decoding in an input's key cells -/

theorem keyV_root {k : env.NameKey} (h : keyV k = some .root) : k = .Root := by
  cases k with
  | Root => rfl
  | Str p s => simp [keyV] at h
  | Num p n => simp [keyV] at h

theorem keyV_str {k : env.NameKey} {p : U32} {s : String} (h : keyV k = some (.str p s)) :
    ∃ x, k = .Str p x ∧ strToUTF8? x = some s := by
  cases k with
  | Root => simp [keyV] at h
  | Str p' x =>
    simp only [keyV, Option.map_eq_some_iff, KeyView.str.injEq] at h
    obtain ⟨s', hs, rfl, rfl⟩ := h
    exact ⟨x, rfl, hs⟩
  | Num _ _ => simp [keyV] at h

theorem keyV_num {k : env.NameKey} {p : U32} {m : Nat} (h : keyV k = some (.num p m)) :
    ∃ x, k = .Num p x ∧ x.val = m := by
  cases k with
  | Root => simp [keyV] at h
  | Str _ _ => simp [keyV] at h
  | Num p' x =>
    simp only [keyV, Option.some.injEq, KeyView.num.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨x, rfl, rfl⟩

/-- Structural decoding in the view of captured key cells is structural decoding of the cells. -/
theorem keyDenotes_of_av {a : CapturedArenas} {s : U32} {nm : Lean.Name} (h : NameDenotes index (av a).key s nm) :
    NameKeyDenotes a.keys s nm := by
  induction h with
  | root hk =>
    obtain ⟨k, hk1, hk2⟩ := Option.bind_eq_some_iff.mp hk
    have := keyV_root hk2
    subst this
    exact .root hk1
  | str hk _ ih =>
    obtain ⟨k, hk1, hk2⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨x, rfl, hx⟩ := keyV_str hk2
    exact .str hk1 hx ih
  | num hk _ ih =>
    obtain ⟨k, hk1, hk2⟩ := Option.bind_eq_some_iff.mp hk
    obtain ⟨x, rfl, rfl⟩ := keyV_num hk2
    exact .num hk1 ih

theorem keyDenotes_of_decode {a : CapturedArenas} {s : U32} {nm : Lean.Name}
    (h : decodeName index (av a) s = some nm) : NameKeyDenotes a.keys s nm :=
  keyDenotes_of_av ((decodeName_eq_some index).mp h)

/-! ### Declared rows against the rows of a cut -/

section Rows

variable {H : HistoryCut} {inp : parse.Input}

/-- A declared row is a row of the cut, named by its slot. -/
theorem row_of_decl (hwf : CutWF index (v H)) (hcat : PhysicalCatalogueEq inp (cutInstalledEntries H)) {m : U32}
    {d : env.Decl} (hd : lookupDeclInMap inp.env.decls m = Result.ok (some d)) :
    ∃ r ∈ (v H).rows index, r.row = rowV d ∧ decodeName index r.cells m = some r.name := by
  obtain ⟨e, he, rfl, rfl⟩ := hcat.2.2 m d hd
  simp only [cutInstalledEntries, List.mem_map] at he
  obtain ⟨⟨k, o, d', a⟩, hm, rfl⟩ := he
  obtain ⟨r, hr, h1, h2, h3⟩ := placed_of_named hwf hm
  exact ⟨r, hr, h1, by rw [h2]; exact h3⟩

/-- A row of the cut is declared at a slot that denotes its name in the input's key cells. -/
theorem decl_of_row (hcells : ∀ r ∈ (v H).rows index, CellsLe r.cells (av (captureArenas inp)))
    (hcat : PhysicalCatalogueEq inp (cutInstalledEntries H)) {r : PlacedRow U32} (hr : r ∈ (v H).rows index) :
    ∃ k d, lookupDeclInMap inp.env.decls k = Result.ok (some d) ∧ r.row = rowV d ∧
      NameKeyDenotes (arenaCell inp.env.name_keys) k r.name := by
  obtain ⟨k, o, d, a, hm, h1, h2, h3⟩ := named_of_cut hr
  have hin : ({ key := k, occ := o, settled := true, decl := d } : InstalledEntry) ∈ cutInstalledEntries H :=
    List.mem_map.mpr ⟨_, hm, rfl⟩
  exact ⟨k, d, hcat.2.1 _ hin, h1,
    keyDenotes_of_decode (decodeName_mono index (hcells r hr) (by rw [h2]; exact h3))⟩

/-- A slot a row of a closed cut mentions is declared. -/
theorem decl_of_mention (hcl : RowsClosed index (v H))
    (hcells : ∀ r ∈ (v H).rows index, CellsLe r.cells (av (captureArenas inp))) (hkeys : NameKeysOK inp.env)
    (hcat : PhysicalCatalogueEq inp (cutInstalledEntries H)) {r : PlacedRow U32} (hr : r ∈ (v H).rows index)
    {s : U32} (hs : RowView.mentions index r.cells r.row s) : ∃ d', lookupDeclInMap inp.env.decls s = Result.ok (some d') := by
  obtain ⟨r', hr', hdec⟩ := (hcl r hr).2.1 s hs
  obtain ⟨k, d', hk, -, hden⟩ := decl_of_row hcells hcat hr'
  have hden' : NameKeyDenotes (arenaCell inp.env.name_keys) s r'.name :=
    keyDenotes_of_decode (decodeName_mono index (hcells r hr) hdec)
  rw [denotes_inj hkeys.tables hden' hden]
  exact ⟨d', hk⟩

end Rows

/-! ### Roots, metadata and cells of a row's view -/

theorem termRoots_rowV (d : env.Decl) : RowView.termRoots (rowV d) = declRoots d := by
  simp only [RowView.termRoots, declRoots, rowV]
  cases d.kind <;> simp [kindV, ruleV]

theorem mentions_of_meta {c : Cells U32} {d : env.Decl} {n : U32} (h : n ∈ declMeta d) :
    RowView.mentions index c (rowV d) n := by
  right
  simp only [rowV]
  unfold declMeta at h
  cases hk : d.kind <;> rw [hk] at h <;> simp only [kindV] <;> simp_all [ruleV]
  rcases h with h | ⟨a, ha, rfl⟩
  · exact .inl h
  · exact .inr ⟨a, ha, rfl⟩

theorem children_nodeV (x : expr_ast.Node) : NodeView.children (nodeV x) = nodeChildren x := by
  cases x <;> rfl

theorem consts_nodeV {x : expr_ast.Node} {n : U32} (h : n ∈ nodeConsts x) :
    (∃ ls, nodeV x = .const n ls) ∨ (∃ i y, nodeV x = .proj n i y) := by
  cases x <;> simp_all [nodeConsts, nodeV]

/-- An occupied slot of a row's cells below a captured input holds the view of the input's node. -/
theorem node_view {c : Cells U32} {a : CapturedArenas} (hc : CellsLe c (av a)) {e : U32} {x : expr_ast.Node}
    (hocc : ∃ nd, c.node (index e) = some nd) (hx : a.nodes e.val = some x) : c.node (index e) = some (nodeV x) := by
  obtain ⟨nd, hnd⟩ := hocc
  have h1 := hc.1 _ _ hnd
  have h2 : (av a).node (index e) = some (nodeV x) := by
    change (a.nodes e.val).map nodeV = some (nodeV x)
    rw [hx]; rfl
  rw [hnd, ← Option.some.inj (h1.symm.trans h2)]

section Walks

variable {c : Cells U32} {a : CapturedArenas} (hc : CellsLe c (av a)) {row : RowView U32}
  (htree : RowView.treeIn index c row) {root : U32} (hroot : root ∈ RowView.termRoots row)
include hc htree hroot

/-- A constant reached from a slot below a root is a constant or projection cell below the root in the row's cells. -/
theorem mentions_of_reach {u n : U32} (h : ConstReach a.nodes u n) (hb : Below index c root u) :
    RowView.mentions index c row n := by
  induction h with
  | here hx hn =>
    have hnode := node_view hc (htree root hroot _ hb) hx
    left
    refine ⟨root, hroot, _, hb, ?_⟩
    rcases consts_nodeV hn with ⟨ls, hl⟩ | ⟨i, y, hl⟩
    · exact .inl ⟨ls, by rw [hnode, hl]⟩
    · exact .inr ⟨i, y, by rw [hnode, hl]⟩
  | child hx hcx _ ih =>
    exact ih (.child hb (node_view hc (htree root hroot _ hb) hx) (by rw [children_nodeV]; exact hcx))

/-- A node below a root in the input is below it in the row's cells. -/
theorem below_of_nodeBelow {e : U32} (h : NodeBelow a.nodes root e) : Below index c root e := by
  induction h with
  | root => exact .root
  | child _ hx hcx ih =>
    exact .child ih (node_view hc (htree root hroot _ ih) hx) (by rw [children_nodeV]; exact hcx)

end Walks

/-! ### Literal support names -/

theorem natLit_strLit : ∀ nm ∈ natLitNames, nm ∈ strLitNames := by decide

theorem strLit_fixed : ∀ nm ∈ strLitNames, nm ∈ fixedSpellings := by decide

/-- The unescaped dotted text of a name with a string last component. -/
theorem toStringWithSep_str (p : Lean.Name) (s : String) (hp : p ≠ .anonymous) :
    (Lean.Name.str p s).toStringWithSep "." false = p.toStringWithSep "." false ++ "." ++ s := by
  cases p with
  | anonymous => exact absurd rfl hp
  | str _ _ => rfl
  | num _ _ => rfl

/-- The unescaped dotted text of a plain name has its display bytes. -/
theorem plain_text_bytes : ∀ {nm : Lean.Name}, PlainName nm → nm ≠ .anonymous →
    (nm.toStringWithSep "." false).toList.map Char.toNat = joinBytes nm
  | .anonymous, _, h => absurd rfl h
  | .num _ _, h, _ => h.elim
  | .str p c, ⟨hp, _⟩, _ => by
    cases p with
    | anonymous => rfl
    | str p' c' =>
      rw [toStringWithSep_str _ _ (by simp), String.toList_append, String.toList_append, List.map_append,
        List.map_append, plain_text_bytes hp (by simp)]
      simp only [joinBytes, cb, List.append_assoc]
      rfl
    | num _ _ => exact hp.elim

theorem strLit_len : ∀ nm ∈ strLitNames, (joinBytes nm).length ≤ 1000 := by decide

/-- The text of a literal support name is its display bytes. -/
theorem bv_strLit {nm : Lean.Name} (hnm : nm ∈ strLitNames) :
    bv (toStr (nm.toStringWithSep "." false)) = joinBytes nm := by
  obtain ⟨hpl, hne⟩ := fixed_plain nm (strLit_fixed nm hnm)
  have hb := plain_text_bytes hpl hne
  have hlen : (nm.toStringWithSep "." false).length ≤ 1000 := by
    have h := congrArg List.length hb
    rw [List.length_map, String.length_toList] at h
    rw [h]
    exact strLit_len nm hnm
  have ha : ∀ c ∈ (nm.toStringWithSep "." false).toList, c.toNat < 128 := fun c hc =>
    joinBytes_lt hpl _ (hb ▸ List.mem_map_of_mem (f := Char.toNat) hc)
  unfold bv
  rw [toStr_ascii (lit_fits _ hlen) ha, hb]

/-- A literal support name denoted by a declared slot is spelled. -/
theorem spelled_of_slot {ev : env.Environment} (hkeys : NameKeysOK ev) {nm : Lean.Name} (hnm : nm ∈ strLitNames)
    {k : U32} {d : env.Decl} (hk : lookupDeclInMap ev.decls k = Result.ok (some d))
    (hden : NameKeyDenotes (arenaCell ev.name_keys) k nm) : Spelled ev nm := by
  have hfix := strLit_fixed nm hnm
  obtain ⟨hpl, hne⟩ := fixed_plain nm hfix
  obtain ⟨q, hq, hb⟩ := denotes_display hkeys.tables hden hpl hne
  have hqe : q = toStr (nm.toStringWithSep "." false) := by
    apply Slice.ext
    exact List.map_injective_iff.mpr (fun a b hab => UScalar.eq_of_val_eq hab) (hb.trans (bv_strLit hnm).symm)
  exact ⟨k, d, hqe ▸ hkeys.spelling nm hfix k q hden hq, hden, hk⟩

/-! ### Closure -/

section Closed

variable {H : HistoryCut} {inp : parse.Input} (hwf : CutWF index (v H)) (hcl : RowsClosed index (v H))
  (hcells : ∀ r ∈ (v H).rows index, CellsLe r.cells (av (captureArenas inp))) (hkeys : NameKeysOK inp.env)
  (hcat : PhysicalCatalogueEq inp (cutInstalledEntries H))
include hwf hcl hcells hkeys hcat

/-- Every constant and projection owner below a declared row's roots is declared. -/
theorem consts_of_cut : ∀ m d, lookupDeclInMap inp.env.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ n,
    ConstReach (termCell inp.t.scope) root n → ∃ d', lookupDeclInMap inp.env.decls n = Result.ok (some d') := by
  intro m d hd root hroot n hreach
  obtain ⟨r, hr, hrow, -⟩ := row_of_decl hwf hcat hd
  have hroot' : root ∈ RowView.termRoots r.row := by rw [hrow, termRoots_rowV]; exact hroot
  exact decl_of_mention hcl hcells hkeys hcat hr
    (mentions_of_reach (hcells r hr) (hcl r hr).1 hroot' (a := captureArenas inp) hreach .root)

/-- Every name in a declared row's block metadata is declared. -/
theorem blockMeta_of_cut : ∀ m d, lookupDeclInMap inp.env.decls m = Result.ok (some d) → ∀ n ∈ declMeta d,
    ∃ d', lookupDeclInMap inp.env.decls n = Result.ok (some d') := by
  intro m d hd n hn
  obtain ⟨r, hr, hrow, -⟩ := row_of_decl hwf hcat hd
  exact decl_of_mention hcl hcells hkeys hcat hr (by rw [hrow]; exact mentions_of_meta hn)

/-- A declared row with a natural literal below a root has the literal's support names spelled. -/
theorem nat_of_cut : ∀ m d, lookupDeclInMap inp.env.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ e k,
    NodeBelow (termCell inp.t.scope) root e → termCell inp.t.scope e.val = some (.Nat k) →
    ∀ nm ∈ natLitNames, Spelled inp.env nm := by
  intro m d hd root hroot e k hb he nm hnm
  obtain ⟨r, hr, hrow, -⟩ := row_of_decl hwf hcat hd
  have hroot' : root ∈ RowView.termRoots r.row := by rw [hrow, termRoots_rowV]; exact hroot
  have hbel := below_of_nodeBelow (hcells r hr) (hcl r hr).1 hroot' (a := captureArenas inp) hb
  have hnode := node_view (hcells r hr) ((hcl r hr).1 root hroot' _ hbel) (a := captureArenas inp) he
  obtain ⟨r', hr', rfl⟩ := (hcl r hr).2.2.1 ⟨root, hroot', e, k.val, hbel, hnode⟩ _ hnm
  obtain ⟨k', d', hk', -, hden⟩ := decl_of_row hcells hcat hr'
  exact spelled_of_slot hkeys (natLit_strLit _ hnm) hk' hden

/-- A declared row with a string literal below a root has the literal's support names spelled. -/
theorem str_of_cut : ∀ m d, lookupDeclInMap inp.env.decls m = Result.ok (some d) → ∀ root ∈ declRoots d, ∀ e x,
    NodeBelow (termCell inp.t.scope) root e → termCell inp.t.scope e.val = some (.Str x) →
    ∀ nm ∈ strLitNames, Spelled inp.env nm := by
  intro m d hd root hroot e x hb he nm hnm
  obtain ⟨r, hr, hrow, -⟩ := row_of_decl hwf hcat hd
  have hroot' : root ∈ RowView.termRoots r.row := by rw [hrow, termRoots_rowV]; exact hroot
  have hbel := below_of_nodeBelow (hcells r hr) (hcl r hr).1 hroot' (a := captureArenas inp) hb
  have hnode := node_view (hcells r hr) ((hcl r hr).1 root hroot' _ hbel) (a := captureArenas inp) he
  obtain ⟨r', hr', rfl⟩ := (hcl r hr).2.2.2 ⟨root, hroot', e, x, hbel, hnode⟩ _ hnm
  obtain ⟨k', d', hk', -, hden⟩ := decl_of_row hcells hcat hr'
  exact spelled_of_slot hkeys hnm hk' hden

end Closed

/-- The declarations of an input are closed when every declared row is a named row of a well-formed, closed cut whose cells lie below the input's. -/
theorem declsClosed_of_cut {H : HistoryCut} {inp : parse.Input} (hwf : CutWF index (v H))
    (hcl : RowsClosed index (v H)) (hcells : ∀ r ∈ (v H).rows index, CellsLe r.cells (av (captureArenas inp)))
    (hps : PartialShape inp.env) (hkeys : NameKeysOK inp.env) (hcat : PhysicalCatalogueEq inp (cutInstalledEntries H)) :
    DeclsClosed inp.t inp.env where
  partialShape := hps
  consts := consts_of_cut hwf hcl hcells hkeys hcat
  blockMeta := blockMeta_of_cut hwf hcl hcells hkeys hcat
  nat := nat_of_cut hwf hcl hcells hkeys hcat
  str := str_of_cut hwf hcl hcells hkeys hcat

/-! ### Declaration entry at a ready input -/

end Layered.Session
