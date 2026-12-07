import Layered.Check.ModuleCellPlacement

/-! # Pure wire-level views of decoded `SectionRecords` and unconditional receiver evaluation -/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Leap.Refinement.Models Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Session Layered.Terms

namespace Layered.Check.ModuleCodec

/-! ### Pure wire-level views -/

/-- Little-endian base-2^32 natural value of wire limbs. -/
def wireNatVal (limbs : List Nat) : Nat :=
  limbs.foldr (fun d rest => d + 4294967296 * rest) 0

def wireHintView : DefHint → Metalean.Export.Hints
  | .opaque => .opaque
  | .abbrev => .abbrev
  | .regular p => .regular p

def wireQuotTag : QuotKind → String
  | .type => "type"
  | .ctor => "ctor"
  | .lift => "lift"
  | .ind => "ind"

def wireLevelView (rN rL : WireRow → Nat) : LevelRec → LevelView Nat
  | .zero => .zero
  | .param r => .param (rN r)
  | .succ r => .succ (rL r)
  | .max a b => .max (rL a) (rL b)
  | .imax a b => .imax (rL a) (rL b)

def wireNodeView (rD rL rT : WireRow → Nat) : TermRec → NodeView Nat
  | .bound n => .bound n
  | .sort u => .sort (rL u)
  | .const c us => .const (rD c) (us.map rL)
  | .app f a => .app (rT f) (rT a)
  | .lam d b => .lam (rT d) (rT b)
  | .pi d b => .pi (rT d) (rT b)
  | .letE t v b => .letE (rT t) (rT v) (rT b)
  | .proj n i s => .proj (rD n) i (rT s)
  | .natLit limbs => .natLit (wireNatVal limbs)
  | .strLit s => .strLit s

def wireRuleView (rD rT : WireRow → Nat) (rule : RuleRec) : RuleView Nat :=
  ⟨rD rule.ctor, rule.fields, rT rule.rhs⟩

def wireKindView (rD rL rT : WireRow → Nat) : KindRec → KindView Nat
  | .axiom => .axiomRow
  | .definition body hint => .definition (rT body) (wireHintView hint)
  | .opaque => .opaqueRow
  | .inductive np ni ctors rec refl nested all res idx =>
    .former np ni (ctors.map rD) rec refl nested (all.map rD) (rL res) (rL idx)
  | .ctor owner np nf => .ctor (rD owner) np nf
  | .recursor np ni nm nn k owner rules =>
    .recursor np ni nm nn (rules.map (wireRuleView rD rT)) k (rD owner)
  | .quotient q => .quotient (wireQuotTag q)

def wireIdentityView (rD rT : WireRow → Nat) : IdentityRec → Option (IdentityView Nat)
  | .absent => none
  | .opaqueBody body => some (.body (rT body) false)
  | .theoremFingerprint fp => some (.theoremHash fp)
  | .former np ni ctors all nested rec refl uns =>
    some (.former np ni (ctors.map rD) (all.map rD) nested rec refl uns)
  | .ctor owner np nf uns =>
    some (.ctor (rD owner) np nf uns)

def wireRowView (declName : Nat) (rN rD rL rT : WireRow → Nat) (rec : PayloadRec) : RowView Nat where
  «name» := declName
  params := rec.params.map rN
  ty := rT rec.ty
  kind := wireKindView rD rL rT rec.kind
  unsafeFlag := rec.unsafeFlag
  partialFlag := rec.partialFlag
  identity := wireIdentityView rD rT rec.identity

/-! ### Functoriality under `Reloc` -/

theorem wireLevelView_reloc (ρ : Reloc) (rN rL : WireRow → Nat) (rec : LevelRec) :
    wireLevelView (ρ.name ∘ rN) (ρ.level ∘ rL) rec = LevelView.reloc ρ (wireLevelView rN rL rec) := by
  cases rec <;> rfl

theorem wireNodeView_reloc (ρ : Reloc) (rD rL rT : WireRow → Nat) (rec : TermRec) :
    wireNodeView (ρ.decl ∘ rD) (ρ.level ∘ rL) (ρ.node ∘ rT) rec =
      NodeView.reloc ρ (wireNodeView rD rL rT rec) := by
  cases rec <;> simp [wireNodeView, NodeView.reloc, List.map_map]

theorem wireKindView_reloc (ρ : Reloc) (rD rL rT : WireRow → Nat) (rec : KindRec) :
    wireKindView (ρ.decl ∘ rD) (ρ.level ∘ rL) (ρ.node ∘ rT) rec =
      KindView.reloc ρ (wireKindView rD rL rT rec) := by
  cases rec <;> simp [wireKindView, wireRuleView, KindView.reloc, RuleView.reloc,
    List.map_map, Function.comp_def]

theorem wireIdentityView_reloc (ρ : Reloc) (rD rT : WireRow → Nat) (rec : IdentityRec) :
    wireIdentityView (ρ.decl ∘ rD) (ρ.node ∘ rT) rec =
      (wireIdentityView rD rT rec).map (IdentityView.reloc ρ) := by
  cases rec <;> simp [wireIdentityView, IdentityView.reloc, List.map_map]

theorem wireRowView_reloc (ρ : Reloc) (declName : Nat) (rN rD rL rT : WireRow → Nat) (rec : PayloadRec) :
    let s := wireRowView declName rN rD rL rT rec
    let t := wireRowView (ρ.decl declName) (ρ.name ∘ rN) (ρ.decl ∘ rD) (ρ.level ∘ rL) (ρ.node ∘ rT) rec
    t.name = ρ.decl s.name ∧
    t.params = s.params.map ρ.name ∧
    t.ty = ρ.node s.ty ∧
    t.kind = KindView.reloc ρ s.kind ∧
    t.unsafeFlag = s.unsafeFlag ∧
    t.partialFlag = s.partialFlag ∧
    t.identity = s.identity.map (IdentityView.reloc ρ) := by
  refine ⟨rfl, ?_, rfl, wireKindView_reloc ρ rD rL rT rec.kind, rfl, rfl,
    wireIdentityView_reloc ρ rD rT rec.identity⟩
  simp [wireRowView, List.map_map]

/-! ### Unconditional receiver evaluation against `resolveWire` -/

/-- Convert a decoded `WireRow` back to the extracted `parse.artifact.wire.Row`. -/
def toRustRow (w : WireRow) : parse.artifact.wire.Row where
  slot := UScalar.ofNatCore w.slot.toNat (by
    have h := w.slot.toBitVec.isLt
    simpa [UScalarTy.numBits] using h)
  index := UScalar.ofNatCore w.index.toNat (by
    have h := w.index.toBitVec.isLt
    simpa [UScalarTy.numBits] using h)

theorem toRustRow_wireRow (r : parse.artifact.wire.Row) : toRustRow (wireRow r) = r := by
  rcases r with ⟨s, i⟩
  have hs : UScalar.ofNatCore (UInt32.ofNat s.val).toNat (by
      have h := (UInt32.ofNat s.val).toBitVec.isLt
      simpa [UScalarTy.numBits] using h) = s := by
    apply UScalar.eq_of_val_eq
    simp
  have hi : UScalar.ofNatCore (UInt32.ofNat i.val).toNat (by
      have h := (UInt32.ofNat i.val).toBitVec.isLt
      simpa [UScalarTy.numBits] using h) = i := by
    apply UScalar.eq_of_val_eq
    simp
  simpa [toRustRow, wireRow] using And.intro hs hi

open scoped Classical in
/-- Evaluate a decoded `WireRow` in a receiver's tables and imported dependency slice. -/
noncomputable def resolveWire (rows : parse.artifact.arena.Rows)
    (imports : Slice parse.artifact.InstalledRows)
    (table : parse.artifact.arena.Table) (wire : WireRow) : Nat :=
  if h : ∃ k : U32,
      parse.artifact.arena.resolve (toRustRow wire) rows imports table = Result.ok (.Ok k)
  then (Classical.choose h).val
  else 0

theorem resolveWire_eq {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows}
    {table : parse.artifact.arena.Table} {wire : WireRow} {key : U32}
    (h : WireRefResolves rows imports table wire key) :
    resolveWire rows imports table wire = key.val := by
  obtain ⟨ref, rfl, hRes⟩ := h
  have hRes' : parse.artifact.arena.resolve (toRustRow (wireRow ref)) rows imports table =
      Result.ok (.Ok key) := by
    rwa [toRustRow_wireRow]
  have hex : ∃ k : U32,
      parse.artifact.arena.resolve (toRustRow (wireRow ref)) rows imports table = Result.ok (.Ok k) :=
    ⟨key, hRes'⟩
  simp only [resolveWire, hex, ↓reduceDIte]
  exact congrArg UScalar.val
    (core.result.Result.Ok.inj (Result.ok_injective ((Classical.choose_spec hex).symm.trans hRes')))

private theorem resolveWire_list_eq {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows}
    {table : parse.artifact.arena.Table} {wires : List WireRow} {keys : List U32}
    (h : List.Forall₂ (WireRefResolves rows imports table) wires keys) :
    keys.map UScalar.val = wires.map (resolveWire rows imports table) := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    simp only [List.map_cons, resolveWire_eq a, ih]

private theorem resolveWire_rules_eq {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows}
    {wires : List RuleRec} {rules : List env.Rule}
    (h : List.Forall₂ (PayloadRuleRead rows imports) wires rules) :
    rules.map (fun r => ⟨r.ctor.val, r.nfields.val, r.rhs.val⟩) =
      wires.map (wireRuleView (resolveWire rows imports .Declarations)
        (resolveWire rows imports .Terms)) := by
  induction h with
  | nil => rfl
  | cons a _ ih =>
    obtain ⟨hCtor, hFields, hRhs⟩ := a
    simp only [List.map_cons, wireRuleView, resolveWire_eq hCtor, hFields, resolveWire_eq hRhs, ih]

private theorem payloadHintRead_eq_wireHintView {h : DefHint} {stored : env.Hints}
    (p : PayloadHintRead h stored) : hintsV stored = wireHintView h := by
  cases h <;> cases stored <;> simp_all [PayloadHintRead, hintsV, wireHintView]

private theorem payloadQuotKindRead_eq_wireQuotTag {q : QuotKind} {s : String}
    (p : PayloadQuotKindRead q s) : s = wireQuotTag q := by
  cases q <;> exact p

/-- Every field of a decoded declaration row installed by the section reader equals
`wireRowView` evaluated at `resolveWire` on the section's tables and imported slice. -/
theorem artifactRow_eq_wireRowView {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows}
    {rec : PayloadRec} {row : env.Decl}
    (h : PayloadFieldsRead rows imports rec row) :
    artifactRow row =
      wireRowView row.name.val
        (resolveWire rows imports .Names)
        (resolveWire rows imports .Declarations)
        (resolveWire rows imports .Levels)
        (resolveWire rows imports .Terms) rec := by
  obtain ⟨hUns, hPart, hParams, hTy, hKind, hId⟩ := h
  have hKindEq : kindIndex (kindV row.kind) =
      wireKindView (resolveWire rows imports .Declarations)
        (resolveWire rows imports .Levels) (resolveWire rows imports .Terms) rec.kind := by
    cases hwk : rec.kind <;> rw [hwk] at hKind
    all_goals cases hk : row.kind <;> rw [hk] at hKind <;> try exact hKind.elim
    · rfl
    · simp only [kindV, kindIndex, wireKindView, resolveWire_eq hKind.1,
        payloadHintRead_eq_wireHintView hKind.2]
    · rfl
    · obtain ⟨hp, hi, hrec, hrefl, hn, hcs, ha, hres, hidx⟩ := hKind
      simp only [kindV, kindIndex, wireKindView, hp, hi, hrec, hrefl, hn,
        resolveWire_list_eq hcs, resolveWire_list_eq ha, resolveWire_eq hres, resolveWire_eq hidx]
    · obtain ⟨ho, hp, hf⟩ := hKind
      simp only [kindV, kindIndex, wireKindView, resolveWire_eq ho, hp, hf]
    · obtain ⟨hp, hi, hm, hn, hk', ho, hrs⟩ := hKind
      simp only [kindV, kindIndex, wireKindView, hp, hi, hm, hn, hk', resolveWire_eq ho,
        List.map_map, Function.comp_def, ruleV]
      congr 1
      exact resolveWire_rules_eq hrs
    · simp only [kindV, kindIndex, wireKindView, payloadQuotKindRead_eq_wireQuotTag hKind]
  have hIdEq : (row.identity.map identityV).map identityIndex =
      wireIdentityView (resolveWire rows imports .Declarations)
        (resolveWire rows imports .Terms) rec.identity := by
    cases hwi : rec.identity <;> rw [hwi] at hId
    all_goals cases hid : row.identity <;> rw [hid] at hId <;> try exact hId.elim
    · rfl
    · obtain ⟨v, hd, hv⟩ := hId
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) = _
      rw [hd]
      simp only [identityV, identityIndex, wireIdentityView, resolveWire_eq hv]
    · obtain ⟨raw, hd, hfp⟩ := hId
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) = _
      rw [hd]
      simp only [identityV, identityIndex, wireIdentityView, hfp]
    · obtain ⟨p, i, cs, a, n, r, rf, u, hd, hp, hi, hn, hr, hrf, hu, hcs, ha⟩ := hId
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) = _
      rw [hd]
      simp only [identityV, identityIndex, wireIdentityView, hp, hi, hn, hr, hrf, hu,
        resolveWire_list_eq hcs, resolveWire_list_eq ha]
    · obtain ⟨o, p, f, u, hd, ho, hp, hf, hu⟩ := hId
      change some (identityIndex (identityV (alloc.sync.Arc.deref _))) = _
      rw [hd]
      simp only [identityV, identityIndex, wireIdentityView, resolveWire_eq ho, hp, hf, hu]
  have hParamsEq := resolveWire_list_eq hParams
  have hTyEq := resolveWire_eq hTy
  cases row
  simp only [artifactRow, rowV, wireRowView] at hKindEq hIdEq hParamsEq hTyEq hUns hPart ⊢
  rw [hParamsEq, hTyEq, hKindEq, hUns, hPart, hIdEq]

/-- Unconditional evaluation of every installed declaration row at a returning import
against the independently decoded `SectionRecords.payload`. -/
theorem ReceiverLocalAt.installed_eq_wireRowView {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) {i : Nat} {rec : PayloadRec}
    (hRec : l.records.payload[i]? = some rec) :
    ∃ native : env.Decl,
      l.declarations.flatten[i]? = some native ∧
      lookupDeclInMap l.after.env.decls native.name = Result.ok (some native) ∧
      artifactRow native =
        wireRowView native.name.val
          (resolveWire l.bind.rows l.bind.replay.imported.deref .Names)
          (resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations)
          (resolveWire l.bind.rows l.bind.replay.imported.deref .Levels)
          (resolveWire l.bind.rows l.bind.replay.imported.deref .Terms) rec := by
  obtain ⟨native, hDecl, hFields, hLookup⟩ := l.payload_at hRec
  exact ⟨native, hDecl, hLookup, artifactRow_eq_wireRowView hFields⟩

/-- External-source / arbitrary-decoded `RowPlaced` bridge: any source `(srcCells, srcRow)`
matching `wireRowView` on the same decoded `PayloadRec` (e.g., from `ExternalBytesEq` or a
writer) gives full `RowPlaced` against the receiver's installed row whenever the operand
resolutions and cell trees commute with `ρ`. -/
theorem external_source_row_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {srcCells : Cells Nat} {srcRow : RowView Nat} {ρ : Reloc}
    (l : ReceiverLocalAt I a epoch) {i : Nat} {rec : PayloadRec}
    (hRec : l.records.payload[i]? = some rec)
    {srcName : Nat} {srcN srcD srcL srcT : WireRow → Nat}
    (hSrcRow : srcRow = wireRowView srcName srcN srcD srcL srcT rec)
    (hName : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Names w = ρ.name (srcN w))
    (hDecl : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w))
    (hLevel : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Levels w = ρ.level (srcL w))
    (hTerm : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Terms w = ρ.node (srcT w))
    (hRowName : ∀ native : env.Decl, l.declarations.flatten[i]? = some native →
      native.name.val = ρ.decl srcName)
    (hTrees : ∀ root ∈ RowView.termRoots srcRow, TreePlaced srcCells (artifactCells l.after) ρ root)
    (hLevels : ∀ root ∈ RowView.levelRoots srcRow, LevelsPlaced srcCells (artifactCells l.after) ρ root) :
    ∃ native : env.Decl,
      l.declarations.flatten[i]? = some native ∧
      lookupDeclInMap l.after.env.decls native.name = Result.ok (some native) ∧
      RowPlaced srcCells (artifactCells l.after) ρ srcRow (artifactRow native) := by
  obtain ⟨native, hDeclAt, hLookup, hWire⟩ := l.installed_eq_wireRowView hRec
  have hN : resolveWire l.bind.rows l.bind.replay.imported.deref .Names = ρ.name ∘ srcN := funext hName
  have hD : resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations = ρ.decl ∘ srcD := funext hDecl
  have hL : resolveWire l.bind.rows l.bind.replay.imported.deref .Levels = ρ.level ∘ srcL := funext hLevel
  have hT : resolveWire l.bind.rows l.bind.replay.imported.deref .Terms = ρ.node ∘ srcT := funext hTerm
  rw [hRowName native hDeclAt, hN, hD, hL, hT] at hWire
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := wireRowView_reloc ρ srcName srcN srcD srcL srcT rec
  rw [← hWire, ← hSrcRow] at f1 f2 f3 f4 f5 f6 f7
  exact ⟨native, hDeclAt, hLookup, ⟨f1, f2, f3, f4, f5, f6, f7, hTrees, hLevels⟩⟩

/-! ### Wire operand lists and prefix monotonicity of `resolve` -/

def levelRecRefs : LevelRec → List WireRow
  | .zero | .param _ => []
  | .succ u => [u]
  | .max a b | .imax a b => [a, b]

def termRecTermRefs : TermRec → List WireRow
  | .app f a | .lam f a | .pi f a => [f, a]
  | .letE t v b => [t, v, b]
  | .proj _ _ s => [s]
  | _ => []

def termRecLevelRefs : TermRec → List WireRow
  | .sort u => [u]
  | .const _ us => us
  | _ => []

def payloadRecTermRefs (rec : PayloadRec) : List WireRow :=
  let kindRefs := match rec.kind with
    | .definition body _ => [body]
    | .recursor _ _ _ _ _ _ rules => rules.map RuleRec.rhs
    | _ => []
  let idRefs := match rec.identity with
    | .opaqueBody body => [body]
    | _ => []
  rec.ty :: kindRefs ++ idRefs

def payloadRecLevelRefs (rec : PayloadRec) : List WireRow :=
  match rec.kind with
  | .inductive _ _ _ _ _ _ _ res idx => [res, idx]
  | _ => []

theorem wireLevelView_children (rN rL : WireRow → Nat) (rec : LevelRec) :
    LevelView.children (wireLevelView rN rL rec) = (levelRecRefs rec).map rL := by
  cases rec <;> rfl

theorem wireNodeView_children (rD rL rT : WireRow → Nat) (rec : TermRec) :
    NodeView.children (wireNodeView rD rL rT rec) = (termRecTermRefs rec).map rT := by
  cases rec <;> rfl

theorem wireNodeView_levels (rD rL rT : WireRow → Nat) (rec : TermRec) :
    NodeView.levels (wireNodeView rD rL rT rec) = (termRecLevelRefs rec).map rL := by
  cases rec <;> rfl

theorem wireRowView_termRoots (declName : Nat) (rN rD rL rT : WireRow → Nat) (rec : PayloadRec) :
    RowView.termRoots (wireRowView declName rN rD rL rT rec) = (payloadRecTermRefs rec).map rT := by
  cases hk : rec.kind <;> cases hid : rec.identity <;>
    simp [RowView.termRoots, payloadRecTermRefs, wireRowView, wireKindView, wireIdentityView,
      wireRuleView, hk, hid, List.map_map, Function.comp_def]

theorem wireRowView_levelRoots (declName : Nat) (rN rD rL rT : WireRow → Nat) (rec : PayloadRec) :
    RowView.levelRoots (wireRowView declName rN rD rL rT rec) = (payloadRecLevelRefs rec).map rL := by
  cases hk : rec.kind <;> simp [RowView.levelRoots, payloadRecLevelRefs, wireRowView, wireKindView, hk]

def rowsTableVec (rows : parse.artifact.arena.Rows) : parse.artifact.arena.Table → List U32
  | .Names => rows.names.val
  | .Levels => rows.levels.val
  | .Terms => rows.terms.val
  | .Declarations => rows.declarations.val

def RowsTableExtends (r₁ r₂ : parse.artifact.arena.Rows) (t : parse.artifact.arena.Table) : Prop :=
  ∀ (i : Nat) (k : U32), (rowsTableVec r₁ t)[i]? = some k → (rowsTableVec r₂ t)[i]? = some k

theorem rowsTableExtends_refl (r : parse.artifact.arena.Rows) (t : parse.artifact.arena.Table) :
    RowsTableExtends r r t := fun _ _ h => h

theorem rowsTableExtends_of_take {r₁ r₂ : parse.artifact.arena.Rows} {t : parse.artifact.arena.Table}
    {n : Nat} (h : rowsTableVec r₁ t = (rowsTableVec r₂ t).take n) :
    RowsTableExtends r₁ r₂ t := by
  intro i k hi
  rw [h, List.getElem?_take] at hi
  split at hi
  · exact hi
  · cases hi

private theorem rows_table_spec (rows : parse.artifact.arena.Rows) (table : parse.artifact.arena.Table) :
    ∃ s : Slice U32, rows.table table = Result.ok s ∧ s.val = rowsTableVec rows table := by
  cases table <;> exact ⟨_, rfl, by simp [rowsTableVec, alloc.vec.Vec.deref, Slice.from_val]⟩

theorem resolve_of_table_extends {ref : parse.artifact.wire.Row}
    {r₁ r₂ : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {table : parse.artifact.arena.Table} {key : U32}
    (hExt : RowsTableExtends r₁ r₂ table)
    (hRes : parse.artifact.arena.resolve ref r₁ imports table = Result.ok (.Ok key)) :
    parse.artifact.arena.resolve ref r₂ imports table = Result.ok (.Ok key) := by
  rcases resolve_fields hRes with ⟨hSelf, localRows, hTab₁, hAt₁⟩ | ⟨hSparse, installed, hImp, hGet⟩
  · obtain ⟨s₁, hs₁, hv₁⟩ := rows_table_spec r₁ table
    obtain ⟨s₂, hs₂, hv₂⟩ := rows_table_spec r₂ table
    have hEq := Result.ok_injective (hTab₁.symm.trans hs₁)
    subst hEq
    have hAt₂ : s₂.val[ref.index.val]? = some key := by
      rw [hv₂]
      exact hExt ref.index.val key (hv₁ ▸ hAt₁)
    unfold parse.artifact.arena.resolve
    have hIdx : (UScalar.cast .Usize ref.index).val = ref.index.val := by scalar_tac
    simp only [lift, bind_ok, hSelf, ↓reduceIte, hs₂, slice_get_usize_spec, hIdx, hAt₂,
      core.option.OptionShared0T.copied, core.option.Option.ok_or_else]
  · unfold parse.artifact.arena.resolve at hRes ⊢
    simp only [lift, bind_ok, hSparse, ↓reduceIte] at hRes ⊢
    exact hRes

private theorem installed_get_level_of_level {installed : parse.artifact.InstalledRows}
    {idx : Usize} {key : U32} {flag : Bool}
    (h : installed.level idx = Result.ok (some (key, flag))) :
    installed.get .Levels idx = Result.ok (some key) := by
  unfold parse.artifact.InstalledRows.level at h
  unfold parse.artifact.InstalledRows.get
  simp only [h, bind_ok, core.option.Option.map,
    parse.artifact.InstalledRows.get.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32BoolU32.call_once]
  simp

private theorem rows_level_getElem {rows : parse.artifact.arena.Rows} {idx : Usize}
    {key : U32} {flag : Bool}
    (h : rows.level idx = Result.ok (some (key, flag))) :
    rows.levels.val[idx.val]? = some key := by
  unfold parse.artifact.arena.Rows.level at h
  obtain ⟨o, ho, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  rw [slice_get_usize_spec] at ho
  cases o with
  | none => cases Result.ok_injective h
  | some k =>
    obtain ⟨o1, _, h⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    cases o1 with
    | none => cases Result.ok_injective h
    | some b =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj (Option.some.inj (Result.ok_injective h))
      simpa only [alloc.vec.Vec.deref, Slice.from_val] using Result.ok_injective ho

theorem resolve_of_levelRowAt {ref : parse.artifact.wire.Row}
    {r₁ r₂ : parse.artifact.arena.Rows} {imports : Slice parse.artifact.InstalledRows}
    {key : U32} {flag : Bool}
    (hExt : RowsTableExtends r₁ r₂ .Levels)
    (hLv : LevelRowAt r₁ imports ref key flag) :
    parse.artifact.arena.resolve ref r₂ imports .Levels = Result.ok (.Ok key) := by
  by_cases hSelf : ref.slot = parse.artifact.wire.SELF_SLOT
  · simp only [LevelRowAt, hSelf, ↓reduceIte] at hLv
    have hIdx : (UScalar.cast .Usize ref.index).val = ref.index.val := by scalar_tac
    have hAt₁ : r₁.levels.val[ref.index.val]? = some key := by
      simpa only [hIdx] using rows_level_getElem hLv
    have hAt₂ : r₂.levels.val[ref.index.val]? = some key := hExt ref.index.val key hAt₁
    unfold parse.artifact.arena.resolve
    simp only [lift, bind_ok, hSelf, ↓reduceIte, parse.artifact.arena.Rows.table,
      slice_get_usize_spec, alloc.vec.Vec.deref, Slice.from_val, hIdx, hAt₂,
      core.option.OptionShared0T.copied, core.option.Option.ok_or_else]
  · simp only [LevelRowAt, hSelf, ↓reduceIte] at hLv
    obtain ⟨installed, hImp, hGet⟩ := hLv
    have hSlot : (UScalar.cast .Usize ref.slot).val = ref.slot.val := by scalar_tac
    have hImpRes : parse.artifact.arena.imported_rows ref imports = Result.ok (.Ok installed) := by
      unfold parse.artifact.arena.imported_rows
      simp only [lift, bind_ok, slice_get_usize_spec, hSlot, hImp,
        core.option.OptionShared0T.copied, core.option.Option.ok_or_else]
    have hGetKey := installed_get_level_of_level hGet
    unfold parse.artifact.arena.resolve
    simp only [lift, bind_ok, hSelf, ↓reduceIte, hImpRes, hGetKey, core.option.Option.ok_or_else]

theorem resolve_self_of_getElem {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {table : parse.artifact.arena.Table}
    {w : WireRow} {key : U32}
    (hSelf : w.slot.toNat = parse.artifact.wire.SELF_SLOT.val)
    (hAt : (rowsTableVec rows table)[w.index.toNat]? = some key) :
    WireRefResolves rows imports table w key := by
  refine ⟨toRustRow w, ?_, ?_⟩
  · rcases w with ⟨s, i⟩
    simp [toRustRow, wireRow]
  · obtain ⟨s, hs, hv⟩ := rows_table_spec rows table
    have hSlot : (toRustRow w).slot = parse.artifact.wire.SELF_SLOT := by
      apply UScalar.eq_of_val_eq
      simpa [toRustRow] using hSelf
    have hIdx : (UScalar.cast .Usize (toRustRow w).index).val = w.index.toNat := by
      have : (UScalar.cast .Usize (toRustRow w).index).val = (toRustRow w).index.val := by scalar_tac
      rw [this]; rfl
    unfold parse.artifact.arena.resolve
    simp only [lift, bind_ok, hSlot, ↓reduceIte, hs, slice_get_usize_spec, hIdx, hv, hAt,
      core.option.OptionShared0T.copied, core.option.Option.ok_or_else]

/-! ### Unconditional level and term evaluation against `resolveWire` -/

theorem levelView_eq_wireLevelView {atRows fullRows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {flag : Bool} {rec : LevelRec} {u : Universe}
    (hExtN : RowsTableExtends atRows fullRows .Names)
    (hExtL : RowsTableExtends atRows fullRows .Levels)
    (hRec : LevelRecordAt atRows imports flag rec u) :
    levelView u =
      wireLevelView (resolveWire fullRows imports .Names)
        (resolveWire fullRows imports .Levels) rec ∧
    (∀ w ∈ levelRecRefs rec, ∃ k, WireRefResolves fullRows imports .Levels w k) := by
  cases rec <;> cases u <;> try exact hRec.elim
  case zero.Zero => exact ⟨rfl, by simp [levelRecRefs]⟩
  case param.Param =>
    obtain ⟨_, ref, rfl, hRes⟩ := hRec
    have hW : WireRefResolves fullRows imports .Names (wireRow ref) _ :=
      ⟨ref, rfl, resolve_of_table_extends hExtN hRes⟩
    exact ⟨by simp [levelView, wireLevelView, resolveWire_eq hW], by simp [levelRecRefs]⟩
  case succ.Succ =>
    obtain ⟨ref, rfl, hLv⟩ := hRec
    have hW : WireRefResolves fullRows imports .Levels (wireRow ref) _ :=
      ⟨ref, rfl, resolve_of_levelRowAt hExtL hLv⟩
    exact ⟨by simp [levelView, wireLevelView, resolveWire_eq hW], by
      intro w hw
      simp only [levelRecRefs, List.mem_singleton] at hw
      exact hw ▸ ⟨_, hW⟩⟩
  case max.Max | imax.IMax =>
    obtain ⟨l, r, a, b, rfl, rfl, _, hL, hR⟩ := hRec
    have hWL : WireRefResolves fullRows imports .Levels (wireRow l) _ :=
      ⟨l, rfl, resolve_of_levelRowAt hExtL hL⟩
    have hWR : WireRefResolves fullRows imports .Levels (wireRow r) _ :=
      ⟨r, rfl, resolve_of_levelRowAt hExtL hR⟩
    refine ⟨by simp [levelView, wireLevelView, resolveWire_eq hWL, resolveWire_eq hWR], ?_⟩
    intro w hw
    simp only [levelRecRefs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, hWL⟩
    · exact ⟨_, hWR⟩

theorem wireNatVal_map_val (ds : List U32) :
    wireNatVal (ds.map UScalar.val) = num_bigint.biguint.BigUint.digitsValue ds := by
  induction ds with
  | nil =>
    simp [wireNatVal, num_bigint.biguint.BigUint.digitsValue_nil]
  | cons d rest ih =>
    simp only [wireNatVal, List.map_cons, List.foldr_cons, num_bigint.biguint.BigUint.digitsValue_cons]
    exact congrArg (fun x => d.val + 4294967296 * x) ih

private theorem universe_args_resolveWire {atRows fullRows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows}
    (hExtL : RowsTableExtends atRows fullRows .Levels)
    {ops : List LevelOperand} {levels : alloc.vec.Vec U32} {vs : expr_ast.universe_args.UniverseArgs}
    (hLevels : levels.val = ops.map (·.2.1))
    (hOps : ∀ op ∈ ops, LevelRowAt atRows imports op.1 op.2.1 op.2.2)
    (hArgs : term.universe_args levels.deref = Result.ok vs) :
    (UniverseArgs.toList vs).map UScalar.val =
      (ops.map (wireRow ∘ Prod.fst)).map (resolveWire fullRows imports .Levels) ∧
    (∀ w ∈ ops.map (wireRow ∘ Prod.fst), ∃ k, WireRefResolves fullRows imports .Levels w k) := by
  have hToList : (UniverseArgs.toList vs).map UScalar.val = ops.map (fun op => op.2.1.val) := by
    rw [Layered.Terms.universe_args_toList hArgs]
    simp only [alloc.vec.Vec.deref, Slice.from_val, hLevels, List.map_map, Function.comp_def]
  rw [hToList, List.map_map]
  constructor
  · apply List.map_congr_left
    intro op hMem
    have hW : WireRefResolves fullRows imports .Levels (wireRow op.1) op.2.1 :=
      ⟨op.1, rfl, resolve_of_levelRowAt hExtL (hOps op hMem)⟩
    exact (resolveWire_eq hW).symm
  · intro w hw
    obtain ⟨op, hMem, rfl⟩ := List.mem_map.mp hw
    exact ⟨op.2.1, op.1, rfl, resolve_of_levelRowAt hExtL (hOps op hMem)⟩

theorem physicalNodeV_eq_wireNodeView {atRows fullRows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : TermRec} {node : expr_ast.Node}
    (hExtD : RowsTableExtends atRows fullRows .Declarations)
    (hExtL : RowsTableExtends atRows fullRows .Levels)
    (hExtT : RowsTableExtends atRows fullRows .Terms)
    (hRec : TermNodeAt atRows imports rec node) :
    physicalNodeV node =
      wireNodeView (resolveWire fullRows imports .Declarations)
        (resolveWire fullRows imports .Levels)
        (resolveWire fullRows imports .Terms) rec ∧
    (∀ w ∈ termRecTermRefs rec, ∃ k, WireRefResolves fullRows imports .Terms w k) ∧
    (∀ w ∈ termRecLevelRefs rec, ∃ k, WireRefResolves fullRows imports .Levels w k) := by
  cases rec <;> cases node <;> try exact hRec.elim
  case bound.Bound =>
    have hEq : _ = _ := hRec
    exact ⟨by simp [physicalNodeV, nodeV, wireNodeView, hEq], by simp [termRecTermRefs],
      by simp [termRecLevelRefs]⟩
  case sort.Sort =>
    obtain ⟨ref, flag, rfl, hLv⟩ := hRec
    have hW : WireRefResolves fullRows imports .Levels (wireRow ref) _ :=
      ⟨ref, rfl, resolve_of_levelRowAt hExtL hLv⟩
    refine ⟨by simp [physicalNodeV, nodeV, wireNodeView, resolveWire_eq hW],
      by simp [termRecTermRefs], ?_⟩
    intro w hw
    simp only [termRecLevelRefs, List.mem_singleton] at hw
    exact hw ▸ ⟨_, hW⟩
  case const.Const =>
    obtain ⟨⟨ref, rfl, hDecl⟩, levels, ops, rfl, hLvVal, hOps, hArgs⟩ := hRec
    have hWD : WireRefResolves fullRows imports .Declarations (wireRow ref) _ :=
      ⟨ref, rfl, resolve_of_table_extends hExtD hDecl⟩
    obtain ⟨hUs, hUsRes⟩ := universe_args_resolveWire hExtL hLvVal hOps hArgs
    refine ⟨?_, by simp [termRecTermRefs], hUsRes⟩
    simp only [Layered.Terms.physicalNodeV, Layered.Session.nodeV, wireNodeView,
      resolveWire_eq hWD, hUs]
  case app.App | lam.Lam | pi.Pi =>
    obtain ⟨⟨r₁, rfl, h₁⟩, ⟨r₂, rfl, h₂⟩⟩ := hRec
    have hW₁ : WireRefResolves fullRows imports .Terms (wireRow r₁) _ :=
      ⟨r₁, rfl, resolve_of_table_extends hExtT h₁⟩
    have hW₂ : WireRefResolves fullRows imports .Terms (wireRow r₂) _ :=
      ⟨r₂, rfl, resolve_of_table_extends hExtT h₂⟩
    refine ⟨by simp [physicalNodeV, nodeV, wireNodeView, resolveWire_eq hW₁, resolveWire_eq hW₂], ?_,
      by simp [termRecLevelRefs]⟩
    intro w hw
    simp only [termRecTermRefs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, hW₁⟩
    · exact ⟨_, hW₂⟩
  case letE.Let =>
    obtain ⟨⟨r₁, rfl, h₁⟩, ⟨r₂, rfl, h₂⟩, ⟨r₃, rfl, h₃⟩⟩ := hRec
    have hW₁ : WireRefResolves fullRows imports .Terms (wireRow r₁) _ :=
      ⟨r₁, rfl, resolve_of_table_extends hExtT h₁⟩
    have hW₂ : WireRefResolves fullRows imports .Terms (wireRow r₂) _ :=
      ⟨r₂, rfl, resolve_of_table_extends hExtT h₂⟩
    have hW₃ : WireRefResolves fullRows imports .Terms (wireRow r₃) _ :=
      ⟨r₃, rfl, resolve_of_table_extends hExtT h₃⟩
    refine ⟨by simp [physicalNodeV, nodeV, wireNodeView, resolveWire_eq hW₁, resolveWire_eq hW₂,
      resolveWire_eq hW₃], ?_, by simp [termRecLevelRefs]⟩
    intro w hw
    simp only [termRecTermRefs, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl | rfl
    · exact ⟨_, hW₁⟩
    · exact ⟨_, hW₂⟩
    · exact ⟨_, hW₃⟩
  case proj.Proj =>
    obtain ⟨⟨r₁, rfl, h₁⟩, hIdx, ⟨r₂, rfl, h₂⟩⟩ := hRec
    have hW₁ : WireRefResolves fullRows imports .Declarations (wireRow r₁) _ :=
      ⟨r₁, rfl, resolve_of_table_extends hExtD h₁⟩
    have hW₂ : WireRefResolves fullRows imports .Terms (wireRow r₂) _ :=
      ⟨r₂, rfl, resolve_of_table_extends hExtT h₂⟩
    refine ⟨by simp [physicalNodeV, nodeV, wireNodeView, resolveWire_eq hW₁, hIdx,
      resolveWire_eq hW₂], ?_, by simp [termRecLevelRefs]⟩
    intro w hw
    simp only [termRecTermRefs, List.mem_singleton] at hw
    exact hw ▸ ⟨_, hW₂⟩
  case natLit.Nat words val =>
    obtain ⟨limbs, rfl, hMade⟩ := hRec
    rw [num_bigint.biguint.BigUint.new_spec] at hMade
    have hVal : (alloc.sync.Arc.deref val).val = num_bigint.biguint.BigUint.digitsValue limbs.val :=
      congrArg num_bigint.biguint.BigUint.val (Result.ok_injective hMade).symm
    refine ⟨?_, by simp [termRecTermRefs], by simp [termRecLevelRefs]⟩
    simp only [Layered.Terms.physicalNodeV, Layered.Session.nodeV, wireNodeView,
      wireNatVal_map_val, alloc.sync.Arc.deref] at hVal ⊢
    rw [hVal]
  case strLit.Str =>
    obtain ⟨field, hUtf8, hMade⟩ := hRec
    have hRead := Layered.Session.strToUTF8_of_bytes (Layered.Session.bv_stringOfStr hMade)
    have hEq := Option.some.inj (hRead.symm.trans hUtf8)
    refine ⟨?_, by simp [termRecTermRefs], by simp [termRecLevelRefs]⟩
    simp only [Layered.Terms.physicalNodeV, Layered.Session.nodeV, wireNodeView,
      alloc.sync.Arc.deref] at hEq ⊢
    rw [hEq]

theorem payloadFieldsRead_refs_resolve {rows : parse.artifact.arena.Rows}
    {imports : Slice parse.artifact.InstalledRows} {rec : PayloadRec} {row : env.Decl}
    (h : PayloadFieldsRead rows imports rec row) :
    (∀ w ∈ payloadRecTermRefs rec, ∃ k, WireRefResolves rows imports .Terms w k) ∧
    (∀ w ∈ payloadRecLevelRefs rec, ∃ k, WireRefResolves rows imports .Levels w k) := by
  obtain ⟨_, _, _, hTy, hKind, hId⟩ := h
  have hKindTerms : ∀ w ∈ (match rec.kind with
      | .definition body _ => [body]
      | .recursor _ _ _ _ _ _ rules => rules.map RuleRec.rhs
      | _ => []), ∃ k, WireRefResolves rows imports .Terms w k := by
    intro w hw
    cases hwk : rec.kind <;> rw [hwk] at hKind hw <;> cases hk : row.kind <;> rw [hk] at hKind <;>
      try exact hKind.elim
    all_goals try exact False.elim (List.not_mem_nil hw)
    · simp only [List.mem_singleton] at hw
      exact hw ▸ ⟨_, hKind.1⟩
    · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hw
      obtain ⟨_, _, _, _, _, _, hRules⟩ := hKind
      obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hr
      have hi' : i < _ := hRules.length_eq ▸ hi
      have hRel := (List.forall₂_iff_get.mp hRules).2 i hi hi'
      simp only [List.get_eq_getElem, hAt] at hRel
      exact ⟨_, hRel.2.2⟩
  have hIdTerms : ∀ w ∈ (match rec.identity with
      | .opaqueBody body => [body]
      | _ => []), ∃ k, WireRefResolves rows imports .Terms w k := by
    intro w hw
    cases hwi : rec.identity <;> rw [hwi] at hId hw <;> cases hid : row.identity <;> rw [hid] at hId <;>
      try exact hId.elim
    all_goals try exact False.elim (List.not_mem_nil hw)
    · simp only [List.mem_singleton] at hw
      obtain ⟨_, _, hv⟩ := hId
      exact hw ▸ ⟨_, hv⟩
  constructor
  · intro w hw
    simp only [payloadRecTermRefs, List.cons_append, List.mem_cons, List.mem_append] at hw
    rcases hw with rfl | hK | hI
    · exact ⟨_, hTy⟩
    · exact hKindTerms w hK
    · exact hIdTerms w hI
  · intro w hw
    simp only [payloadRecLevelRefs] at hw
    cases hwk : rec.kind <;> rw [hwk] at hKind hw <;> cases hk : row.kind <;> rw [hk] at hKind <;>
      try exact hKind.elim
    all_goals try exact False.elim (List.not_mem_nil hw)
    obtain ⟨_, _, _, _, _, _, _, hRes, hIdx⟩ := hKind
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl
    · exact ⟨_, hRes⟩
    · exact ⟨_, hIdx⟩

/-! ### Receiver level and term cell views at return -/

theorem LevelRowReads.levels_extends {imported input reader rows entries final tail result}
    (trace : LevelRowReads imported input reader rows entries final tail result)
    (hwf : LevelArenaWF input.t.u.levels) :
    ArenaExtends input.t.u.levels final.t.u.levels := by
  induction trace with
  | nil => exact .refl _
  | cons _ _ intern _ _ _ ih =>
    obtain ⟨wf', grows, _⟩ := intern_spec hwf intern
    exact grows.trans (ih wf')

theorem LevelRowReads.decoded_cells {imported input reader rows entries final tail result}
    (trace : LevelRowReads imported input reader rows entries final tail result)
    (hwf : LevelArenaWF input.t.u.levels) :
    ∃ records : List LevelRec,
      reads (readMany entries.length readLevel) (remainingBytes reader)
        records (remainingBytes tail) ∧
      ∀ (i : Nat) (record : LevelRec), records[i]? = some record →
        ∃ (atRows : parse.artifact.arena.Rows) (key : U32) (node : Universe) (flag : Bool),
          entries[i]? = some (key, flag) ∧
          atRows = { rows with levels := atRows.levels, level_parameters := atRows.level_parameters } ∧
          atRows.levels.val = rows.levels.val ++ (entries.take i).map Prod.fst ∧
          LevelRecordAt atRows imported flag record node ∧
          (artifactCells final).level key.val = some (levelView node) := by
  induction trace with
  | nil => exact ⟨[], rfl, fun _ _ h => by simp at h⟩
  | @cons input reader rows entries final tail result tag start node flag after level arena map
      levelRows flagRows tagAt fields intern levelPushed flagPushed rest ih =>
    obtain ⟨wf', _, cell⟩ := intern_spec hwf intern
    obtain ⟨record, here, wire⟩ := fields.decoded tagAt
    obtain ⟨records, restWire, restCells⟩ := ih wf'
    simp only [reads] at wire restWire
    refine ⟨record :: records, ?_, ?_⟩
    · simp only [reads, List.length_cons, readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure,
        wire, restWire, Option.bind_some]
    · intro i selected hAt
      cases i with
      | zero =>
        cases Option.some.inj hAt
        have hExt : ArenaExtends arena final.t.u.levels := rest.levels_extends wf'
        refine ⟨rows, level, node, flag, rfl, by cases rows; rfl, by simp, here, ?_⟩
        simp only [artifactCells, hExt _ _ cell, Option.map_some, Function.comp_def, levelIndex_levelV]
      | succ i =>
        obtain ⟨atRows, key, nd, fl, hEnt, hTab, hPref, hRecAt, hCell⟩ :=
          restCells i selected hAt
        refine ⟨atRows, key, nd, fl, hEnt, by rw [hTab], ?_, hRecAt, hCell⟩
        simpa only [vec_push_val levelPushed, List.take_succ_cons,
          List.map_cons, List.append_assoc, List.singleton_append] using hPref

private theorem TermRowsRead.rows_frame {imports input reader rows needs literals records
    out tail outRows outNeeds outLiterals}
    (trace : TermRowsRead imports input reader rows needs literals records
      out tail outRows outNeeds outLiterals) :
    outRows.names = rows.names ∧ outRows.levels = rows.levels ∧
      outRows.declarations = rows.declarations := by
  induction trace with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ _ ih => exact ih

private theorem NameRowReads.rows_frame {imported input reader rows names final tail result}
    (trace : NameRowReads imported input reader rows names final tail result) :
    result.levels = rows.levels ∧ result.terms = rows.terms ∧
      result.declarations = rows.declarations := by
  induction trace with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ ih => exact ih

private theorem LevelRowReads.rows_frame {imported input reader rows entries final tail result}
    (trace : LevelRowReads imported input reader rows entries final tail result) :
    result.names = rows.names ∧ result.terms = rows.terms ∧
      result.declarations = rows.declarations := by
  induction trace with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons _ _ _ _ _ _ ih => exact ih

/-- After a returning import, every level and term cell from the decoded `SectionRecords`
is present in `artifactCells after` with its exact `wireLevelView` / `wireNodeView` evaluated
at `resolveWire call.rows call.replay.imported.deref`, and every wire operand resolves in `call.rows`. -/
theorem ReaderBinds.after_cells_eq_wireViews {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady before) (unmasked : before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK before) {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (types : ∀ key row, prior key = some row → TermClosed before.t row.ty)
    {records : SectionRecords}
    (decoded : decodeSection (bytes.val.map (fun b => UInt8.ofNat b.val)) = some records) :
    call.rows.levels.val.length = records.levels.length ∧
    call.rows.terms.val.length = records.terms.length ∧
    (∀ (i : Nat) (rec : LevelRec), records.levels[i]? = some rec →
      ∃ key : U32,
        call.rows.levels.val[i]? = some key ∧
        (artifactCells after).level key.val =
          some (wireLevelView
            (resolveWire call.rows call.replay.imported.deref .Names)
            (resolveWire call.rows call.replay.imported.deref .Levels) rec) ∧
        ∀ w ∈ levelRecRefs rec, ∃ k, WireRefResolves call.rows call.replay.imported.deref .Levels w k) ∧
    (∀ (i : Nat) (rec : TermRec), records.terms[i]? = some rec →
      ∃ key : U32,
        call.rows.terms.val[i]? = some key ∧
        (artifactCells after).node key.val =
          some (wireNodeView
            (resolveWire call.rows call.replay.imported.deref .Declarations)
            (resolveWire call.rows call.replay.imported.deref .Levels)
            (resolveWire call.rows call.replay.imported.deref .Terms) rec) ∧
        (∀ w ∈ termRecTermRefs rec, ∃ k, WireRefResolves call.rows call.replay.imported.deref .Terms w k) ∧
        (∀ w ∈ termRecLevelRefs rec, ∃ k, WireRefResolves call.rows call.replay.imported.deref .Levels w k)) := by
  -- 1. Extract initial empty rows and per-phase table frames.
  have hInit := call.replay.init
  unfold parse.artifact.arena.Rows.Insts.CoreDefaultDefault.default at hInit
  simp only [alloc.vec.Vec.Insts.CoreDefaultDefault.default, bind_ok] at hInit
  have hInitEq := (Result.ok_injective hInit).symm
  have hInitLevels : call.replay.initialRows.levels.val = [] := by
    rw [hInitEq]; rfl
  have hInitTerms : call.replay.initialRows.terms.val = [] := by
    rw [hInitEq]; rfl
  obtain ⟨_, _, _, afterNames, middle, named, levelCount, levelStart, levelEntries,
    countedNames, nameLen, nameRun, countedLevels, levelLen, levelRun⟩ :=
    read_tables_rows call.replay.readTables
  obtain ⟨_, dirRead, _, _, _, _, _, _, dirTerms, dirLevels, dirFlags, dirNames, dirTermsCol⟩ :=
    directory_placement call.replay.readDirectory
  obtain ⟨_, _, _, _, _, termTrace⟩ := read_terms_decoded call.replay.readTerms
  obtain ⟨termNames, termLevels, termDecls⟩ := termTrace.rows_frame
  obtain ⟨lvNames, lvTerms, _⟩ := levelRun.rows_frame
  obtain ⟨_, nmTerms, _⟩ := nameRun.rows_frame
  have hRowsNames : call.rows.names = call.replay.tables.names :=
    termNames.trans dirNames
  have hRowsLevels : call.rows.levels = call.replay.tables.levels :=
    termLevels.trans dirLevels
  have hRowsDecls : call.rows.declarations = call.replay.dirRows.declarations :=
    termDecls
  have hDirTermsEmpty : call.replay.dirRows.terms.val = [] := by
    rw [dirTermsCol, lvTerms, nmTerms, hInitTerms]
  -- 2. Establish physical store WF and ArenaExtends through replay and both closes.
  obtain ⟨opening⟩ := open_module_binds call.openModule
  obtain ⟨pubStore, pubLevels, pubInst, pubNames, pubGrow, pubNodes⟩ :=
    checkpoint_physical opening.publication arc mapErr mapErrOk ready.store ready.levels ready.inst ready.names
  obtain ⟨markedStore, markedLevels, markedInst, _, markedGrow, markedNodes⟩ :=
    checkpoint_physical opening.moduleMark arc mapErr mapErrOk pubStore pubLevels pubInst pubNames
  obtain ⟨pubRows, pubMask, _⟩ := checkpoint_rows arc mapErrOk table opening.publication
  obtain ⟨markedRows, markedMask, _⟩ := checkpoint_rows arc mapErrOk pubRows opening.moduleMark
  have hEmptyMask : opening.marked.views.partial_definitions.val = [] := by
    rw [markedMask, pubMask, unmasked]
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, enteredTerms, _⟩ :=
    enter_module_mask_frame arc markedRows hEmptyMask opening.enter
  have hOpenedLevels : LevelArenaWF call.opened.t.u.levels :=
    enteredTerms.symm ▸ markedLevels
  have hOpenedStore : StoreOK call.opened.t.u.levels call.opened.t.scope :=
    enteredTerms.symm ▸ markedStore
  have hOpenedInst : InstOK call.opened.t :=
    enteredTerms.symm ▸ markedInst
  have hOpenGrowth : ArenaExtends before.t.u.levels call.opened.t.u.levels :=
    enteredTerms.symm ▸ pubGrow.trans markedGrow
  have hRegOpened : RegistryUniversesOK call.opened :=
    registry.frame (call.opened_rows_registry arc mapErrOk table unmasked).1
      hOpenGrowth ready.levels hOpenedLevels
  obtain ⟨nmTermsStore, nmLevelsCol, nmFlagsCol⟩ := nameRun.level_frame
  have hInitLocU : LocalUniversesOK afterNames.t.u.levels named := by
    simp [LocalUniversesOK, nmLevelsCol, nmFlagsCol, hInitEq, alloc.vec.Vec.new]
  obtain ⟨tablesWF, tablesLevelGrow, localU, impU, tablesTerms⟩ :=
    levelRun.universe_store (nmTermsStore.symm ▸ hOpenedLevels) hInitLocU
      (nmTermsStore.symm ▸ call.replay.imported_universes hRegOpened)
  have hAfterDirStore : StoreOK call.replay.afterDir.t.u.levels call.replay.afterDir.t.scope := by
    rw [dirTerms, congrArg term.Terms.scope tablesTerms]
    exact (nmTermsStore.symm ▸ hOpenedStore).mono_levels tablesLevelGrow tablesWF.mem
  have hAfterDirInst : InstOK call.replay.afterDir.t := by
    rw [dirTerms, tablesTerms]
    exact (nmTermsStore.symm ▸ hOpenedInst).level_grow tablesLevelGrow
  have hLevelOps : UniverseOperandsOK call.replay.afterDir.t.u.levels call.replay.dirRows
      call.replay.imported.deref := by
    apply UniverseOperandsOK.of_columns
    · simpa only [LocalUniversesOK, dirTerms, dirLevels, dirFlags] using localU
    · rw [dirTerms]; exact impU
  obtain ⟨afterTermsStore, afterTermsInst, afterTermsLevelsEq, _⟩ :=
    termTrace.store_ok hLevelOps hAfterDirStore hAfterDirInst
  obtain ⟨_, _, effective, openedRows, mask, active⟩ :=
    call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨prepared, distinct⟩ := call.replay.payload_prefix_fresh
  obtain ⟨declarations, payTrace, payNames, replayRows, _⟩ := call.replayed_rows openedRows
  have hNodeGrowToAfterTerms : ArenaExtends before.t.scope.nodes call.replay.afterTerms.t.scope.nodes :=
    (call.syntax_store_of_ready arc mapErr mapErrOk ready unmasked registry).2.2.2.2.1
  have hEffTypes : ∀ key row, effective key = some row → TermClosed call.replay.afterTerms.t row.ty := by
    intro key row found
    by_cases outside : ∀ saved ∈ call.opened.views.partial_definitions.val, saved.name ≠ key
    · exact closed_at_growing_nodes (types key row ((mask.2 key outside).symm.trans found))
        hNodeGrowToAfterTerms
    · push Not at outside
      obtain ⟨saved, member, same⟩ := outside
      obtain ⟨original, _, masked, read, _, _, typeAt⟩ := mask.1 saved member
      rw [same, found] at read
      rw [Option.some.inj read, typeAt]
      exact closed_at_growing_nodes (types saved.name saved original) hNodeGrowToAfterTerms
  have hAfterTermsLevelsWF : LevelArenaWF call.replay.afterTerms.t.u.levels := by
    rwa [afterTermsLevelsEq, dirTerms]
  obtain ⟨_, payNodeGrow, payLevelGrow, _⟩ := payTrace.preserves_store
    (openedRows.kept prepared.1.1) ⟨afterTermsStore, hAfterTermsLevelsWF, afterTermsInst⟩
    hEffTypes (payNames.symm ▸ distinct)
  obtain ⟨settled, flush, closedTerms⟩ := artifact_commit_terms call.closeModule
  obtain ⟨idleJobs, idlePending, idleBatch⟩ := call.replay_idle arc mapErrOk table unmasked
  have settledTerms := (flush_idle mapErr mapErrOk idleJobs idlePending idleBatch flush).1
  obtain ⟨_, inactive, jobs, pending, batch, _, _, _⟩ :=
    call.close_payload_rows arc mapErrOk openedRows mask active payTrace payNames
  have finalTerms : after.t = call.replayed.t :=
    (call.publish.committed arc mapErr mapErrOk jobs pending batch inactive).2.2.2.1.trans
      (closedTerms.trans settledTerms)
  have hTablesToAfterLevels : ArenaExtends call.replay.afterTables.t.u.levels after.t.u.levels := by
    rw [finalTerms, ← dirTerms, ← afterTermsLevelsEq]
    exact payLevelGrow
  have hTermsToAfterNodes : ArenaExtends call.replay.afterTerms.t.scope.nodes after.t.scope.nodes := by
    rw [finalTerms]
    exact payNodeGrow
  -- 3. Tie decoded SectionRecords to levelRun and termTrace.
  obtain ⟨observed, hDecObs, _, termsList, _, _, hObsTerms, hHandlesTerms, traceObs, _⟩ :=
    call.decoded_section
  have hObsEq : observed = records := Option.some.inj (hDecObs.symm.trans decoded)
  subst hObsEq
  -- 3a. Levels: match `levelRun.decoded_cells` against `observed.levels` via `decodeSection`.
  obtain ⟨nmRecs, hNmWire, _⟩ := nameRun.decoded
  obtain ⟨lvRecs, hLvWire, hLvCells⟩ := levelRun.decoded_cells (nmTermsStore.symm ▸ hOpenedLevels)
  obtain ⟨_, _, manifestRead, _, _, _, _⟩ := call.manifest_fields
  have hNmCount := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countedNames
  have hLvCount := reader_count_fields (by scalar_tac : 0 < (1#usize).val) countedLevels
  change readCount 1 (remainingBytes call.replay.refsTail) = some (_, remainingBytes _) at hNmCount
  change readCount 1 (remainingBytes middle) = some (levelCount.val, remainingBytes levelStart) at hLvCount
  have hNmVec : reads (readVec 1 readName) (remainingBytes call.replay.refsTail) nmRecs
      (remainingBytes middle) := by
    simp only [reads, readVec, Bind.bind, StateT.bind] at hNmWire ⊢
    rw [hNmCount, Option.bind_some]
    dsimp only
    rw [← nameLen, hNmWire]
  have hLvVec : reads (readVec 1 readLevel) (remainingBytes middle) lvRecs
      (remainingBytes call.replay.tablesTail) := by
    simp only [reads, readVec, Bind.bind, StateT.bind] at hLvWire ⊢
    rw [hLvCount, Option.bind_some]
    dsimp only
    rw [← levelLen, hLvWire]
  have hLvEq : lvRecs = observed.levels := by
    have hDec := hDecObs
    unfold decodeSection at hDec
    simp only [reads, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at manifestRead hNmVec hLvVec hDec
    cases hHd : readManifestPrefix (bytes.val.map fun b => UInt8.ofNat b.val) with
    | none => simp [hHd] at manifestRead
    | some pHd =>
      obtain ⟨hd, afterHd⟩ := pHd
      cases hSp : readVec 36 readDependency afterHd with
      | none => simp [hHd, hSp] at manifestRead
      | some pSp =>
        obtain ⟨sp, afterSp⟩ := pSp
        have hAfterSp : afterSp = remainingBytes call.replay.refsTail := by
          have := Prod.mk.inj (Option.some.inj (by simpa [hHd, hSp] using manifestRead))
          exact this.2
        subst hAfterSp
        simp only [hHd, hSp, Option.bind_some, hNmVec, hLvVec] at hDec
        cases hDir : readVec 37 (readDirBlock hd.tag) (remainingBytes call.replay.tablesTail) with
        | none => simp [hDir] at hDec
        | some pDir =>
          obtain ⟨dirB, afterDirB⟩ := pDir
          cases hTm : readVec 1 readTerm afterDirB with
          | none => simp [hDir, hTm] at hDec
          | some pTm =>
            obtain ⟨tmB, afterTmB⟩ := pTm
            cases hPay : readMany (dirB.map fun b => b.members.length).sum readPayload afterTmB with
            | none => simp [hDir, hTm, hPay] at hDec
            | some pPay =>
              obtain ⟨payB, restB⟩ := pPay
              simp only [hDir, hTm, hPay, Option.bind_some] at hDec
              cases restB with
              | nil =>
                have hRec := Option.some.inj (by simpa using hDec)
                exact congrArg SectionRecords.levels hRec
              | cons _ _ => simp at hDec
  have hLvHandles := levelRun.handles
  have hLevelsCol : call.rows.levels.val = levelEntries.map Prod.fst := by
    rw [hRowsLevels, hLvHandles.1, nmLevelsCol, hInitLevels, List.nil_append]
  have hTermsCol : call.rows.terms.val = termsList.map Prod.snd := by
    rw [hHandlesTerms, hDirTermsEmpty, List.nil_append]
  have hLvLen : lvRecs.length = levelEntries.length := by
    clear hLvEq hLvVec hLvCells
    have hL : ∀ {n : Nat} {bs rest : List UInt8} {xs : List LevelRec},
        readMany n readLevel bs = some (xs, rest) → xs.length = n := by
      intro n
      induction n with
      | zero =>
        intro bs rest xs h
        simp [readMany, Pure.pure, StateT.pure] at h
        rw [h.1]; rfl
      | succ n ih =>
        intro bs rest xs h
        simp only [readMany, Bind.bind, StateT.bind, Pure.pure, StateT.pure] at h
        cases h1 : readLevel bs with
        | none => simp [h1] at h
        | some p1 =>
          cases h2 : readMany n readLevel p1.2 with
          | none => simp [h1, h2] at h
          | some p2 =>
            simp only [h1, h2, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at h
            rw [← h.1, List.length_cons, ih h2]
    exact hL hLvWire
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hLevelsCol, List.length_map, ← hLvLen, hLvEq]
  · rw [hTermsCol, List.length_map, hObsTerms, List.length_map]
  · intro i rec hRec
    obtain ⟨atRows, key, node, flag, hEnt, hTab, hPref, hRecAt, hCell⟩ :=
      hLvCells i rec (hLvEq ▸ hRec)
    have hKeyAt : call.rows.levels.val[i]? = some key := by
      rw [hLevelsCol, List.getElem?_map, hEnt]; rfl
    have hExtN : RowsTableExtends atRows call.rows .Names := by
      intro j k hj
      have hAtN : atRows.names = call.rows.names := by
        rw [hTab, ← lvNames, hRowsNames]
      simpa only [rowsTableVec, hAtN] using hj
    have hExtL : RowsTableExtends atRows call.rows .Levels := by
      apply rowsTableExtends_of_take (n := i)
      simp only [rowsTableVec, hPref, nmLevelsCol, hInitLevels, List.nil_append, hLevelsCol,
        List.map_take]
    obtain ⟨hView, hRefs⟩ := levelView_eq_wireLevelView hExtN hExtL hRecAt
    refine ⟨key, hKeyAt, ?_, hRefs⟩
    rw [← hView]
    exact artifactCells_level_mono hTablesToAfterLevels hCell
  · intro i rec hRec
    rw [hObsTerms, List.getElem?_map] at hRec
    obtain ⟨⟨r0, key⟩, hAtPair, hEqR⟩ := Option.map_eq_some_iff.mp hRec
    change r0 = rec at hEqR
    subst hEqR
    obtain ⟨atRows, fields, hTab, hPref, hNodeAt, hCell⟩ :=
      traceObs.cell_at hAfterDirStore.terms.wf hAtPair
    have hKeyAt : call.rows.terms.val[i]? = some key := by
      rw [hTermsCol, List.getElem?_map, hAtPair]; rfl
    have hExtD : RowsTableExtends atRows call.rows .Declarations := by
      intro j k hj
      have hAtD : atRows.declarations = call.rows.declarations := by
        rw [hTab, hRowsDecls]
      simpa only [rowsTableVec, hAtD] using hj
    have hExtL : RowsTableExtends atRows call.rows .Levels := by
      intro j k hj
      have hAtL : atRows.levels = call.rows.levels := by
        rw [hTab, dirLevels, hRowsLevels]
      simpa only [rowsTableVec, hAtL] using hj
    have hExtT : RowsTableExtends atRows call.rows .Terms := by
      apply rowsTableExtends_of_take (n := i)
      simp only [rowsTableVec, hPref, hDirTermsEmpty, List.nil_append, hTermsCol, List.map_take]
    obtain ⟨hView, hTRefs, hLRefs⟩ := physicalNodeV_eq_wireNodeView hExtD hExtL hExtT hNodeAt
    refine ⟨key, hKeyAt, ?_, hTRefs, hLRefs⟩
    rw [← hView]
    exact artifactCells_node_mono hTermsToAfterNodes hCell

/-! ### Automatic `LevelsPlaced`, `TreePlaced`, and section-wide `RowPlaced` from wire views -/

private theorem below_level_child_placed {a b : Cells Nat} {ρ : Reloc} {root c : Nat} {lv : LevelView Nat}
    (h : LevelsPlaced a b ρ root) (hCell : a.level root = some lv) (hc : c ∈ LevelView.children lv) :
    LevelsPlaced a b ρ c := by
  intro v lv' hBelow hCell'
  have hFromRoot : Below a.level LevelView.children root v := by
    clear hCell'
    induction hBelow with
    | root => exact Below.child Below.root hCell hc
    | child _ hP hM ih => exact Below.child ih hP hM
  exact h v lv' hFromRoot hCell'

private theorem below_tree_child_placed {a b : Cells Nat} {ρ : Reloc} {root c : Nat} {cell : NodeView Nat}
    (h : TreePlaced a b ρ root) (hCell : a.node root = some cell) (hc : c ∈ NodeView.children cell) :
    TreePlaced a b ρ c where
  node {i cell'} hBelow hCell' := by
    have hFromRoot : Below a.node NodeView.children root i := by
      clear hCell'
      induction hBelow with
      | root => exact Below.child Below.root hCell hc
      | child _ hP hM ih => exact Below.child ih hP hM
    exact h.node hFromRoot hCell'
  level {i cell' u v lv} hBelow hCell' hLev hLvBelow hLvCell := by
    have hFromRoot : Below a.node NodeView.children root i := by
      clear hCell' hLev hLvBelow hLvCell
      induction hBelow with
      | root => exact Below.child Below.root hCell hc
      | child _ hP hM ih => exact Below.child ih hP hM
    exact h.level hFromRoot hCell' hLev hLvBelow hLvCell

private theorem below_tree_level_placed {a b : Cells Nat} {ρ : Reloc} {root u : Nat} {cell : NodeView Nat}
    (h : TreePlaced a b ρ root) (hCell : a.node root = some cell) (hu : u ∈ NodeView.levels cell) :
    LevelsPlaced a b ρ u :=
  fun _ _ hLvBelow hLvCell => h.level Below.root hCell hu hLvBelow hLvCell

/-- Automatic `LevelsPlaced` for every wire level reference resolving in a returning import,
assuming only that the external source matches `wireLevelView` on local levels and already
satisfies `LevelsPlaced` on imported (non-self) level slots. -/
theorem external_source_levels_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {srcCells : Cells Nat} {ρ : Reloc}
    (l : ReceiverLocalAt I a epoch)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady l.before) (unmasked : l.before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK l.before)
    (types : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty)
    {srcN srcL : WireRow → Nat}
    (hName : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Names w = ρ.name (srcN w))
    (hLevel : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Levels w = ρ.level (srcL w))
    (hSrcLevel : ∀ (w : WireRow) (rec : LevelRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
      l.records.levels[w.index.toNat]? = some rec →
      srcCells.level (srcL w) = some (wireLevelView srcN srcL rec))
    (hImpLevel : ∀ (w : WireRow) (k : U32),
      w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k →
      LevelsPlaced srcCells (artifactCells l.after) ρ (srcL w))
    {w : WireRow} {k : U32}
    (hRes : WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k) :
    LevelsPlaced srcCells (artifactCells l.after) ρ (srcL w) := by
  obtain ⟨hLvLen, _, hAfterLevels, _⟩ :=
    l.bind.after_cells_eq_wireViews arc mapErr mapErrOk ready unmasked registry l.preRows types
      (by simpa only [abiBytes_roundtrip] using l.decoded)
  let P : Nat → Prop := fun v =>
    (∃ (w : WireRow) (rec : LevelRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val ∧
      l.records.levels[w.index.toNat]? = some rec ∧
      v = srcL w) ∨
    LevelsPlaced srcCells (artifactCells l.after) ρ v
  have hOfRes : ∀ w k, WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k → P (srcL w) := by
    intro w' k' hw'
    by_cases hSelf : w'.slot.toNat = parse.artifact.wire.SELF_SLOT.val
    · obtain ⟨ref, rfl, hRefRes⟩ := hw'
      rcases resolve_fields hRefRes with ⟨_, localRows, hTab, hAt⟩ | ⟨hNe, _⟩
      · cases Result.ok_injective hTab
        have hLt : (wireRow ref).index.toNat < l.records.levels.length := by
          have hLt' : ref.index.val < l.bind.rows.levels.val.length := by
            simpa only [alloc.vec.Vec.deref, Slice.from_val] using (List.getElem?_eq_some_iff.mp hAt).1
          simpa [wireRow, hLvLen] using hLt'
        exact .inl ⟨wireRow ref, l.records.levels[(wireRow ref).index.toNat]'hLt, hSelf,
          List.getElem?_eq_getElem hLt, rfl⟩
      · exfalso
        apply hNe
        apply UScalar.eq_of_val_eq
        simpa [wireRow] using hSelf
    · exact .inr (hImpLevel w' k' hSelf hw')
  have hN : resolveWire l.bind.rows l.bind.replay.imported.deref .Names = ρ.name ∘ srcN := funext hName
  have hL : resolveWire l.bind.rows l.bind.replay.imported.deref .Levels = ρ.level ∘ srcL := funext hLevel
  apply levelsPlaced_of_closed (P := P)
  · intro v lv hPv hCell c hc
    rcases hPv with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hPl
    · have hEq : lv = wireLevelView srcN srcL rec :=
        Option.some.inj (hCell.symm.trans (hSrcLevel w' rec hSelf hRecAt))
      rw [hEq, wireLevelView_children] at hc
      obtain ⟨wChild, hMem, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, _, _, hChildRes⟩ := hAfterLevels w'.index.toNat rec hRecAt
      obtain ⟨kChild, hkChild⟩ := hChildRes wChild hMem
      exact hOfRes wChild kChild hkChild
    · exact .inr (below_level_child_placed hPl hCell hc)
  · intro v lv hPv hCell
    rcases hPv with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hPl
    · have hEq : lv = wireLevelView srcN srcL rec :=
        Option.some.inj (hCell.symm.trans (hSrcLevel w' rec hSelf hRecAt))
      obtain ⟨key, hKeyAt, hAfterCell, _⟩ := hAfterLevels w'.index.toNat rec hRecAt
      have hSelfRes : WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w' key :=
        resolve_self_of_getElem hSelf hKeyAt
      have hKeyVal : key.val = ρ.level (srcL w') := by
        rw [← resolveWire_eq hSelfRes, hLevel]
      rw [← hKeyVal, hAfterCell, hN, hL, wireLevelView_reloc, hEq]
    · exact hPl v lv Below.root hCell
  · exact hOfRes w k hRes

/-- Automatic `TreePlaced` for every wire term reference resolving in a returning import,
assuming only that the external source matches `wireLevelView`/`wireNodeView` on local
levels/terms and already satisfies `LevelsPlaced`/`TreePlaced` on imported slots. -/
theorem external_source_trees_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {srcCells : Cells Nat} {ρ : Reloc}
    (l : ReceiverLocalAt I a epoch)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady l.before) (unmasked : l.before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK l.before)
    (types : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty)
    {srcN srcD srcL srcT : WireRow → Nat}
    (hName : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Names w = ρ.name (srcN w))
    (hDecl : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w))
    (hLevel : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Levels w = ρ.level (srcL w))
    (hTerm : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Terms w = ρ.node (srcT w))
    (hSrcLevel : ∀ (w : WireRow) (rec : LevelRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
      l.records.levels[w.index.toNat]? = some rec →
      srcCells.level (srcL w) = some (wireLevelView srcN srcL rec))
    (hSrcTerm : ∀ (w : WireRow) (rec : TermRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
      l.records.terms[w.index.toNat]? = some rec →
      srcCells.node (srcT w) = some (wireNodeView srcD srcL srcT rec))
    (hImpLevel : ∀ (w : WireRow) (k : U32),
      w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k →
      LevelsPlaced srcCells (artifactCells l.after) ρ (srcL w))
    (hImpTerm : ∀ (w : WireRow) (k : U32),
      w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k →
      TreePlaced srcCells (artifactCells l.after) ρ (srcT w))
    {w : WireRow} {k : U32}
    (hRes : WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k) :
    TreePlaced srcCells (artifactCells l.after) ρ (srcT w) := by
  obtain ⟨_, hTmLen, _, hAfterTerms⟩ :=
    l.bind.after_cells_eq_wireViews arc mapErr mapErrOk ready unmasked registry l.preRows types
      (by simpa only [abiBytes_roundtrip] using l.decoded)
  let P : Nat → Prop := fun v => LevelsPlaced srcCells (artifactCells l.after) ρ v
  let Q : Nat → Prop := fun u =>
    (∃ (w : WireRow) (rec : TermRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val ∧
      l.records.terms[w.index.toNat]? = some rec ∧
      u = srcT w) ∨
    TreePlaced srcCells (artifactCells l.after) ρ u
  have hOfRes : ∀ w k, WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k → Q (srcT w) := by
    intro w' k' hw'
    by_cases hSelf : w'.slot.toNat = parse.artifact.wire.SELF_SLOT.val
    · obtain ⟨ref, rfl, hRefRes⟩ := hw'
      rcases resolve_fields hRefRes with ⟨_, localRows, hTab, hAt⟩ | ⟨hNe, _⟩
      · cases Result.ok_injective hTab
        have hLt : (wireRow ref).index.toNat < l.records.terms.length := by
          have hLt' : ref.index.val < l.bind.rows.terms.val.length := by
            simpa only [alloc.vec.Vec.deref, Slice.from_val] using (List.getElem?_eq_some_iff.mp hAt).1
          simpa [wireRow, hTmLen] using hLt'
        exact .inl ⟨wireRow ref, l.records.terms[(wireRow ref).index.toNat]'hLt, hSelf,
          List.getElem?_eq_getElem hLt, rfl⟩
      · exfalso
        apply hNe
        apply UScalar.eq_of_val_eq
        simpa [wireRow] using hSelf
    · exact .inr (hImpTerm w' k' hSelf hw')
  have hD : resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations = ρ.decl ∘ srcD := funext hDecl
  have hL : resolveWire l.bind.rows l.bind.replay.imported.deref .Levels = ρ.level ∘ srcL := funext hLevel
  have hT : resolveWire l.bind.rows l.bind.replay.imported.deref .Terms = ρ.node ∘ srcT := funext hTerm
  apply treePlaced_of_closed (Q := Q) (P := P)
  · intro i cell hQi hCell c hc
    rcases hQi with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hPl
    · have hEq : cell = wireNodeView srcD srcL srcT rec :=
        Option.some.inj (hCell.symm.trans (hSrcTerm w' rec hSelf hRecAt))
      rw [hEq, wireNodeView_children] at hc
      obtain ⟨wChild, hMem, rfl⟩ := List.mem_map.mp hc
      obtain ⟨_, _, _, hChildRes, _⟩ := hAfterTerms w'.index.toNat rec hRecAt
      obtain ⟨kChild, hkChild⟩ := hChildRes wChild hMem
      exact hOfRes wChild kChild hkChild
    · exact .inr (below_tree_child_placed hPl hCell hc)
  · intro i cell hQi hCell u hu
    rcases hQi with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hPl
    · have hEq : cell = wireNodeView srcD srcL srcT rec :=
        Option.some.inj (hCell.symm.trans (hSrcTerm w' rec hSelf hRecAt))
      rw [hEq, wireNodeView_levels] at hu
      obtain ⟨wLv, hMem, rfl⟩ := List.mem_map.mp hu
      obtain ⟨_, _, _, _, hLvRes⟩ := hAfterTerms w'.index.toNat rec hRecAt
      obtain ⟨kLv, hkLv⟩ := hLvRes wLv hMem
      exact external_source_levels_placed l arc mapErr mapErrOk ready unmasked registry types
        hName hLevel hSrcLevel hImpLevel hkLv
    · exact below_tree_level_placed hPl hCell hu
  · intro v lv hPv hCell c hc
    exact below_level_child_placed hPv hCell hc
  · intro i cell hQi hCell
    rcases hQi with ⟨w', rec, hSelf, hRecAt, rfl⟩ | hPl
    · have hEq : cell = wireNodeView srcD srcL srcT rec :=
        Option.some.inj (hCell.symm.trans (hSrcTerm w' rec hSelf hRecAt))
      obtain ⟨key, hKeyAt, hAfterCell, _, _⟩ := hAfterTerms w'.index.toNat rec hRecAt
      have hSelfRes : WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w' key :=
        resolve_self_of_getElem hSelf hKeyAt
      have hKeyVal : key.val = ρ.node (srcT w') := by
        rw [← resolveWire_eq hSelfRes, hTerm]
      rw [← hKeyVal, hAfterCell, hD, hL, hT, wireNodeView_reloc, hEq]
    · exact hPl.node Below.root hCell
  · intro v lv hPv hCell
    exact hPv v lv Below.root hCell
  · exact hOfRes w k hRes

/-- End-to-end section `RowPlaced` from wire views: any source matching `wireLevelView`,
`wireNodeView`, and `wireRowView` on the same decoded `SectionRecords` whose imported slots
already satisfy `LevelsPlaced` and `TreePlaced` automatically gives full `RowPlaced` on
every installed declaration row of a returning import. -/
theorem external_source_section_row_placed {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    {srcCells : Cells Nat} {srcRow : RowView Nat} {ρ : Reloc}
    (l : ReceiverLocalAt I a epoch)
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (ready : WriterEntryReady l.before) (unmasked : l.before.views.partial_definitions.val = [])
    (registry : RegistryUniversesOK l.before)
    (types : ∀ key row, l.prior key = some row → TermClosed l.before.t row.ty)
    {i : Nat} {rec : PayloadRec} (hRec : l.records.payload[i]? = some rec)
    {srcName : Nat} {srcN srcD srcL srcT : WireRow → Nat}
    (hSrcRow : srcRow = wireRowView srcName srcN srcD srcL srcT rec)
    (hName : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Names w = ρ.name (srcN w))
    (hDecl : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Declarations w = ρ.decl (srcD w))
    (hLevel : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Levels w = ρ.level (srcL w))
    (hTerm : ∀ w, resolveWire l.bind.rows l.bind.replay.imported.deref .Terms w = ρ.node (srcT w))
    (hRowName : ∀ native : env.Decl, l.declarations.flatten[i]? = some native →
      native.name.val = ρ.decl srcName)
    (hSrcLevel : ∀ (w : WireRow) (lvRec : LevelRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
      l.records.levels[w.index.toNat]? = some lvRec →
      srcCells.level (srcL w) = some (wireLevelView srcN srcL lvRec))
    (hSrcTerm : ∀ (w : WireRow) (tmRec : TermRec),
      w.slot.toNat = parse.artifact.wire.SELF_SLOT.val →
      l.records.terms[w.index.toNat]? = some tmRec →
      srcCells.node (srcT w) = some (wireNodeView srcD srcL srcT tmRec))
    (hImpLevel : ∀ (w : WireRow) (k : U32),
      w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Levels w k →
      LevelsPlaced srcCells (artifactCells l.after) ρ (srcL w))
    (hImpTerm : ∀ (w : WireRow) (k : U32),
      w.slot.toNat ≠ parse.artifact.wire.SELF_SLOT.val →
      WireRefResolves l.bind.rows l.bind.replay.imported.deref .Terms w k →
      TreePlaced srcCells (artifactCells l.after) ρ (srcT w)) :
    ∃ native : env.Decl,
      l.declarations.flatten[i]? = some native ∧
      lookupDeclInMap l.after.env.decls native.name = Result.ok (some native) ∧
      RowPlaced srcCells (artifactCells l.after) ρ srcRow (artifactRow native) := by
  obtain ⟨native, hDeclAt, hFields, _⟩ := l.payload_at hRec
  obtain ⟨hTermRefs, hLevelRefs⟩ := payloadFieldsRead_refs_resolve hFields
  refine external_source_row_placed l hRec hSrcRow hName hDecl hLevel hTerm hRowName ?_ ?_
  · intro root hRoot
    rw [hSrcRow, wireRowView_termRoots] at hRoot
    obtain ⟨w, hMem, rfl⟩ := List.mem_map.mp hRoot
    obtain ⟨k, hk⟩ := hTermRefs w hMem
    exact external_source_trees_placed l arc mapErr mapErrOk ready unmasked registry types
      hName hDecl hLevel hTerm hSrcLevel hSrcTerm hImpLevel hImpTerm hk
  · intro root hRoot
    rw [hSrcRow, wireRowView_levelRoots] at hRoot
    obtain ⟨w, hMem, rfl⟩ := List.mem_map.mp hRoot
    obtain ⟨k, hk⟩ := hLevelRefs w hMem
    exact external_source_levels_placed l arc mapErr mapErrOk ready unmasked registry types
      hName hLevel hSrcLevel hImpLevel hk

end Layered.Check.ModuleCodec
