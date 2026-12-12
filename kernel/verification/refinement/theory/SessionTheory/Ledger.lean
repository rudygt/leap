module

public import SessionTheory.Catalogue

/-!
# Catalogue equation and ledger across a step

Theory paper §4.4: `CatOK` at the next cut (T13) and the axiom ledger of the extended diagram
(T14).
-/

@[expose] public section

namespace Leap.SessionTheory

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement Layered.Check

variable {H : Type} (index : H → Nat)

theorem expr_map_trans {ζ₁ ζ₂ ζ₃ : Sigs} {ℓ n : Nat} (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃)
    (e : Expr ζ₁ ℓ n) : (e.map p₁).map p₂ = e.map (Sigs.Prefix.trans p₁ p₂) :=
  ((Expr.functor ℓ n).map_comp_apply p₁ p₂ e).symm

theorem constType_map {ζ₁ ζ₂ : Sigs} {kind : ConstKind} {nl : Nat}
    (entry : Entry ζ₁ (.const kind nl)) (pre : ζ₁ ⟶ ζ₂) :
    (entry.map pre).constType = entry.constType.map pre := by
  cases entry <;> rfl

theorem head_position_map {ζ₁ ζ₂ : Sigs} {sig : Sig} (p : ζ₁ ⟶ ζ₂) (η : Head ζ₁ sig) :
    (η.map p).position = η.position := by
  induction p with
  | refl => rfl
  | step p ih => exact ih

/-! ### T13 -/

/-- T13. -/
theorem catOK_step {W₀ W₁ : TWorld} {h : Cut H} {q : RecordView H} {ext : W₀.E.as ⟶ W₁.E.as}
    {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hcat : CatOK index h W₀) (hB : BindingsExtendT W₀ W₁ ext added)
    (ha : ∀ o, (∃ p ∈ added, p.1 = o) ↔ (q.submittedSafe = true ∧ ∃ r ∈ q.placed index, r.occ = o))
    (hb : ∀ (sig : Sig) (η : Head W₁.ζ sig),
      (∃ η₀ : Head W₀.ζ sig, η = η₀.map ext.sigs) ∨ RolesBound W₁ sig η)
    (hc : ∀ {ι} (η : Head W₀.ζ (.inductive ι)) d₁, W₁.indDecor (η.map ext.sigs) = some d₁ →
      ∃ d₀, W₀.indDecor η = some d₀ ∧ d₁ = d₀.map ext) :
    CatOK index (h.snoc q) W₁ where
  dom o := by
    have hsafe : ∀ r ∈ q.placed index, r.safeRecord = q.submittedSafe := by
      intro r hr
      simp only [RecordView.placed, List.mem_filterMap, Option.map_eq_some_iff] at hr
      obtain ⟨_, _, _, _, rfl⟩ := hr
      rfl
    rw [mem_safeOccs, rows_snoc]
    constructor
    · rintro ⟨rc₁, hrc₁⟩
      rcases hB.2.2.2.2.1 o rc₁ hrc₁ with ⟨rc₀, h₀, -⟩ | hadd
      · obtain ⟨r, hr, hs, ho⟩ := (mem_safeOccs index).mp ((hcat.dom o).mp ⟨rc₀, h₀⟩)
        exact ⟨r, List.mem_append_left _ hr, hs, ho⟩
      · obtain ⟨hss, r, hr, ho⟩ := (ha o).mp ⟨_, hadd, rfl⟩
        exact ⟨r, List.mem_append_right _ hr, (hsafe r hr).trans hss, ho⟩
    · rintro ⟨r, hr, hs, rfl⟩
      rcases List.mem_append.mp hr with hold | hnew
      · obtain ⟨rc₀, h₀⟩ := (hcat.dom r.occ).mpr ((mem_safeOccs index).mpr ⟨r, hold, hs, rfl⟩)
        exact ⟨_, hB.2.2.2.1 _ _ h₀⟩
      · obtain ⟨p, hp, hpo⟩ := (ha r.occ).mpr ⟨(hsafe r hnew).symm.trans hs, r, hnew, rfl⟩
        exact ⟨p.2, hpo ▸ (hB.2.2.2.2.2.1 p hp).2⟩
  roles sig η := by
    rcases hb sig η with ⟨η₀, rfl⟩ | hr
    · have hseed : ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W₁.pre.sigs).position =
          ((Head.here : Head punitSigs (.inductive PUnit.sig)).map W₀.pre.sigs).position := by
        rw [show W₁.pre.sigs = Sigs.Prefix.trans W₀.pre.sigs ext.sigs from sigsPrefix_eq _ _,
          ← head_map_trans, head_position_map]
      have h₀ := hcat.roles sig η₀
      cases sig with
      | const kind nl =>
        obtain ⟨o, ho⟩ := h₀
        exact ⟨o, hB.2.2.2.1 o _ ho⟩
      | quot =>
        obtain ⟨o, ho⟩ := h₀
        exact ⟨o, hB.2.2.2.1 o _ ho⟩
      | «inductive» ι =>
        simp only [RolesBound] at h₀ ⊢
        rw [hseed, head_position_map]
        split
        · rename_i hpos
          rw [ite_eq_left hpos] at h₀
          cases hd : W₁.indDecor (η₀.map ext.sigs) with
          | none => rfl
          | some d₁ =>
            obtain ⟨d₀, hd₀, -⟩ := hc η₀ d₁ hd
            rw [h₀] at hd₀; cases hd₀
        · rename_i hpos
          rw [ite_eq_right hpos] at h₀
          obtain ⟨⟨d, hd⟩, hind, hctor, hrec⟩ := h₀
          refine ⟨⟨_, hB.2.2.2.2.2.2 η₀ d hd⟩, fun s => ?_, fun s c => ?_, fun s => ?_⟩
          · obtain ⟨o, ho⟩ := hind s; exact ⟨o, hB.2.2.2.1 o _ ho⟩
          · obtain ⟨o, ho⟩ := hctor s c; exact ⟨o, hB.2.2.2.1 o _ ho⟩
          · obtain ⟨o, ho⟩ := hrec s; exact ⟨o, hB.2.2.2.1 o _ ho⟩
    · exact hr

/-! ### T14 -/

/-- The safe axiom rows a record adds to the ledger. -/
noncomputable def RecordView.newAxioms (h : Cut H) (q : RecordView H) : List (AxiomRow H) :=
  if q.submittedSafe then
    (q.placed index).filterMap fun r =>
      match r.row.kind with
      | .axiomRow => some ⟨r.occ, h, r.row, r.cells⟩
      | _ => none
  else []

theorem safeAxioms_snoc (h : Cut H) (q : RecordView H) :
    (h.snoc q).safeAxioms index = h.safeAxioms index ++ q.newAxioms index h := rfl

theorem mem_newAxioms {h : Cut H} {q : RecordView H} {a : AxiomRow H}
    (ha : a ∈ q.newAxioms index h) :
    a.intro = h ∧ q.submittedSafe = true ∧
      ∃ r ∈ q.placed index, r.occ = a.occ ∧ r.row = a.row ∧ r.cells = a.cells ∧
        r.row.kind = .axiomRow := by
  unfold RecordView.newAxioms at ha
  split at ha
  · rename_i hs
    simp only [List.mem_filterMap] at ha
    obtain ⟨r, hr, hm⟩ := ha
    split at hm
    · rename_i hk
      cases hm
      exact ⟨rfl, hs, r, hr, rfl, rfl, rfl, hk⟩
    · cases hm
  · cases ha

theorem TDiagram.extend_world_old (D : TDiagram H) {k : Cut H} {W : TWorld} {hcl : D.Closes k}
    {h' : Cut H} (hd : D.inDom h') (hh : (D.extend k W hcl).inDom h') :
    (D.extend k W hcl).world h' hh = D.world h' hd := by
  simp [TDiagram.extend, hd]

theorem TDiagram.extend_world_new (D : TDiagram H) {k : Cut H} {W : TWorld} {hcl : D.Closes k}
    (hk : ¬ D.inDom k) (hh : (D.extend k W hcl).inDom k) :
    (D.extend k W hcl).world k hh = W := by
  simp [TDiagram.extend, hk]

/-- T14. -/
theorem ledger_step {D : TDiagram H} {h : Cut H} {q : RecordView H} (hh : D.inDom h)
    (hL : LedgerT index D h hh) (hnew : ¬ D.inDom (h.snoc q)) {W₁ : TWorld}
    {ext : (D.world h hh).E.as ⟶ W₁.E.as} {added : List (Placement × RoleCoord (ζ := W₁.ζ))}
    (hB : BindingsExtendT (D.world h hh) W₁ ext added)
    (ha : ∀ a ∈ q.newAxioms index h, ∃ (η₁ : Head W₁.ζ (.const .axiom a.row.params.length))
      (hnd : a.row.params.Nodup) (A₀ : Expr (D.world h hh).ζ a.row.params.length 0),
      W₁.coord a.occ = some (.const .axiom a.row.params.length η₁) ∧
      ExprDenotes index (D.world h hh).E .all ((D.world h hh).pub index h a.cells)
        a.cells.node a.cells.level a.row.params hnd .nil (fun _ => none) a.row.ty A₀ ∧
      (W₁.E.get η₁).constType = A₀.map ext.sigs)
    (hb : ∀ (nl : Nat) (η : Head W₁.ζ (.const .axiom nl)),
      (∃ η₀ : Head (D.world h hh).ζ (.const .axiom nl), η = η₀.map ext.sigs) ∨
      ∃ a ∈ q.newAxioms index h, a.row.params.length = nl ∧
        W₁.coord a.occ = some (.const .axiom nl η)) :
    LedgerT index (D.extend (h.snoc q) W₁ hh) (h.snoc q) (D.extend_self _ _ _) := by
  have hW : (D.extend (h.snoc q) W₁ hh).world (h.snoc q) (D.extend_self _ _ _) = W₁ :=
    TDiagram.extend_world_new D hnew _
  unfold LedgerT
  simp only
  rw [hW]
  obtain ⟨hfwd, hbwd⟩ := hL
  refine ⟨fun a ha' => ?_, fun nl η => ?_⟩
  · rw [safeAxioms_snoc, List.mem_append] at ha'
    rcases ha' with hold | hnew'
    · obtain ⟨hhI, preI, η, hnd, A₀, hco, hrd, hty⟩ := hfwd a hold
      obtain ⟨hhI', hwI⟩ := D.extend_le (h.snoc q) W₁ hh a.intro hhI
      refine ⟨hhI', ?_⟩
      rw [hwI]
      refine ⟨preI ≫ ext, η.map ext.sigs, hnd, A₀, ?_, hrd, ?_⟩
      · exact hB.2.2.2.1 _ _ hco
      · rw [Env.get_map ext, constType_map, hty, expr_map_trans]
        exact congrArg (fun p => Expr.map p A₀) (sigsPrefix_eq _ _)
    · obtain ⟨hint, -, -⟩ := mem_newAxioms index hnew'
      obtain ⟨η₁, hnd, A₀, hco, hrd, hty⟩ := ha a hnew'
      have hhI : D.inDom a.intro := hint ▸ hh
      obtain ⟨hhI', hwI⟩ := D.extend_le (h.snoc q) W₁ hh a.intro hhI
      refine ⟨hhI', ?_⟩
      rw [hwI]
      subst hint
      exact ⟨ext, η₁, hnd, A₀, hco, hrd, hty⟩
  · rcases hb nl η with ⟨η₀, rfl⟩ | ⟨a, ha', hl, hco⟩
    · obtain ⟨a, hmem, hl, hco⟩ := hbwd nl η₀
      exact ⟨a, by rw [safeAxioms_snoc]; exact List.mem_append_left _ hmem, hl,
        hB.2.2.2.1 _ _ hco⟩
    · exact ⟨a, by rw [safeAxioms_snoc]; exact List.mem_append_right _ ha', hl, hco⟩

end Leap.SessionTheory
