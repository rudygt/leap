import Layered.Session.Reach
import SessionTheory.Catalogue
import SessionTheory.Tables

/-!
# The checker's logical world at a cut

A check for a cut `h` in a theory world `W` reads in the concrete counterpart `Lc` of `W.logical index hE h (av a) ps hnd`: environment `W.E`, the checker table `W.chk index h (av a)` with placements read as occurrences, and the captured node and level cells. A slot the table resolves names a safe row of the cut, and a fixed spelling it supports names a safe-record row; with `Ready`, the physical world's rows, spellings, cells and footprint agree with that table field by field.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Metalean Metalean.Checker.Value Layered.Nbe

namespace Layered.Session

/-- The logical world of a check at cut `h` reading the captured cells `a`. -/
noncomputable def Lc (W : TWorld) (hE : EnvWF W.E) (h : Cut U32) (a : CapturedArenas) (ps : List U32)
    (hnd : ps.Nodup) (u p : Bool) : Layered.Nbe.LogicalWorld :=
  ⟨W.ζ, W.E, hE, W.pre, tableC (W.chk index h (av a)), a.nodes, a.levels, ps, hnd, u, p⟩

/-! ### Named literals through the table -/

section Literals

variable {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} (B : Leap.SessionTheory.BindingTable U32 E pre)

theorem denoteCoord_tableC {ℓ : Nat} (rc : RoleCoord (ζ := ζ)) (us : List (Level ℓ)) :
    Leap.EndStatement.denoteCoord E (tableC B) rc us = Leap.SessionTheory.denoteCoord E B rc us := by
  cases rc <;> rfl

theorem litC_tableC {ℓ : Nat} (k : Lean.Name) (us : List (Level ℓ)) :
    Leap.EndStatement.litC E (tableC B) k us = Leap.SessionTheory.litC E B k us := by
  simp only [Leap.EndStatement.litC, Leap.SessionTheory.litC, denoteCoord_tableC]
  change ((B.support k).map occOf >>= fun o => B.coord (placeOf o)) >>= _ = _
  cases B.support k <;> rfl

theorem litN_tableC {ℓ : Nat} : ∀ k : Nat,
    Leap.EndStatement.litN (ℓ := ℓ) E (tableC B) k = Leap.SessionTheory.litN E B k
  | 0 => litC_tableC B _ _
  | k + 1 => by
    simp only [Leap.EndStatement.litN, Leap.SessionTheory.litN, litC_tableC, litN_tableC k]

end Literals

/-! ### Rows behind the checker table -/

theorem cutWF_names {h : Cut U32} (hwf : CutWF index h) : ((h.rows index).map (·.name)).Nodup := by
  cases h with
  | fresh => simp [Cut.rows]
  | snoc h q => exact hwf.names

theorem cutWF_occs {h : Cut U32} (hwf : CutWF index h) : ((h.rows index).map (·.occ)).Nodup := by
  cases h with
  | fresh => simp [Cut.rows]
  | snoc h q => exact hwf.occs

/-- A placed row is a row of its record, flagged with the record's safety. -/
theorem mem_placed {q : RecordView U32} {r : PlacedRow U32} (hr : r ∈ q.placed index) :
    (∃ k, (k, r.row) ∈ q.rows) ∧ r.safeRecord = q.submittedSafe := by
  simp only [RecordView.placed, List.mem_filterMap, Option.map_eq_some_iff] at hr
  obtain ⟨⟨⟨k, row⟩, i⟩, hmem, nm, _, rfl⟩ := hr
  exact ⟨⟨k, List.fst_mem_of_mem_zipIdx hmem⟩, rfl⟩

/-- Every row of a safe record is safe. -/
theorem RecordShape.rows_safe {q : RecordView U32} (hs : RecordShape index q) (hss : q.submittedSafe = true) :
    ∀ p ∈ q.rows, RowView.Safe p.2 := by
  unfold RecordShape at hs
  split at hs
  · exact hs.elim
  · rename_i h0 _; rw [hss] at h0; cases h0
  all_goals first
    | exact hs.elim
    | exact hs
    | (obtain ⟨r, hrows, -, -, -, hsafe, -⟩ := hs
       intro p hp; rw [hrows] at hp; simp only [List.mem_singleton] at hp; subst hp; exact hsafe)
    | (obtain ⟨⟨r, hrows, -, -, -, hsafe, -⟩, -⟩ := hs
       intro p hp; rw [hrows] at hp; simp only [List.mem_singleton] at hp; subst hp; exact hsafe)

/-- Every row of a safe record of a well-formed cut is safe. -/
theorem cutWF_safe {h : Cut U32} (hwf : CutWF index h) :
    ∀ r ∈ h.rows index, r.safeRecord = true → RowView.Safe r.row := by
  induction hwf with
  | fresh => intro r hr; cases hr
  | snoc _ _ _ _ _ _ hshape ih =>
    intro r hr hs
    rcases List.mem_append.mp hr with hr | hr
    · exact ih r hr hs
    · obtain ⟨⟨k, hk⟩, hsr⟩ := mem_placed hr
      exact RecordShape.rows_safe hshape (hsr ▸ hs) _ hk

section Rows

variable {W : TWorld} {h : Cut U32} {c : Cells U32}

/-- (a) A slot the checker table resolves names a safe-record row of the cut. -/
theorem chk_resolve_row (hwf : CutWF index h) (hC : CatOK index h W) {n : U32} {occ : Placement}
    (hres : (W.chk index h c).resolve n = some occ) :
    ∃ r ∈ h.rows index, r.safeRecord = true ∧ decodeName index c n = some r.name ∧ r.occ = occ := by
  simp only [TWorld.chk, onCoordinates_eq_some] at hres
  obtain ⟨hpub, hco⟩ := hres
  simp only [TWorld.pub, resolveAt, Option.bind_eq_some_iff] at hpub
  obtain ⟨nm, hdec, hat⟩ := hpub
  obtain ⟨r, hr, hn, ho⟩ := (atName_named index (cutWF_names hwf)).mp hat
  obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hco
  obtain ⟨r', hr', hs', ho'⟩ := (mem_safeOccs index).mp ((hC.dom occ).mp ⟨rc, hrc⟩)
  have : r' = r := nodup_map_inj (cutWF_occs hwf) hr' hr (ho'.trans ho.symm)
  subst this
  exact ⟨r', hr, hs', hn ▸ hdec, ho⟩

/-- (b) The checker table supports a fixed spelling exactly at the safe-record row of that name. -/
theorem chk_support_iff (hwf : CutWF index h) (hC : CatOK index h W) {sp : Lean.Name} {occ : Placement} :
    (W.chk index h c).support sp = some occ ↔
      sp ∈ fixedSpellings ∧ ∃ r ∈ h.rows index, r.safeRecord = true ∧ r.name = sp ∧ r.occ = occ := by
  simp only [TWorld.chk, TWorld.pub, onCoordinates_eq_some, supportAt]
  constructor
  · rintro ⟨hsup, hco⟩
    split at hsup
    · rename_i hsp
      obtain ⟨r, hr, hn, ho⟩ := (atName_named index (cutWF_names hwf)).mp hsup
      obtain ⟨rc, hrc⟩ := Option.isSome_iff_exists.mp hco
      obtain ⟨r', hr', hs', ho'⟩ := (mem_safeOccs index).mp ((hC.dom occ).mp ⟨rc, hrc⟩)
      have : r' = r := nodup_map_inj (cutWF_occs hwf) hr' hr (ho'.trans ho.symm)
      subst this
      exact ⟨hsp, r', hr, hs', hn, ho⟩
    · cases hsup
  · rintro ⟨hsp, r, hr, hs, hn, ho⟩
    refine ⟨by simp only [hsp, ↓reduceIte]; exact (atName_named index (cutWF_names hwf)).mpr ⟨r, hr, hn, ho⟩, ?_⟩
    obtain ⟨rc, hrc⟩ := (hC.dom occ).mpr ((mem_safeOccs index).mpr ⟨r, hr, hs, ho⟩)
    rw [hrc]; rfl

/-- A safe-record row of the cut is resolved at its slot. -/
theorem chk_resolve_of_row (hwf : CutWF index h) (hC : CatOK index h W) {r : PlacedRow U32}
    (hr : r ∈ h.rows index) (hs : r.safeRecord = true) {n : U32} (hn : decodeName index c n = some r.name) :
    (W.chk index h c).resolve n = some r.occ := by
  obtain ⟨rc, hrc⟩ := (hC.dom r.occ).mpr ((mem_safeOccs index).mpr ⟨r, hr, hs, rfl⟩)
  simp only [TWorld.chk, onCoordinates_eq_some]
  refine ⟨?_, by rw [hrc]; rfl⟩
  simp only [TWorld.pub, resolveAt, hn, Option.bind_some]
  exact (atName_named index (cutWF_names hwf)).mpr ⟨r, hr, rfl, rfl⟩

end Rows

/-! ### The table fields of the agreement -/

section Agree

variable {h : Cut U32} {W : TWorld} {hE : EnvWF W.E} {a : CapturedArenas} {Wp : Layered.Nbe.World}
  {g : GenContextC} {K : U32 → Prop} {ps : List U32} {hnd : ps.Nodup} {u p : Bool}

theorem viewRow_safe {d : Layered.Nbe.DeclInfo} {r : RowView U32} (hv : viewRow d = RowView.toInfo r)
    (hs : RowView.Safe r) : d.Safe := by
  have hu := congrArg InfoView.unsafeFlag hv
  have hp := congrArg InfoView.partialFlag hv
  simp only [viewRow, RowView.toInfo] at hu hp
  exact ⟨hu.trans hs.1, hp.trans hs.2⟩

theorem safe_viewRow {d : Layered.Nbe.DeclInfo} {r : RowView U32} (hv : viewRow d = RowView.toInfo r)
    (hs : d.Safe) : RowView.Safe r := by
  have hu := congrArg InfoView.unsafeFlag hv
  have hp := congrArg InfoView.partialFlag hv
  simp only [viewRow, RowView.toInfo] at hu hp
  exact ⟨hu ▸ hs.1, hp ▸ hs.2⟩

theorem Lc_resolve {n : U32} {occ : Occurrence} :
    (Lc W hE h a ps hnd u p).B.resolve n = some occ ↔ (W.chk index h (av a)).resolve n = some (placeOf occ) := by
  change ((W.chk index h (av a)).resolve n).map occOf = some occ ↔ _
  cases (W.chk index h (av a)).resolve n with
  | none => simp
  | some o =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro he; rw [he]; rfl

theorem Lc_support {sp : Lean.Name} {occ : Occurrence} :
    (Lc W hE h a ps hnd u p).B.support sp = some occ ↔ (W.chk index h (av a)).support sp = some (placeOf occ) := by
  change ((W.chk index h (av a)).support sp).map occOf = some occ ↔ _
  cases (W.chk index h (av a)).support sp with
  | none => simp
  | some o =>
    simp only [Option.map_some, Option.some.injEq]
    constructor
    · rintro rfl; rfl
    · intro he; rw [he]; rfl

theorem Lc_support_none {sp : Lean.Name} :
    (Lc W hE h a ps hnd u p).B.support sp = none ↔ (W.chk index h (av a)).support sp = none := by
  change ((W.chk index h (av a)).support sp).map occOf = none ↔ _
  simp

/-- (a) with the physical row: a resolved slot is the slot of a safe-record row, whose physical row is safe. -/
theorem resolve_phys (hwf : CutWF index h) (hC : CatOK index h W) (hR : Ready h a Wp g K) {n : U32}
    {occ : Occurrence} (hres : (Lc W hE h a ps hnd u p).B.resolve n = some occ) :
    ∃ r ∈ h.rows index, r.safeRecord = true ∧ decodeName index (av a) n = some r.name ∧ r.occ = placeOf occ ∧
      ∃ d, Wp.decl n = some d ∧ viewRow d = RowView.toInfo r.row ∧ d.Safe := by
  obtain ⟨r, hr, hs, hn, ho⟩ := chk_resolve_row hwf hC (Lc_resolve.mp hres)
  obtain ⟨d, hd, hv⟩ := hR.rowAt r hr n hn
  exact ⟨r, hr, hs, hn, ho, d, hd, hv, viewRow_safe hv (cutWF_safe hwf r hr hs)⟩

theorem agree_resolveSafe (hwf : CutWF index h) (hC : CatOK index h W) (hR : Ready h a Wp g K) :
    ∀ n occ, (Lc W hE h a ps hnd u p).B.resolve n = some occ → ∃ d, Wp.decl n = some d ∧ d.Safe := by
  intro n occ hres
  obtain ⟨_, _, _, _, _, d, hd, _, hs⟩ := resolve_phys hwf hC hR hres
  exact ⟨d, hd, hs⟩

theorem agree_resolvesSafeFoot (hwf : CutWF index h) (hC : CatOK index h W) (hR : Ready h a Wp g K) :
    ∀ n d, CFootprint Wp g K n → Wp.decl n = some d → d.Safe →
      ∃ occ, (Lc W hE h a ps hnd u p).B.resolve n = some occ := by
  intro n d hfp hd hs
  obtain ⟨r, hr, hsr, hn⟩ := hR.footIn n d hfp hd hs
  exact ⟨occOf r.occ, Lc_resolve.mpr (chk_resolve_of_row hwf hC hr hsr hn)⟩

theorem agree_spellingsAgree (hwf : CutWF index h) (hC : CatOK index h W) (hR : Ready h a Wp g K) :
    ∀ sp ∈ fixedSpellings,
      match g.resolve sp with
      | none => (Lc W hE h a ps hnd u p).B.support sp = none
      | some n =>
        match Wp.decl n with
        | some d =>
          if d.unsafe_ = false ∧ d.partial_ = false then
            ∃ occ, (Lc W hE h a ps hnd u p).B.resolve n = some occ ∧ (Lc W hE h a ps hnd u p).B.support sp = some occ
          else
            (Lc W hE h a ps hnd u p).B.support sp = none
        | none => (Lc W hE h a ps hnd u p).B.support sp = none := by
  intro sp hsp
  have hnone : (∀ r ∈ h.rows index, r.safeRecord = true → r.name = sp → False) →
      (Lc W hE h a ps hnd u p).B.support sp = none := by
    intro hno
    apply Lc_support_none.mpr
    cases hs : (W.chk index h (av a)).support sp with
    | none => rfl
    | some o =>
      obtain ⟨-, r, hr, hsr, hn, -⟩ := (chk_support_iff hwf hC).mp hs
      exact (hno r hr hsr hn).elim
  cases hg : g.resolve sp with
  | none =>
    refine hnone fun r hr hsr hn => ?_
    obtain ⟨n, hn', -⟩ := hR.spellAll sp hsp r hr hn hsr
    rw [hg] at hn'; cases hn'
  | some n =>
    dsimp only
    cases hd : Wp.decl n with
    | none =>
      refine hnone fun r hr hsr hn => ?_
      obtain ⟨n', hn', hdec⟩ := hR.spellAll sp hsp r hr hn hsr
      rw [hg] at hn'; cases hn'
      obtain ⟨d, hd', -⟩ := hR.rowAt r hr n (hn ▸ hdec)
      rw [hd] at hd'; cases hd'
    | some d =>
      dsimp only
      have hdec : decodeName index (av a) n = some sp := hR.spellName sp hsp n hg ⟨d, hd⟩
      split
      · rename_i hs
        obtain ⟨r, hr, hsr, hn⟩ := hR.footIn n d (.ofSpelling ⟨sp, hsp, hg⟩) hd hs
        have hname : r.name = sp := Option.some.inj (hn.symm.trans hdec)
        refine ⟨occOf r.occ, Lc_resolve.mpr (chk_resolve_of_row hwf hC hr hsr hn), Lc_support.mpr ?_⟩
        exact (chk_support_iff hwf hC).mpr ⟨hsp, r, hr, hsr, hname, rfl⟩
      · rename_i hs
        refine hnone fun r hr hsr hn => hs ?_
        obtain ⟨d', hd', hv⟩ := hR.rowAt r hr n (hn ▸ hdec)
        rw [hd] at hd'; cases hd'
        exact viewRow_safe hv (cutWF_safe hwf r hr hsr)

theorem agree_ctorCoordKind (hwf : CutWF index h) (hC : CatOK index h W) (hS : CutSem index h W)
    (hR : Ready h a Wp g K) :
    ∀ n d occ {ι} (η : Head (Lc W hE h a ps hnd u p).ζ (.inductive ι)) (sSort : Fin ι.nsorts)
      (c : Fin (ι.nctors sSort)),
      Wp.decl n = some d → (Lc W hE h a ps hnd u p).B.resolve n = some occ →
      (Lc W hE h a ps hnd u p).B.coord occ = some (.ctor η sSort c) →
      ∃ ind np nf, d.kind = .Constructor ind np nf := by
  intro n d occ ι η sSort c hd hres hco
  obtain ⟨r, hr, -, hn, ho, d', hd', hv, -⟩ := resolve_phys hwf hC hR hres
  rw [hd] at hd'; cases hd'
  have hco' : W.coord r.occ = some (.ctor η sSort c) := by rw [ho]; exact hco
  obtain ⟨parent, np, nf, hk⟩ := hS.ctorKind r η sSort c hr hco'
  have hkind := congrArg InfoView.kind hv
  simp only [viewRow, RowView.toInfo, hk] at hkind
  cases hdk : d.kind <;> rw [hdk] at hkind <;> simp [kindV] at hkind
  exact ⟨_, _, _, rfl⟩

theorem agree_reservedBuiltins (hwf : CutWF index h) (hC : CatOK index h W) (hS : CutSem index h W)
    (hR : Ready h a Wp g K) :
    let L := Lc W hE h a ps hnd u p
    (∀ n d, g.resolve `Nat = some n → Wp.decl n = some d → d.Safe →
      ∃ natT : Expr L.ζ 0 0,
        Leap.EndStatement.litC L.E L.B `Nat List.nil = some natT ∧
        (∀ k : Nat, ∃ t : Expr L.ζ 0 0,
          Leap.EndStatement.litN L.E L.B k = some t ∧ (L.E[.nil] ⊢ t : natT))) ∧
    (∀ n d, g.resolve `Nat.zero = some n → Wp.decl n = some d → d.Safe →
      ∃ t : Expr L.ζ 0 0, Leap.EndStatement.litC L.E L.B `Nat.zero List.nil = some t) ∧
    (∀ n d, g.resolve `Nat.succ = some n → Wp.decl n = some d → d.Safe →
      ∃ t : Expr L.ζ 0 0, Leap.EndStatement.litC L.E L.B `Nat.succ List.nil = some t) ∧
    (∀ n d, g.resolve `Bool = some n → Wp.decl n = some d → d.Safe →
      ∃ boolT bt bf : Expr L.ζ 0 0,
        Leap.EndStatement.litC L.E L.B `Bool List.nil = some boolT ∧
        Leap.EndStatement.litC L.E L.B `Bool.true List.nil = some bt ∧
        Leap.EndStatement.litC L.E L.B `Bool.false List.nil = some bf ∧
        (L.E[.nil] ⊢ bt : boolT) ∧ (L.E[.nil] ⊢ bf : boolT)) := by
  intro L
  have hsup : ∀ sp ∈ fixedSpellings, ∀ n d, g.resolve sp = some n → Wp.decl n = some d → d.Safe →
      ∃ occ, (W.chk index h (av a)).support sp = some occ := by
    intro sp hsp n d hg hd hs
    have := agree_spellingsAgree (hE := hE) (ps := ps) (hnd := hnd) (u := u) (p := p) hwf hC hR sp hsp
    rw [hg] at this
    dsimp only at this
    rw [hd] at this
    dsimp only at this
    simp only [hs.1, hs.2, and_self, ↓reduceIte] at this
    obtain ⟨occ, -, hocc⟩ := this
    exact ⟨_, Lc_support.mp hocc⟩
  have hres := hS.reserved (av a)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro n d hg hd hs
    obtain ⟨occ, hocc⟩ := hsup `Nat (by decide) n d hg hd hs
    obtain ⟨natT, h1, h2⟩ := hres.nat occ hocc
    exact ⟨natT, (litC_tableC _ _ _).trans h1, fun k => by
      obtain ⟨t, ht, hty⟩ := h2 k
      exact ⟨t, (litN_tableC _ k).trans ht, hty⟩⟩
  · intro n d hg hd hs
    obtain ⟨occ, hocc⟩ := hsup `Nat.zero (by decide) n d hg hd hs
    obtain ⟨t, ht⟩ := hres.zero occ hocc
    exact ⟨t, (litC_tableC _ _ _).trans ht⟩
  · intro n d hg hd hs
    obtain ⟨occ, hocc⟩ := hsup `Nat.succ (by decide) n d hg hd hs
    obtain ⟨t, ht⟩ := hres.succ occ hocc
    exact ⟨t, (litC_tableC _ _ _).trans ht⟩
  · intro n d hg hd hs
    obtain ⟨occ, hocc⟩ := hsup `Bool (by decide) n d hg hd hs
    obtain ⟨boolT, bt, bf, h1, h2, h3, h4, h5⟩ := hres.bool occ hocc
    exact ⟨boolT, bt, bf, (litC_tableC _ _ _).trans h1, (litC_tableC _ _ _).trans h2,
      (litC_tableC _ _ _).trans h3, h4, h5⟩

theorem agree_propProjMotiveOK (hS : CutSem index h W) :
    ∀ {ι : IndSig} (η : Head (Lc W hE h a ps hnd u p).ζ (.inductive ι))
      (dec : IndBlockDecor (Lc W hE h a ps hnd u p).E η),
      (Lc W hE h a ps hnd u p).B.indDecor η = some dec →
      Leap.SessionTheory.PropProjMotiveOKForDecor (Lc W hE h a ps hnd u p).E (Lc W hE h a ps hnd u p).pre η dec := by
  intro ι η dec hdec
  have hm := hS.propProj η dec hdec hE W.pre HeadRen.id Layered.Check.EnvMap.id rfl
  have hid : (dec.mapHead (E₂ := W.E) HeadRen.id : IndBlockDecor W.E (HeadRen.id.apply η)) = dec := by
    obtain ⟨perm, src, op⟩ := dec
    simp only [Leap.EndStatement.IndBlockDecor.mapHead]
    congr 1
    funext s c
    exact Ctx.mapHead_id _
  have key : ∀ d' : IndBlockDecor W.E (HeadRen.id.apply η), d' = dec →
      Leap.SessionTheory.PropProjMotiveOKForDecor W.E W.pre (HeadRen.id.apply η) d' →
      Leap.SessionTheory.PropProjMotiveOKForDecor W.E W.pre η dec := by
    intro d' hd' hp
    subst hd'
    exact hp
  exact key _ hid hm

end Agree

end Layered.Session
