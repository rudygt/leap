import Layered.Session.Bridge
import Layered.Check.RowClausesMapHead
import SessionTheory.Lift

/-!
# World agreement at a ready cut

A safe row of the cut reads, in the cells it was installed in, as the entry its placement is bound to (`CutSem.rows`). Its reading moves to the larger captured cells of a check, and through `tableC` and the cell views it is the signed reading `RowReadsAsC` of the physical row the check's table resolves: clause for clause the same terms, coordinates and judgments. With the table fields of `Agree` and the native clause `NativeAt`, a ready cut makes the check's logical world `Lc` agree with the physical world (`agrees_of_ready`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Kernel Leap.EndStatement Leap.SessionTheory
open Metalean Metalean.Checker.Value Layered.Nbe

namespace Layered.Session

theorem rawUnivEval_ofV {levels : Nat → Option level_ast.Univ} {l : U32} {u : Leap.SessionTheory.Lvl U32}
    (h : Leap.SessionTheory.RawUnivEval index (levelsV levels) l u) : Layered.Nbe.RawUnivEval levels l u := by
  induction h with
  | zero hl =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    exact .zero hY
  | param hl =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    subst hv
    exact .param hY
  | succ hl _ ih =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    subst hv
    exact .succ hY ih
  | max hl _ _ iha ihb =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .max hY iha ihb
  | imax hl _ _ iha ihb =>
    obtain ⟨Y, hY, hv⟩ := levelsV_inv hl
    cases Y <;> simp [levelV] at hv
    obtain ⟨rfl, rfl⟩ := hv
    exact .imax hY iha ihb

section Rows

variable {W : TWorld} {hE : EnvWF W.E} {h : Cut U32}

/-- A row's reading at the cells it was installed in is a reading at any larger cells. -/
theorem rowReads_cells {a b : Cells U32} (hab : CellsLe a b) {r : RowView U32} {occ : Placement}
    (hr : RowReads index (W.logical index hE h a List.nil .nil) r occ) :
    RowReads index (W.logical index hE h b List.nil .nil) r occ :=
  rowReads_lift index (L₀ := W.logical index hE h a List.nil .nil)
    (L₁ := W.logical index hE h b List.nil .nil) .refl (tableExt_cells index W h hab)
    hab.1 hab.2.1 (fun _ d₁ hd => ⟨d₁, hd, (indBlockDecor_map_refl d₁).symm⟩) hr

variable {a : CapturedArenas} {ps : List U32} {hnd : ps.Nodup} {u p : Bool}

/-- The pure reading of a row at the captured cells is the signed reading of the physical row with the same view. -/
theorem rowReadsAsC_of_rowReads {d : DeclInfo} {r : RowView U32} {occ : Placement}
    (hv : viewRow d = RowView.toInfo r)
    (hr : RowReads index (W.logical index hE h (av a) List.nil .nil) r occ) :
    RowReadsAsC (Lc W hE h a ps hnd u p) d (occOf occ) := by
  obtain ⟨⟨nm, params, ty⟩, kind, uf, pf, idn⟩ := r
  simp only [viewRow, RowView.toInfo, InfoView.mk.injEq] at hv
  obtain ⟨rfl, rfl, hk, rfl, rfl⟩ := hv
  obtain ⟨rc, hndp, ty₀, u₀, hco, htyD, htyP, htyTy, hdenAll, hdef, hind, hctor, hrec, hquot⟩ := hr
  subst hk
  refine ⟨rc, hndp, ty₀, u₀, hco, expr_ofV (nodes := a.nodes) (levels := a.levels) htyD,
    projTele_ofV (nodes := a.nodes) htyP, htyTy, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ℓ ls hlen
    obtain ⟨t, hdt, hty⟩ := hdenAll ls hlen
    exact ⟨t, (denoteCoord_tableC _ _ _).trans hdt, hty⟩
  · intro val hints hk hs
    obtain ⟨v₀, hvD, hvP, hvTy, hunf⟩ := hdef val (hintsV hints) (by rw [hk]; rfl) hs.1 hs.2
    exact ⟨v₀, expr_ofV (nodes := a.nodes) (levels := a.levels) hvD, projTele_ofV (nodes := a.nodes) hvP, hvTy,
      fun ls hlen t ht => hunf ls hlen t ((denoteCoord_tableC _ _ _).symm.trans ht)⟩
  · intro np ni ctors rec refl nst all res idx hk
    obtain ⟨ι, η, sSort, dec, hrc, hdec, hnp, hni, hall, ⟨hct, hctors⟩, hrecF, hexch, hlev, ⟨u_res, hEq, hraw, hlvd⟩⟩ :=
      hind np.val ni.val ctors.val rec refl nst.val all.val res idx (by rw [hk]; rfl)
    refine ⟨ι, η, sSort, dec, hrc, hdec, hnp, hni, hall, ⟨hct, fun j hj => ?_⟩, hrecF, hexch, hlev,
      ⟨u_res, hEq, rawUnivEval_ofV hraw, fun ν φ hm => hlvd ν φ hm⟩⟩
    obtain ⟨occC, hres, hcoC⟩ := hctors j hj
    exact ⟨occOf occC, tableC_resolve_of _ hres, hcoC⟩
  · intro ind np nf hk
    obtain ⟨ι, η, sSort, c, occInd, hrc, hres, hcoI, hnp, hnf, hw⟩ := hctor ind np.val nf.val (by rw [hk]; rfl)
    refine ⟨ι, η, sSort, c, occOf occInd, hrc, tableC_resolve_of _ hres, hcoI, hnp, hnf, ?_⟩
    intro h0 h1 hi dec hdec
    obtain ⟨hEq, hW⟩ := hw h0 h1 hi dec hdec
    exact ⟨hEq, Layered.Check.writtenCtorTele_table _ hW⟩
  · intro np ni nm nmin rules k ind hk
    obtain ⟨ι, η, sSort, dec, occInd, hpsLen, hrc, hdec, hres, hcoI, hnp, hni, hnm, hnmin, hkF, hrules⟩ :=
      hrec np.val ni.val nm.val nmin.val (rules.val.map ruleV) k ind (by rw [hk]; rfl)
    refine ⟨ι, η, sSort, dec, occOf occInd, hpsLen, hrc, hdec, tableC_resolve_of _ hres, hcoI, hnp, hni, hnm,
      hnmin, hkF, ?_⟩
    intro _ _ rl hrl
    obtain ⟨c, occC, rhs₀, hnf, hresC, hcoC, hD, hP, hT, hRed⟩ := hrules (ruleV rl) (List.mem_map_of_mem hrl)
    exact ⟨c, occOf occC, rhs₀, hnf, tableC_resolve_of _ hresC, hcoC,
      expr_ofV (nodes := a.nodes) (levels := a.levels) hD, projTele_ofV (nodes := a.nodes) hP, hT, hRed⟩
  · intro q hk
    exact hquot q (by rw [hk]; rfl)

variable {Wp : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}

theorem agree_declSound (hwf : CutWF index h) (hC : CatOK index h W) (hS : CutSem index h W)
    (hR : Ready h a Wp g K) : RowDeclSoundC (Lc W hE h a ps hnd u p) Wp := by
  intro n d occ hd hres
  obtain ⟨r, hr, hs, -, ho, d', hd', hv, -⟩ := resolve_phys hwf hC hR hres
  rw [hd] at hd'
  cases hd'
  have h1 := rowReads_cells (hR.cellsLe r hr) (hS.rows hE r hr hs)
  rw [ho] at h1
  exact rowReadsAsC_of_rowReads hv h1

end Rows

/-- The native clause of world agreement at every parameter list and flags of the check's logical world. -/
def NativeAt (h : Cut U32) (W : TWorld) (hE : EnvWF W.E) (a : CapturedArenas) (Wp : Layered.Nbe.World) : Prop :=
  ∀ (ps : List U32) (hnd : ps.Nodup) (u p : Bool),
    let L := Lc W hE h a ps hnd u p
    ∀ cname op x y r occ rc,
      Wp.ClassIs cname .Definition → Wp.natOp cname = some op → Wp.authorized cname →
      NativeResult Wp op x y r →
      L.B.resolve cname = some occ →
      L.B.coord occ = some rc →
      ∃ (h' a' b' T r' : Expr L.ζ 0 0),
        denoteCoord L.E L.B rc List.nil = some h' ∧
        litN L.E L.B x = some a' ∧
        litN L.E L.B y = some b' ∧
        (∀ z, r = .nat z → litN L.E L.B z = some r') ∧
        (∀ bname cls, r = .neutral (.const bname List.nil cls) List.nil →
          ∃ bocc brc, L.B.resolve bname = some bocc ∧ L.B.coord bocc = some brc ∧
            denoteCoord L.E L.B brc List.nil = some r') ∧
        (L.E[.nil] ⊢ .app (.app h' a') b' ≡ r' : T)

theorem agrees_of_ready {h : Cut U32} {W : TWorld} (hwf : CutWF index h) (hE : EnvWF W.E)
    (hC : CatOK index h W) (hS : CutSem index h W)
    {a : CapturedArenas} {Wp : Layered.Nbe.World} {g : GenContextC} {K : U32 → Prop}
    (hR : Ready h a Wp g K) (hNat : NativeAt h W hE a Wp)
    (ps : List U32) (hnd : ps.Nodup) (u p : Bool) :
    WorldAgreesC Wp g K (Lc W hE h a ps hnd u p) where
  declSound := agree_declSound hwf hC hS hR
  resolveSafe := agree_resolveSafe hwf hC hR
  resolvesSafeFoot := agree_resolvesSafeFoot hwf hC hR
  spellingsAgree := agree_spellingsAgree hwf hC hR
  knownMatch := hR.known
  nodesAgree e nd hn := (hR.nodeEq e nd).mp hn
  nodesAgreeInv e nd hn := (hR.nodeEq e nd).mpr hn
  ctorCoordKind := agree_ctorCoordKind hwf hC hS hR
  srcLevelsAgree := hR.srcLevel
  levelsAgree := hR.levelEval
  reservedBuiltins := agree_reservedBuiltins hwf hC hS hR
  nativeSound := hNat ps hnd u p
  propProjMotiveOK := agree_propProjMotiveOK hS

end Layered.Session
