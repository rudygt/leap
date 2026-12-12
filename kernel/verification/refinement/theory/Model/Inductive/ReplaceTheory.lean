module

public import Model.Inductive.StageMaps
import Metalean.Semantics.Inversion

/-!
# Replacement Theory: Queue Extraction, S2, and S3 (milestone 1c §3 / IT §7.3)

- Section 1: `ReplaceBodyAt` / `ReplaceCtorsAt` / `ReplaceQueueAt` structural extraction
  (every primary seed and every auxiliary entry's specialized constructor bodies are processed
  by `ReplaceBodyAt` with registry prefixes of `syn.registry`, and every auxiliary entry arises
  from `SiblingsAt` of a catalogue container).
- Section 2: Reading descent for `restoreMap` on trees without private heads (`restore_reads_of_pub`).
- Section 3: **S2** (`replaceBody_restore_defeq` and `replaceBody_extMap_defeqNoRec`):
  if `ReplaceBodyAt` transforms `e` to `out`, then `restoreMap x' ≡ x` in `fe.pubEnv` and
  `extMap x' ≡ primMap x` in `DefeqNoRec`.
- Section 4: **S3** (`aux_ctxEquivNoRec`, `prim_ctxEquivNoRec`, `aux_toPos_substWF`,
  `aux_toPos_entry_typeEq`): relating the expanded auxiliary (and primary) field telescopes
  to `blockDecor.srcFields` and the container's positional telescope `allFieldTele`.
-/

@[expose] public section

namespace Model

open Metalean Metalean.Checker.Value CategoryTheory Leap.EndStatement
open Layered.Check (famIndTerm famAuxTerm famIndTerm_noRec_typed famAuxTerm_noRec_typed
  famAuxTerm_apps_defeqNoRec famIndTerm_apps_defeqNoRec ctx_lam_wkClosed_apps_beta_R
  CtxEquivNoRec CtxEquivNoRec.of_teleWF CtxEquivNoRec.append_wf CtxEquivNoRec.substId
  defeqNoRec_ctxEquiv typeEqNoRec_ctxEquiv teleWFNoRec_ctxEquiv typeEqNoRec_pi_congr
  typeEqNoRec_retype typeEqNoRec_symm typeEqNoRec_trans typeEqNoRec_wk typeEqNoRec_substitution
  typeEqNoRec_instL)
open Leap.SessionTheory (SessionHead DExpr ContainerAt AuxKeyAt AuxEntryAt ReplaceBodyAt
  ReplaceCtorsAt ReplaceQueueAt SiblingsAt ContainerHit privApp sessionLitSupport
  FormerEv EntryEv ExitEv CtorEv PubCtorEv CtxEquiv RowFieldExchange posFields
  famAxSigs famAxPrefix famAxHeadOf axEnv axEnvAux axEnvPrefix axEnvPrefix_sigs
  axEnvAux_get_base axEnvAux_get_fam axEnv_envWF
  classifyFamAxHead unstepFamAxHead teleTake teleAt closedTele sigsPrefix_eq)

/-! ### 1. `ReplaceBodyAt` / `ReplaceCtorsAt` / `ReplaceQueueAt` Structural Extraction -/

section QueueExtract

variable {Hd Pl : Type}
  {containers : Hd → Option (ContainerAt Hd Pl)} {primary : List Hd}
  {privAt : Nat → Hd} {litSupport : Bool → Hd → Prop} {np : Nat} {lsB : List RawUniv}

/-- Predicate stating that an allocated registry entry `ent` came from `SiblingsAt` of some
container in `containers`. -/
def AuxEntrySpec (containers : Hd → Option (ContainerAt Hd Pl)) (ent : AuxEntryAt Hd Pl) : Prop :=
  ∃ (hd : Hd) (ci : ContainerAt Hd Pl), containers hd = some ci ∧
    ∃ (hso : ci.siblingOccs.length = ci.nsorts) (hsc : ci.siblingCtors.length = ci.nsorts)
      (j : Fin ci.nsorts),
      ent.key.containerOcc = ci.siblingOccs[j.val]'(by omega) ∧
      ent.key.containerSort = j.val ∧
      List.Forall₂ (fun ctor specBody => ∃ peeled copied,
          DExpr.peelPis ci.nparams ctor = some peeled ∧
          DExpr.copyLevels ci.levelParams ent.key.rawLevels peeled = some copied ∧
          specBody = DExpr.instTerms ent.key.abstractedParams 0 copied)
        (ci.siblingCtors[j.val]'(by omega)) ent.specializedCtorBodies

theorem ReplaceBodyAt.delta_spec {cb e σ out τ}
    (h : ReplaceBodyAt containers primary privAt litSupport np lsB cb e σ out τ) :
    ∃ Δreg : List (AuxEntryAt Hd Pl),
      τ.1 = σ.1 ++ Δreg ∧
      τ.2 = σ.2 ++ Δreg.map (·.specializedCtorBodies) ∧
      ∀ ent ∈ Δreg, AuxEntrySpec containers ent := by
  induction h with
  | existing => exact ⟨[], by simp, by simp, fun _ h => nomatch h⟩
  | @allocate cb e hd ls args ci absDs σ entries hhit _ _ hsib _ =>
    refine ⟨entries, rfl, rfl, fun ent hent => ?_⟩
    obtain ⟨hso, hsc, hne, hall⟩ := hsib
    obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hent
    have hj : idx < ci.nsorts := by omega
    obtain ⟨hkey, hfor⟩ := hall ⟨idx, hj⟩
    refine ⟨hd, ci, hhit.2.1, hso, hsc, ⟨idx, hj⟩, ?_, ?_, ?_⟩
    · simp [hkey]
    · simp [hkey]
    · simpa [hkey] using hfor
  | app _ _ _ ih1 ih2 =>
    obtain ⟨Δ1, h11, h12, hs1⟩ := ih1
    obtain ⟨Δ2, h21, h22, hs2⟩ := ih2
    refine ⟨Δ1 ++ Δ2, by rw [h21, h11, List.append_assoc],
      by rw [h22, h12, List.map_append, List.append_assoc],
      fun ent h => (List.mem_append.mp h).elim (hs1 ent) (hs2 ent)⟩
  | pi _ _ ih1 ih2 =>
    obtain ⟨Δ1, h11, h12, hs1⟩ := ih1
    obtain ⟨Δ2, h21, h22, hs2⟩ := ih2
    refine ⟨Δ1 ++ Δ2, by rw [h21, h11, List.append_assoc],
      by rw [h22, h12, List.map_append, List.append_assoc],
      fun ent h => (List.mem_append.mp h).elim (hs1 ent) (hs2 ent)⟩
  | lam _ _ ih1 ih2 =>
    obtain ⟨Δ1, h11, h12, hs1⟩ := ih1
    obtain ⟨Δ2, h21, h22, hs2⟩ := ih2
    refine ⟨Δ1 ++ Δ2, by rw [h21, h11, List.append_assoc],
      by rw [h22, h12, List.map_append, List.append_assoc],
      fun ent h => (List.mem_append.mp h).elim (hs1 ent) (hs2 ent)⟩
  | letE _ _ _ ih1 ih2 ih3 =>
    obtain ⟨Δ1, h11, h12, hs1⟩ := ih1
    obtain ⟨Δ2, h21, h22, hs2⟩ := ih2
    obtain ⟨Δ3, h31, h32, hs3⟩ := ih3
    refine ⟨Δ1 ++ Δ2 ++ Δ3,
      by simp [h31, h21, h11, List.append_assoc],
      by simp [h32, h22, h12, List.append_assoc],
      fun ent h => ?_⟩
    rcases List.mem_append.mp h with h12 | h3
    · exact (List.mem_append.mp h12).elim (hs1 ent) (hs2 ent)
    · exact hs3 ent h3
  | proj _ ih => exact ih
  | leaf => exact ⟨[], by simp, by simp, fun _ h => nomatch h⟩

theorem ReplaceCtorsAt.delta_spec {cs σ outs τ}
    (h : ReplaceCtorsAt containers primary privAt litSupport np lsB cs σ outs τ) :
    outs.length = cs.length ∧
    ∃ Δreg : List (AuxEntryAt Hd Pl),
      τ.1 = σ.1 ++ Δreg ∧
      τ.2 = σ.2 ++ Δreg.map (·.specializedCtorBodies) ∧
      ∀ ent ∈ Δreg, AuxEntrySpec containers ent := by
  induction h with
  | nil => exact ⟨rfl, [], by simp, by simp, fun _ h => nomatch h⟩
  | cons hb _ ih =>
    obtain ⟨hlen, Δ2, h21, h22, hs2⟩ := ih
    obtain ⟨Δ1, h11, h12, hs1⟩ := ReplaceBodyAt.delta_spec hb
    refine ⟨by simp [hlen], Δ1 ++ Δ2, by rw [h21, h11, List.append_assoc],
      by rw [h22, h12, List.map_append, List.append_assoc],
      fun ent h => (List.mem_append.mp h).elim (hs1 ent) (hs2 ent)⟩

theorem ReplaceCtorsAt.getElem {cs σ outs τ}
    (h : ReplaceCtorsAt containers primary privAt litSupport np lsB cs σ outs τ)
    {c : Nat} (hc : c < cs.length) (hco : c < outs.length) :
    ∃ σc τc, σ.1 <+: σc.1 ∧ σc.1 <+: τc.1 ∧ τc.1 <+: τ.1 ∧
      ReplaceBodyAt containers primary privAt litSupport np lsB 0 (cs[c]'hc) σc (outs[c]'hco) τc := by
  induction h generalizing c with
  | nil => cases hc
  | cons hb hrest ih =>
    cases c with
    | zero =>
      obtain ⟨Δ1, h11, _, _⟩ := ReplaceBodyAt.delta_spec hb
      obtain ⟨_, Δ2, h21, _, _⟩ := ReplaceCtorsAt.delta_spec hrest
      exact ⟨_, _, List.prefix_refl _, ⟨Δ1, h11.symm⟩, ⟨Δ2, h21.symm⟩, hb⟩
    | succ c' =>
      obtain ⟨Δ1, h11, _, _⟩ := ReplaceBodyAt.delta_spec hb
      obtain ⟨σc, τc, h1, h2, h3, hbody⟩ := ih (Nat.lt_of_succ_lt_succ hc) (Nat.lt_of_succ_lt_succ hco)
      exact ⟨σc, τc, List.IsPrefix.trans ⟨Δ1, h11.symm⟩ h1, h2, h3, hbody⟩

theorem ReplaceQueueAt.full_spec {reg₀ q outss regF}
    (h : ReplaceQueueAt containers primary privAt litSupport np lsB reg₀ q outss regF) :
    reg₀ <+: regF ∧
    outss.length = q.length + (regF.length - reg₀.length) ∧
    (∀ (i : Nat) (hi : i < q.length),
      ∃ (hi' : i < outss.length), ∃ σ τ,
        σ.1 <+: regF ∧ τ.1 <+: regF ∧
        ReplaceCtorsAt containers primary privAt litSupport np lsB (q[i]'hi) σ (outss[i]'hi') τ) ∧
    (∀ (a : Nat) (_ha0 : reg₀.length ≤ a) (haF : a < regF.length),
      AuxEntrySpec containers (regF[a]'haF) ∧
      ∃ (ho : q.length + (a - reg₀.length) < outss.length), ∃ σ τ,
        σ.1 <+: regF ∧ τ.1 <+: regF ∧
        ReplaceCtorsAt containers primary privAt litSupport np lsB
          (regF[a]'haF).specializedCtorBodies σ (outss[q.length + (a - reg₀.length)]'ho) τ) := by
  induction h with
  | done =>
    refine ⟨List.prefix_refl _, by simp, (fun _ hi => nomatch hi), (fun a ha0 haF => by omega)⟩
  | @step item rest outs outss' reg₀ reg₁ q₁ regF hc hrest ih =>
    obtain ⟨_, Δ, hreg1, hq1, hspecΔ⟩ := ReplaceCtorsAt.delta_spec hc
    dsimp only at hreg1 hq1
    obtain ⟨hpref1, hlen1, hqSpec, hregSpec⟩ := ih
    have hpref0 : reg₀ <+: regF := List.IsPrefix.trans ⟨Δ, hreg1.symm⟩ hpref1
    have hreg1_len : reg₁.length = reg₀.length + Δ.length := by rw [hreg1, List.length_append]
    have hq1_len : q₁.length = rest.length + Δ.length := by rw [hq1, List.length_append, List.length_map]
    have hreg1_le : reg₁.length ≤ regF.length := hpref1.length_le
    have hlenOut : (outs :: outss').length = (item :: rest).length + (regF.length - reg₀.length) := by
      simp only [List.length_cons, hlen1, hq1_len, hreg1_len]
      omega
    refine ⟨hpref0, hlenOut, ?_, ?_⟩
    · intro i hi
      cases i with
      | zero =>
        exact ⟨Nat.zero_lt_succ _, (reg₀, rest), (reg₁, q₁), hpref0, hpref1, hc⟩
      | succ i' =>
        have hi' : i' < rest.length := Nat.lt_of_succ_lt_succ hi
        have hiq1 : i' < q₁.length := by omega
        obtain ⟨ho', σ, τ, hσ, hτ, hct⟩ := hqSpec i' hiq1
        have hgetEq : q₁[i']'hiq1 = rest[i']'hi' := by
          simp only [hq1, List.getElem_append_left hi']
        rw [hgetEq] at hct
        exact ⟨Nat.succ_lt_succ ho', σ, τ, hσ, hτ, hct⟩
    · intro a ha0 haF
      by_cases ha1 : a < reg₁.length
      · have hidx : a - reg₀.length < Δ.length := by omega
        have hentEq : regF[a]'haF = Δ[a - reg₀.length]'hidx := by
          obtain ⟨tl, htl⟩ := hpref1
          have h1 : regF[a]'haF = reg₁[a]'ha1 := by
            simp only [← htl, List.getElem_append_left ha1]
          rw [h1]
          have hge : ¬ (a < reg₀.length) := by omega
          simp only [hreg1, List.getElem_append_right (Nat.le_of_not_lt hge)]
        have hspec : AuxEntrySpec containers (regF[a]'haF) := by
          rw [hentEq]; exact hspecΔ _ (List.getElem_mem hidx)
        have hqIdx : rest.length + (a - reg₀.length) < q₁.length := by omega
        obtain ⟨ho', σ, τ, hσ, hτ, hct⟩ := hqSpec (rest.length + (a - reg₀.length)) hqIdx
        have hqGet : q₁[rest.length + (a - reg₀.length)]'hqIdx =
            (regF[a]'haF).specializedCtorBodies := by
          rw [hentEq]
          simp only [hq1, List.getElem_append_right (Nat.le_add_right rest.length _),
            Nat.add_sub_cancel_left, List.getElem_map]
        rw [hqGet] at hct
        have ho : (item :: rest).length + (a - reg₀.length) < (outs :: outss').length := by
          simp only [List.length_cons]; omega
        have hidxEq : (item :: rest).length + (a - reg₀.length) =
            (rest.length + (a - reg₀.length)) + 1 := by simp; omega
        refine ⟨hspec, ho, σ, τ, hσ, hτ, ?_⟩
        simpa only [hidxEq, List.getElem_cons_succ] using hct
      · have ha1' : reg₁.length ≤ a := Nat.le_of_not_lt ha1
        obtain ⟨hspec, ho', σ, τ, hσ, hτ, hct⟩ := hregSpec a ha1' haF
        have hidxEq : (item :: rest).length + (a - reg₀.length) =
            (q₁.length + (a - reg₁.length)) + 1 := by
          simp only [List.length_cons, hq1_len, hreg1_len]; omega
        refine ⟨hspec, by omega, σ, τ, hσ, hτ, ?_⟩
        simpa only [hidxEq, List.getElem_cons_succ] using hct

end QueueExtract

/-! ### 2. `restoreMap` reflection of `Roles` and `Reads` on public trees -/

section RestoreReads

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

private abbrev pLen (b : BlockDecl) : Nat := b.types.length
private abbrev rLen {b : BlockDecl} (syn : BlockSyn b) : Nat := syn.registry.length

theorem pubAxRoles_coord_priv_none (a : Fin syn.registry.length) :
    (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (bev.priv a.val) = none := by
  apply axRoles_coord_none
  · exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1
  · intro s _ heq
    exact (bev.priv_fresh a.val).2 (heq ▸ primNamesFn_mem_blockRowNames b syn s)

/-- Relating `expAxRoles.coord n` and `pubAxRoles.coord n` whenever `n` is bound in `pubAxRoles`. -/
theorem expAxRoles_coord_of_pub {n : Name}
    {rc_pub : RoleCoord (ζ := famAxSigs P.ζ syn.universes.length b.types.length)}
    (hpub : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord n = some rc_pub) :
    let p := b.types.length
    let r := syn.registry.length
    let ℓ₀ := syn.universes.length
    let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
    (∃ rc₀ : RoleCoord (ζ := P.ζ), P.ρ.coord n = some rc₀ ∧
      rc_pub = rc₀.map (famAxPrefix P.ζ ℓ₀ p) ∧
      ρexp.coord n = some (rc₀.map (famAxPrefix P.ζ ℓ₀ (p + r)))) ∨
    (∃ s : Fin p, n = primNamesFn b s ∧
      rc_pub = .const .axiom ℓ₀ (famAxHeadOf P.ζ ℓ₀ p s) ∧
      ρexp.coord n = some (.const .axiom ℓ₀ (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.castAdd r s)))) := by
  intro p r ℓ₀ ρexp
  by_cases hprim : ∃ s : Fin p, n = primNamesFn b s
  · obtain ⟨s, rfl⟩ := hprim
    have h1 := axRoles_coord_fam P.ρ
      (fun s' : Fin p => bev.fe.A (Fin.castAdd r s'))
      (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
      (fun s' => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s')))
      p (Nat.le_refl p) s s.isLt
    change (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).coord (primNamesFn b s) = _ at h1
    rw [hpub] at h1; cases h1
    have h2 := axRoles_coord_fam P.ρ bev.fe.A (expNamesFn b syn bev.priv)
      (expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a => (bev.priv_fresh a).2))
      (fun j => by
        cases j using Fin.addCases with
        | left s' =>
          simp only [expNamesFn, Fin.append_left]
          exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s'))
        | right a =>
          simp only [expNamesFn, Fin.append_right]
          exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1)
      (p + r) (Nat.le_refl (p + r)) (Fin.castAdd r s) (Fin.castAdd r s).isLt
    have hexpName : expNamesFn b syn bev.priv (Fin.castAdd r s) = primNamesFn b s := by
      dsimp only [expNamesFn, p, r]; exact Fin.append_left _ _ s
    rw [hexpName] at h2
    exact Or.inr ⟨s, rfl, rfl, h2⟩
  · have hne : ∀ s : Fin p, s.val < p → n ≠ primNamesFn b s := fun s _ h => hprim ⟨s, h⟩
    have ⟨rc₀, hrc₀, hrcEq⟩ := axRoles_coord_reflect p (Nat.le_refl p) hne hpub
    have hext := axRoles_extends P.ρ bev.fe.A (expNamesFn b syn bev.priv)
      (expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a => (bev.priv_fresh a).2))
      (fun j => by
        cases j using Fin.addCases with
        | left s' =>
          simp only [expNamesFn, Fin.append_left]
          exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s'))
        | right a =>
          simp only [expNamesFn, Fin.append_right]
          exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1)
      (p + r) (Nat.le_refl (p + r))
    have h2 := hext.coord_mono n rc₀ hrc₀
    rw [axEnvPrefix_sigs] at h2
    exact Or.inl ⟨rc₀, hrc₀, hrcEq, h2⟩

/-- `restoreMap` sends any `expAxRoles.head n ls` to `pubAxRoles.head n ls` whenever `pubAxRoles.head n ls` succeeds! -/
theorem restoreMap_head_of_pub {n : Name} {ℓ : Nat} {ls : List (Level ℓ)}
    {t_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0}
    {t_exp : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0}
    (hpub : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).head n ls = some t_pub)
    (hexp : (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).head n ls = some t_exp) :
    restoreMap P b syn bev t_exp = t_pub := by
  let p := b.types.length
  let r := syn.registry.length
  let ℓ₀ := syn.universes.length
  let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
  let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
  change ρpub.head n ls = some t_pub at hpub
  change ρexp.head n ls = some t_exp at hexp
  unfold Roles.head at hpub hexp
  cases hcoord_pub : ρpub.coord n with
  | none => rw [hcoord_pub] at hpub; cases hpub
  | some rc_pub =>
    cases hcoord_exp : ρexp.coord n with
    | none => rw [hcoord_exp] at hexp; cases hexp
    | some rc_exp =>
      rw [hcoord_pub] at hpub; rw [hcoord_exp] at hexp
      change ρpub.denote rc_pub ls = some t_pub at hpub
      change ρexp.denote rc_exp ls = some t_exp at hexp
      have hden_pub := hpub
      have hden_exp := hexp
      rcases expAxRoles_coord_of_pub P b syn bev hcoord_pub with
        ⟨rc₀, hrc₀, rfl, hcoord_exp'⟩ | ⟨s, rfl, rfl, hcoord_exp'⟩
      · rw [hcoord_exp'] at hcoord_exp; cases hcoord_exp
        have hextExp := axRoles_extends P.ρ bev.fe.A (expNamesFn b syn bev.priv)
          (expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a => (bev.priv_fresh a).2))
          (fun j => by
            cases j using Fin.addCases with
            | left s' =>
              simp only [expNamesFn, Fin.append_left]
              exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s'))
            | right a =>
              simp only [expNamesFn, Fin.append_right]
              exact coord_none_of_not_mem_rows P (bev.priv_fresh a.val).1)
          (p + r) (Nat.le_refl (p + r))
        have hpreExpSigs := axEnvPrefix_sigs P.E bev.fe.A (p + r) (Nat.le_refl (p + r))
        have hne : ∀ s : Fin p, n ≠ primNamesFn b s := fun s h => by
          have hnone := coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s))
          rw [← h, hrc₀] at hnone; cases hnone
        obtain ⟨t₀, ht₀, rfl⟩ := axRoles_head_reflect hne (show ρpub.head n ls = some t_pub by
          unfold Roles.head; rw [hcoord_pub]; exact hden_pub)
        have ht₀_exp : ρexp.head n ls = some (t₀.map (famAxPrefix P.ζ ℓ₀ (p + r))) := by
          have h1 := Roles.head_map hextExp ht₀
          rwa [hpreExpSigs] at h1
        have hden_exp' : ρexp.head n ls = some t_exp := by
          unfold Roles.head; rw [hcoord_exp']; exact hden_exp
        rw [ht₀_exp] at hden_exp'; cases hden_exp'
        exact axMap_of_prefix (famAxPrefix P.ζ ℓ₀ p) (restoreTerm P b syn bev) t₀
      · rw [hcoord_exp'] at hcoord_exp; cases hcoord_exp
        simp only [Roles.denote, Option.map_eq_some_iff] at hden_pub hden_exp
        obtain ⟨lsF1, hlsF1, rfl⟩ := hden_pub
        obtain ⟨lsF2, hlsF2, rfl⟩ := hden_exp
        rw [hlsF1] at hlsF2; cases hlsF2
        unfold restoreMap
        simp only [axMap, classifyFamAxHead_fam]
        unfold restoreTerm toSortIdx
        have hlt : (Fin.castAdd syn.registry.length s).val < b.types.length := s.isLt
        simp only [hlt, ↓reduceDIte]
        rw [Expr.wkClosed_eq_rename]
        have hid : (Fin.elim0 : Ren 0 0) = Ren.id := funext fun v => v.elim0
        rw [hid, Expr.rename_id]
        congr 2

theorem restoreMap_litN_of_pub {ℓ k : Nat}
    {t_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0}
    {t_exp : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0}
    (hpub : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litN k = some t_pub)
    (hexp : (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).litN k = some t_exp) :
    restoreMap P b syn bev t_exp = t_pub := by
  induction k generalizing t_pub t_exp with
  | zero => exact restoreMap_head_of_pub P b syn bev hpub hexp
  | succ k ih =>
    simp only [Roles.litN, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hpub hexp
    obtain ⟨sp, hsp, np, hnp, rfl⟩ := hpub
    obtain ⟨se, hse, ne, hne, rfl⟩ := hexp
    change Expr.app (restoreMap P b syn bev se) (restoreMap P b syn bev ne) = .app sp np
    rw [restoreMap_head_of_pub P b syn bev hsp hse, ih hnp hne]

theorem restoreMap_litL_of_pub {ℓ : Nat} : ∀ (cs : List Char)
    {t_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0}
    {t_exp : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0},
    (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litL cs = some t_pub →
    (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).litL cs = some t_exp →
    restoreMap P b syn bev t_exp = t_pub
  | [], _, _, hpub, hexp => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hpub hexp
    obtain ⟨n1, hn1, c1, hc1, rfl⟩ := hpub
    obtain ⟨n2, hn2, c2, hc2, rfl⟩ := hexp
    change Expr.app (restoreMap P b syn bev n2) (restoreMap P b syn bev c2) = .app n1 c1
    rw [restoreMap_head_of_pub P b syn bev hn1 hn2, restoreMap_head_of_pub P b syn bev hc1 hc2]
  | c :: cs, _, _, hpub, hexp => by
    simp only [Roles.litL, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hpub hexp
    obtain ⟨co1, hco1, ch1, hch1, of1, hof1, n1, hn1, tl1, htl1, rfl⟩ := hpub
    obtain ⟨co2, hco2, ch2, hch2, of2, hof2, n2, hn2, tl2, htl2, rfl⟩ := hexp
    change Expr.app (Expr.app (Expr.app (restoreMap P b syn bev co2) (restoreMap P b syn bev ch2))
      (Expr.app (restoreMap P b syn bev of2) (restoreMap P b syn bev n2))) (restoreMap P b syn bev tl2) = _
    rw [restoreMap_head_of_pub P b syn bev hco1 hco2,
      restoreMap_head_of_pub P b syn bev hch1 hch2,
      restoreMap_head_of_pub P b syn bev hof1 hof2,
      restoreMap_litN_of_pub P b syn bev hn1 hn2,
      restoreMap_litL_of_pub cs htl1 htl2]

theorem restoreMap_litS_of_pub {ℓ : Nat} {s : String}
    {t_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) ℓ 0}
    {t_exp : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0}
    (hpub : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).litS s = some t_pub)
    (hexp : (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh).litS s = some t_exp) :
    restoreMap P b syn bev t_exp = t_pub := by
  simp only [Roles.litS, Bind.bind, Option.bind_eq_some_iff, pure, Option.some.injEq] at hpub hexp
  obtain ⟨of1, hof1, l1, hl1, rfl⟩ := hpub
  obtain ⟨of2, hof2, l2, hl2, rfl⟩ := hexp
  change Expr.app (restoreMap P b syn bev of2) (restoreMap P b syn bev l2) = .app of1 l1
  rw [restoreMap_head_of_pub P b syn bev hof1 hof2, restoreMap_litL_of_pub P b syn bev s.toList hl1 hl2]

/-- Apply `restoreMap` entrywise to a `LocalTele` over `famAxSigs P.ζ ℓ₀ (p + r)`. -/
def localTeleRestore {ℓ : Nat} :
    ∀ {n m : Nat}, LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n m →
      LocalTele (famAxSigs P.ζ syn.universes.length b.types.length) ℓ n m
  | 0, 0, .nil => .nil
  | _ + 1, _ + 1, .snocVar Ξ A => .snocVar (localTeleRestore Ξ) (restoreMap P b syn bev A)
  | _ + 1, _, .snocLet Ξ ty v => .snocLet (localTeleRestore Ξ) (restoreMap P b syn bev ty) (restoreMap P b syn bev v)

theorem localTeleRestore_letSubst {ℓ : Nat} :
    ∀ {n m : Nat}
      (Ξ : LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n m)
      (v : Var n),
      (localTeleRestore P b syn bev Ξ).letSubst v = restoreMap P b syn bev (Ξ.letSubst v)
  | 0, 0, .nil, v => v.elim0
  | n + 1, m + 1, .snocVar Ξ A, v => by
    cases v using Fin.lastCases with
    | last => simp [localTeleRestore, LocalTele.letSubst, restoreMap, axMap]
    | cast w =>
      simp only [localTeleRestore, LocalTele.letSubst, Subst.lift_castSucc]
      rw [localTeleRestore_letSubst Ξ w]
      exact axMap_rename _ _ _ _
  | n + 1, m, .snocLet Ξ _ val, v => by
    cases v using Fin.lastCases with
    | last =>
      simp only [localTeleRestore, LocalTele.letSubst, Subst.extend_last]
      have hsub : (localTeleRestore P b syn bev Ξ).letSubst =
          fun w => restoreMap P b syn bev (Ξ.letSubst w) :=
        funext (localTeleRestore_letSubst Ξ)
      rw [hsub]; simp only [restoreMap]; rw [axMap_subst]
    | cast w =>
      simp only [localTeleRestore, LocalTele.letSubst, Subst.extend_castSucc]
      exact localTeleRestore_letSubst Ξ w

theorem localTeleRestore_toCtx {ℓ : Nat} :
    ∀ {n m : Nat}
      (Ξ : LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ n m),
      (localTeleRestore P b syn bev Ξ).toCtx = restoreMapCtx P b syn bev Ξ.toCtx
  | 0, 0, .nil => rfl
  | _ + 1, _ + 1, .snocVar Ξ A => by
    change (localTeleRestore P b syn bev Ξ).toCtx.snoc
        ((restoreMap P b syn bev A).subst (localTeleRestore P b syn bev Ξ).letSubst) =
      (restoreMapCtx P b syn bev Ξ.toCtx).snoc (restoreMap P b syn bev (A.subst Ξ.letSubst))
    have hsub : (localTeleRestore P b syn bev Ξ).letSubst =
        fun w => restoreMap P b syn bev (Ξ.letSubst w) :=
      funext (localTeleRestore_letSubst P b syn bev Ξ)
    rw [localTeleRestore_toCtx Ξ, hsub]; simp only [restoreMap]; rw [axMap_subst]
  | _ + 1, _, .snocLet Ξ _ _ => by
    simp only [localTeleRestore, LocalTele.toCtx]
    exact localTeleRestore_toCtx Ξ

theorem localTeleRestore_ofCtx {ℓ : Nat} :
    ∀ {n : Nat} (Γ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 n),
      localTeleRestore P b syn bev (LocalTele.ofCtx Γ) = LocalTele.ofCtx (restoreMapCtx P b syn bev Γ)
  | 0, .nil => rfl
  | _ + 1, .snoc Γ A => by
    change (localTeleRestore P b syn bev (LocalTele.ofCtx Γ)).snocVar (restoreMap P b syn bev A) = _
    rw [localTeleRestore_ofCtx Γ]; rfl

/-- Any closed `Reads` in `fe.expEnv` of a tree that also reads in `fe.pubEnv` descends via
`restoreMap` to a `Reads` in `fe.pubEnv` at `localTeleRestore Ξ_exp`! -/
theorem restore_reads_of_pub {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) :
    ∀ {t : Term} {n₁ m₁ n₂ m₂ : Nat}
      {Ξ_exp : LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n₁ m₁}
      {Ξ_pub : LocalTele (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length n₂ m₂}
      {x' : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n₁}
      {x : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length n₂},
      Reads bev.fe.expEnv .all
        (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
        syn.universes bev.universes_nodup Ξ_exp (fun _ => none) t x' →
      Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
        syn.universes bev.universes_nodup Ξ_pub (fun _ => none) t x →
      Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
        syn.universes bev.universes_nodup
        (localTeleRestore P b syn bev Ξ_exp) (fun _ => none) t (restoreMap P b syn bev x') := by
  intro t
  let p := b.types.length
  let r := syn.registry.length
  let ℓ₀ := syn.universes.length
  let prePubEnv := axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd r s)) p (Nat.le_refl p)
  have hprePubSigs : prePubEnv.sigs = famAxPrefix P.ζ ℓ₀ p := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
  have hheadComp : ∀ {ζ₁ ζ₂ ζ₃ : Sigs} (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) {sig : Sig} (η : Head ζ₁ sig),
      η.map (p₁ ≫ p₂) = (η.map p₁).map p₂ := by
    intro ζ₁ ζ₂ ζ₃ p₁ p₂ sig η
    induction p₂ with
    | refl => rfl
    | step p₂' ih => exact congrArg Head.there ih
  induction t with
  | bound i =>
    intro _ _ _ _ _ _ _ _ hrdE _
    cases hrdE with | bound hlt => exact .bound hlt
  | free _ =>
    intro _ _ _ _ _ _ _ _ hrdE _
    cases hrdE with | free h => cases h
  | sort l =>
    intro _ _ _ _ _ _ _ _ hrdE _
    cases hrdE with | sort hu => exact .sort hu
  | const nm us =>
    intro n₁ _ _ _ _ _ _ _ hrdE hrdP
    cases hrdE with | const hlsE hhdE =>
    rename_i lsE tE
    cases hrdP with | const hlsP hhdP =>
    rename_i lsP tP
    have hlsEq := ULevel.Denotes.list_det bev.universes_nodup hlsE hlsP
    subst hlsEq
    have hhdEq := restoreMap_head_of_pub P b syn bev hhdP hhdE
    have hrw : restoreMap P b syn bev (Expr.wkClosed (n := n₁) tE) = Expr.wkClosed (n := n₁) tP := by
      rw [restoreMap, Expr.wkClosed_eq_rename, ← axMap_rename, Expr.wkClosed_eq_rename]
      exact congrArg (Expr.rename Fin.elim0) hhdEq
    rw [hrw]
    exact .const hlsE hhdP
  | natLit k =>
    intro n₁ _ _ _ _ _ _ _ hrdE hrdP
    cases hrdE with | natLit hE =>
    rename_i tE
    cases hrdP with | natLit hP =>
    rename_i tP
    have hEq := restoreMap_litN_of_pub P b syn bev hP hE
    have hrw : restoreMap P b syn bev (Expr.wkClosed (n := n₁) tE) = Expr.wkClosed (n := n₁) tP := by
      rw [restoreMap, Expr.wkClosed_eq_rename, ← axMap_rename, Expr.wkClosed_eq_rename]
      exact congrArg (Expr.rename Fin.elim0) hEq
    rw [hrw]
    exact .natLit hP
  | strLit s =>
    intro n₁ _ _ _ _ _ _ _ hrdE hrdP
    cases hrdE with | strLit hE =>
    rename_i tE
    cases hrdP with | strLit hP =>
    rename_i tP
    have hEq := restoreMap_litS_of_pub P b syn bev hP hE
    have hrw : restoreMap P b syn bev (Expr.wkClosed (n := n₁) tE) = Expr.wkClosed (n := n₁) tP := by
      rw [restoreMap, Expr.wkClosed_eq_rename, ← axMap_rename, Expr.wkClosed_eq_rename]
      exact congrArg (Expr.rename Fin.elim0) hEq
    rw [hrw]
    exact .strLit hP
  | app f a ihf iha =>
    intro _ _ _ _ _ _ _ _ hrdE hrdP
    cases hrdE with | app hfE haE =>
    cases hrdP with | app hfP haP =>
    exact .app (ihf hfE hfP) (iha haE haP)
  | lam d bd ihd ihb =>
    intro _ _ _ _ _ _ _ _ hrdE hrdP
    cases hrdE with | lam hdE hbE =>
    cases hrdP with | lam hdP hbP =>
    exact .lam (ihd hdE hdP) (ihb hbE hbP)
  | pi d bd ihd ihb =>
    intro _ _ _ _ _ _ _ _ hrdE hrdP
    cases hrdE with | pi hdE hbE =>
    cases hrdP with | pi hdP hbP =>
    exact .pi (ihd hdE hdP) (ihb hbE hbP)
  | letE d v bd ihd ihv ihb =>
    intro n₁ _ _ _ _ _ _ _ hrdE hrdP
    cases hrdE with | letE hdE hvE hbE =>
    cases hrdP with | letE hdP hvP hbP =>
    have hlf : liftFree (fun _ : Nat => (none : Option (Var n₁))) = (fun _ => none) := by
      funext x; simp [liftFree]
    have hb := ihb hbE hbP
    simp only [localTeleRestore, restoreMap] at hb
    rw [← hlf] at hb
    exact .letE (ihd hdE hdP) (ihv hvE hvP) hb
  | proj o i s ihs =>
    intro n₁ m₁ n₂ m₂ Ξ_exp Ξ_pub x' x hrdE hrdP
    cases hrdE with
    | @proj ιE ηE _ _ _ _ _ _ _ sE sSortE cE hiE lsE vE psE fieldIdxE dE
        hcoE hdecE hcE hltE hfiE hsE hsTyE _ hgpE =>
      cases hrdP with
      | @proj ιP ηP _ _ _ _ _ _ _ sP sSortP cP hiP lsP vP psP fieldIdxP dP
          hcoP hdecP hcP hltP hfiP hsP _ hsoP _ =>
        rcases expAxRoles_coord_of_pub P b syn bev hcoP with
          ⟨rc₀, hrc₀, hrcPub, hcoE'⟩ | ⟨_, _, hrcPub, _⟩
        · cases rc₀ with
          | ind η₀ s₀ =>
            cases hrcPub
            rw [hcoE'] at hcoE; cases hcoE
            obtain ⟨η₁, d₀, hηEq, hd₀, hdecE_eq⟩ := axRoles_indDecor_reflect (p + r) (Nat.le_refl (p + r)) hdecE
            have hpreExpSigs : (axEnvPrefix P.E bev.fe.A (p + r) (Nat.le_refl (p + r))).sigs =
                famAxPrefix P.ζ ℓ₀ (p + r) := axEnvPrefix_sigs P.E bev.fe.A (p + r) (Nat.le_refl (p + r))
            have hη01 : η₀ = η₁ := head_map_famAxPrefix_inj (p + r) (by rwa [hpreExpSigs] at hηEq)
            subst hη01; subst hdecE_eq
            have hextPub := axRoles_extends P.ρ (fun s' : Fin p => bev.fe.A (Fin.castAdd r s'))
              (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
              (fun s' => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s')))
              p (Nat.le_refl p)
            have hdecP_eq0 := hextPub.indDecor_mono η₀ d₀ hd₀
            have hdecP_eq : dP = (congrArg (Head.map · η₀) hprePubSigs ▸ (d₀.map prePubEnv)) := by
              have h1 : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor (η₀.map prePubEnv.sigs) =
                  some (d₀.map prePubEnv) := hdecP_eq0
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ p) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.pubEnv ηA),
                  (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor ηA = some d →
                  (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor ηB = some (he ▸ d) := by
                intro _ _ he _ h; subst he; exact h
              have h2 := htr (congrArg (Head.map · η₀) hprePubSigs) (d₀.map prePubEnv) h1
              rw [hdecP] at h2; exact Option.some.inj h2
            have hpermEq : (hηEq ▸ (d₀.map (axEnvPrefix P.E bev.fe.A (p + r) (Nat.le_refl (p + r))))).ctorPerm (.inl sSortE) cE =
                d₀.ctorPerm (.inl sSortE) cE := by
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ (p + r)) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.expEnv ηB), (he ▸ d).ctorPerm (.inl sSortE) cE = d.ctorPerm (.inl sSortE) cE := by
                intro _ _ he _; subst he; rfl
              exact htr hηEq _
            have hpermP : dP.ctorPerm (.inl sSortE) cE = d₀.ctorPerm (.inl sSortE) cE := by
              rw [hdecP_eq]
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ p) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.pubEnv ηA), (he ▸ d).ctorPerm (.inl sSortE) cE = d.ctorPerm (.inl sSortE) cE := by
                intro _ _ he _; subst he; rfl
              simpa only [IndBlockDecor.map] using htr (congrArg (Head.map · η₀) hprePubSigs) (d₀.map prePubEnv)
            have hsrcEq : (hηEq ▸ (d₀.map (axEnvPrefix P.E bev.fe.A (p + r) (Nat.le_refl (p + r))))).srcFields (.inl sSortE) cE =
                (d₀.srcFields (.inl sSortE) cE).map (famAxPrefix P.ζ ℓ₀ (p + r)) := by
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ (p + r)) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.expEnv ηB), (he ▸ d).srcFields (.inl sSortE) cE = d.srcFields (.inl sSortE) cE := by
                intro _ _ he _; subst he; rfl
              rw [htr hηEq]; simp only [IndBlockDecor.map, hpreExpSigs]
            have hsrcP : dP.srcFields (.inl sSortE) cE =
                (d₀.srcFields (.inl sSortE) cE).map (famAxPrefix P.ζ ℓ₀ p) := by
              rw [hdecP_eq]
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ p) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.pubEnv ηA), (he ▸ d).srcFields (.inl sSortE) cE = d.srcFields (.inl sSortE) cE := by
                intro _ _ he _; subst he; rfl
              rw [htr (congrArg (Head.map · η₀) hprePubSigs)]; simp only [IndBlockDecor.map, hprePubSigs]
            have hseedExp : Head.map (axPre P.pre bev.fe.A (p + r) (Nat.le_refl (p + r))).sigs
                (Head.here : Head punitSigs (.inductive PUnit.sig)) =
                (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ ℓ₀ (p + r)) := by
              have h1 : (axPre P.pre bev.fe.A (p + r) (Nat.le_refl (p + r))).sigs =
                  P.pre.sigs ≫ famAxPrefix P.ζ ℓ₀ (p + r) := by
                rw [← hpreExpSigs]; exact sigsPrefix_eq _ _
              rw [h1]; exact hheadComp _ _ _
            have hseedPub : Head.map (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs
                (Head.here : Head punitSigs (.inductive PUnit.sig)) =
                (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ ℓ₀ p) := by
              have h1 : (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs =
                  P.pre.sigs ≫ famAxPrefix P.ζ ℓ₀ p := by
                rw [← hprePubSigs]; exact sigsPrefix_eq _ _
              rw [h1]; exact hheadComp _ _ _
            rw [hseedExp] at hgpE ⊢
            rw [hsrcEq, hpermEq] at hgpE
            have hgp0 : TelescopeProjOK P.E η₀ (Head.here.map P.pre.sigs) sSortE cE hiE lsE vE
                (d₀.ctorPerm (.inl sSortE) cE) (d₀.srcFields (.inl sSortE) cE) ⟨i, hltE⟩ :=
              telescopeProjOK_descend_axEnv bev.fe (punitHead_block P) hgpE
            have hgpPub : TelescopeProjOK bev.fe.pubEnv (η₀.map (famAxPrefix P.ζ ℓ₀ p))
                (Head.map (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs Head.here)
                sSortE cE hiE lsE vE (dP.ctorPerm (.inl sSortE) cE) (dP.srcFields (.inl sSortE) cE) ⟨i, hltE⟩ := by
              rw [hseedPub, hpermP, hsrcP]
              have h1 : TelescopeProjOK bev.fe.pubEnv (η₀.map prePubEnv.sigs)
                  ((Head.here.map P.pre.sigs).map prePubEnv.sigs) sSortE cE hiE lsE vE
                  (d₀.ctorPerm (.inl sSortE) cE) ((d₀.srcFields (.inl sSortE) cE).map prePubEnv.sigs) ⟨i, hltE⟩ :=
                ⟨hgp0.1.map prePubEnv, fun f hfi hft hm => by
                  obtain ⟨vf, hvf⟩ := hgp0.2 f hfi hft ((Leap.SessionTheory.srcFieldMentioned_map_iff prePubEnv _ f).mp hm)
                  exact ⟨vf, hvf.map prePubEnv⟩⟩
              simpa only [hprePubSigs] using h1
            -- Rewrite `restoreMap (canonicalProjTerm ...)` using `axMap_canonicalProjTerm`!
            have hcanEq : restoreMap P b syn bev
                (canonicalProjTerm bev.fe.expEnv (η₀.map (famAxPrefix P.ζ ℓ₀ (p + r)))
                  ((Head.here.map P.pre.sigs).map (famAxPrefix P.ζ ℓ₀ (p + r)))
                  sSortE cE hiE lsE vE psE fieldIdxE sE) =
                canonicalProjTerm bev.fe.pubEnv (η₀.map (famAxPrefix P.ζ ℓ₀ p))
                  (Head.map (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs Head.here)
                  sSortE cE hiE lsE vE (fun q => restoreMap P b syn bev (psE q)) fieldIdxE
                  (restoreMap P b syn bev sE) := by
              rw [hseedPub]
              have h1 := axMap_canonicalProjTerm (E₀ := P.E) (E₁ := bev.fe.pubEnv) (pre := prePubEnv)
                (target := restoreTerm P b syn bev) (A := bev.fe.A)
                η₀ (Head.here.map P.pre.sigs) sSortE cE hiE lsE vE psE fieldIdxE sE
              simpa only [restoreMap, hprePubSigs] using h1
            rw [hcanEq]
            -- Map subject typing by `restoreMap_defeq`!
            have hsubTy : bev.fe.pubEnv[(localTeleRestore P b syn bev Ξ_exp).toCtx] ⊢
                (restoreMap P b syn bev sE).subst (localTeleRestore P b syn bev Ξ_exp).letSubst :
                .ind (η₀.map (famAxPrefix P.ζ ℓ₀ p)) sSortE lsE
                  (fun q => (restoreMap P b syn bev (psE q)).subst (localTeleRestore P b syn bev Ξ_exp).letSubst)
                  hiE.elim := by
              have h1 := restoreMap_defeq P b syn bev hlay hsTyE
              rw [← localTeleRestore_toCtx P b syn bev Ξ_exp] at h1
              have hls : (localTeleRestore P b syn bev Ξ_exp).letSubst =
                  fun w => restoreMap P b syn bev (Ξ_exp.letSubst w) :=
                funext (localTeleRestore_letSubst P b syn bev Ξ_exp)
              have h2 : restoreMap P b syn bev (sE.subst Ξ_exp.letSubst) =
                  (restoreMap P b syn bev sE).subst (localTeleRestore P b syn bev Ξ_exp).letSubst := by
                rw [hls]; simp only [restoreMap]; rw [axMap_subst]
              have h3 : restoreMap P b syn bev
                  (.ind (η₀.map (famAxPrefix P.ζ ℓ₀ (p + r))) sSortE lsE (fun q => (psE q).subst Ξ_exp.letSubst) hiE.elim) =
                  .ind (η₀.map (famAxPrefix P.ζ ℓ₀ p)) sSortE lsE
                    (fun q => (restoreMap P b syn bev (psE q)).subst (localTeleRestore P b syn bev Ξ_exp).letSubst)
                    hiE.elim := by
                simp only [restoreMap, axMap, p, r, ℓ₀, unstepFamAxHead_base]
                congr 1
                · funext q; rw [hls]; simp only [restoreMap]; rw [axMap_subst]
                · funext j; exact hiE.elim j
              rwa [h2, h3] at h1
            exact .proj hcoP hdecP hcE hltE (by rw [hpermP, ← hpermEq]; exact hfiE)
              (ihs hsE hsP) hsubTy hsoP hgpPub
          | _ => cases hrcPub
        · cases hrcPub

/-- **Restore reading coherence on unchanged trees (`restore_reads_equiv_gen`):**
10-line corollary of `restore_reads_of_pub` + `reads_unique_defeq_gen`! -/
theorem restore_reads_equiv_gen {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {t : Term} {n m : Nat}
    {Ξ_exp : LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n m}
    {Ξ_pub : LocalTele (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length n m}
    {x' : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) syn.universes.length n}
    {x : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length n}
    {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m}
    (hΓp : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ ok)
    (hctx : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev Ξ_exp.toCtx) Ξ_pub.toCtx)
    (hsub : SubstEquiv bev.fe.pubEnv Ξ_pub.toCtx
      (fun v => restoreMap P b syn bev (Ξ_exp.letSubst v)) Ξ_pub.letSubst)
    (hrdE : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup Ξ_exp (fun _ => none) t x')
    (hrdP : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup Ξ_pub (fun _ => none) t x)
    (htyP : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ x.subst Ξ_pub.letSubst : T_pub) :
    bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
      restoreMap P b syn bev (x'.subst Ξ_exp.letSubst) ≡ x.subst Ξ_pub.letSubst : T_pub := by
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hrdRest := restore_reads_of_pub P b syn bev hlay hrdE hrdP
  have hls : (localTeleRestore P b syn bev Ξ_exp).letSubst =
      fun v => restoreMap P b syn bev (Ξ_exp.letSubst v) :=
    funext (localTeleRestore_letSubst P b syn bev Ξ_exp)
  have h1 := reads_unique_defeq_gen hEnvPub hΓp
    (ctxEquiv_refl hΓp)
    (by rw [localTeleRestore_toCtx]; exact hctx)
    (fun _ => .inl rfl)
    (by rw [hls]; exact fun _ => .inl rfl)
    (substEquiv_symm hsub)
    (fun _ _ _ h1 => by cases h1)
    hrdP hrdRest htyP
  have hrw : (restoreMap P b syn bev x').subst (fun v => restoreMap P b syn bev (Ξ_exp.letSubst v)) =
      restoreMap P b syn bev (x'.subst Ξ_exp.letSubst) := by
    simp only [restoreMap]; rw [axMap_subst]
  rw [hrw] at h1
  exact h1.symm

end RestoreReads

/-! ### 3. **S2** (`replaceBody_restore_defeq` and `replaceBody_extMap_defeqNoRec`) -/

section S2

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

/-- Unfolding `DExpr.abstractParam np cb inner d = some absD`: `d = DExpr.lift cb inner absD`! -/
theorem dexpr_abstractParam_eq_lift :
    ∀ {Hd : Type} (np cb inner : Nat) {d absD : DExpr Hd},
      DExpr.abstractParam np cb inner d = some absD →
      d = DExpr.lift cb inner absD
  | _, np, cb, inner, .bound idx, absD, h => by
    unfold DExpr.abstractParam at h
    split at h
    · next h1 => cases h; simp [DExpr.lift, h1]
    · next h1 =>
      split at h
      · cases h
      · next h2 =>
        split at h
        · next h3 =>
          cases h
          have hge : ¬ (idx - cb < inner) := by omega
          simp [DExpr.lift, hge]; omega
        · cases h
  | _, _, _, _, .sort _, _, h => by cases h; rfl
  | _, _, _, _, .const _ _, _, h => by cases h; rfl
  | _, np, cb, inner, .app f a, absD, h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨f', hf', a', ha', rfl⟩ := h
    exact congrArg₂ DExpr.app (dexpr_abstractParam_eq_lift np cb inner hf')
      (dexpr_abstractParam_eq_lift np cb inner ha')
  | _, np, cb, inner, .lam t bd, absD, h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact congrArg₂ DExpr.lam (dexpr_abstractParam_eq_lift np cb inner ht')
      (dexpr_abstractParam_eq_lift np cb (inner + 1) hb')
  | _, np, cb, inner, .pi t bd, absD, h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', b', hb', rfl⟩ := h
    exact congrArg₂ DExpr.pi (dexpr_abstractParam_eq_lift np cb inner ht')
      (dexpr_abstractParam_eq_lift np cb (inner + 1) hb')
  | _, np, cb, inner, .letE t v bd, absD, h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨t', ht', v', hv', b', hb', rfl⟩ := h
    rw [dexpr_abstractParam_eq_lift np cb inner ht', dexpr_abstractParam_eq_lift np cb inner hv',
      dexpr_abstractParam_eq_lift np cb (inner + 1) hb']; rfl
  | _, np, cb, inner, .proj o i s, absD, h => by
    simp only [DExpr.abstractParam, Bind.bind, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨s', hs', rfl⟩ := h
    exact congrArg (DExpr.proj o i) (dexpr_abstractParam_eq_lift np cb inner hs')
  | _, _, _, _, .natLit _, _, h => by cases h; rfl
  | _, _, _, _, .strLit _, _, h => by cases h; rfl

/-- `e = args.foldl .app hd` whenever `e.spine = (hd, args)`. -/
theorem dexpr_spine_eq_foldl {Hd : Type} :
    ∀ (e : DExpr Hd), e.spine.2.foldl .app e.spine.1 = e
  | .app f a => by
    simp only [DExpr.spine, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact congrArg (DExpr.app · a) (dexpr_spine_eq_foldl f)
  | .bound _ | .sort _ | .const _ _ | .lam _ _ | .pi _ _ | .letE _ _ _
  | .proj _ _ _ | .natLit _ | .strLit _ => rfl

/-- Unfolding `Reads` of a left-associated application spine `args.foldl .app hd`. -/
theorem reads_foldl_app {ζ : Sigs} {E : Env ζ} {pre : punitEnv.as ⟶ E.as} {ρ : Roles E pre}
    {ps : List Name} {hnd : ps.Nodup} {n m : Nat} {Ξ : LocalTele ζ ps.length n m}
    {φ : Nat → Option (Var n)} (priv : Nat → Name) :
    ∀ (args : List (DExpr SessionHead)) (hd : DExpr SessionHead) (x : Expr ζ ps.length n),
      Reads E .all ρ ps hnd Ξ φ (dexprToTerm priv (args.foldl .app hd)) x →
      ∃ (xh : Expr ζ ps.length n) (xargs : Fin args.length → Expr ζ ps.length n),
        x = xh.apps xargs ∧
        Reads E .all ρ ps hnd Ξ φ (dexprToTerm priv hd) xh ∧
        ∀ i : Fin args.length, Reads E .all ρ ps hnd Ξ φ (dexprToTerm priv args[i]) (xargs i)
  | [], hd, x, hrd => ⟨x, Fin.elim0, by simp [Expr.apps], hrd, fun i => i.elim0⟩
  | args, hd, x, hrd => by
    induction args using List.reverseRecOn generalizing x with
    | nil => exact ⟨x, Fin.elim0, by simp [Expr.apps], hrd, fun i => i.elim0⟩
    | append_singleton init a ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil] at hrd
      change Reads E .all ρ ps hnd Ξ φ (.app (dexprToTerm priv (init.foldl .app hd)) (dexprToTerm priv a)) x at hrd
      cases hrd with
      | app hf ha =>
        rename_i f' a'
        obtain ⟨xh, xargs, rfl, hhd, hinit⟩ := ih f' hf
        let xargs' : Fin (init ++ [a]).length → Expr ζ ps.length n :=
          fun i => (Fin.snoc (α := fun _ => Expr ζ ps.length n) xargs a')
            (i.cast (by simp : (init ++ [a]).length = init.length + 1))
        refine ⟨xh, xargs', ?_, hhd, fun i => ?_⟩
        · have heq : (init ++ [a]).length = init.length + 1 := by simp
          simp only [Expr.apps, xargs']
          have hgen : ∀ (m : Nat) (hm : m = init.length + 1) (f : Fin (init.length + 1) → Expr ζ ps.length n),
              Fin.foldl m (fun acc j => .app acc (f (j.cast hm))) xh =
                .app (Fin.foldl init.length (fun acc j => .app acc (f j.castSucc)) xh) (f (Fin.last init.length)) := by
            intro m hm f; subst hm; rw [Fin.foldl_succ_last]; rfl
          rw [hgen (init ++ [a]).length heq (Fin.snoc xargs a')]
          simp only [Fin.snoc_last, Fin.snoc_castSucc]
        · cases hi : i.cast (by simp : (init ++ [a]).length = init.length + 1) using Fin.lastCases with
          | last =>
            have hi_eq : i.val = init.length := by
              have := congrArg Fin.val hi; simpa using this
            have hget : (init ++ [a])[i] = a := by simp [hi_eq]
            simp only [xargs', hi, Fin.snoc_last, hget]
            exact ha
          | cast j =>
            have hi_eq : i.val = j.val := by
              have := congrArg Fin.val hi; simpa using this
            have hget : (init ++ [a])[i] = init[j] := by
              simp [hi_eq, List.getElem_append_left j.isLt]
            simp only [xargs', hi, Fin.snoc_castSucc, hget]
            exact hinit j

private theorem list_forall2_append {α β : Type} {R : α → β → Prop}
    {l₁ l₂ : List α} {r₁ r₂ : List β}
    (h1 : List.Forall₂ R l₁ r₁) (h2 : List.Forall₂ R l₂ r₂) :
    List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) := by
  induction h1 with
  | nil => exact h2
  | cons hab _ ih => exact .cons hab ih

/-- `ULevel.Denotes` for `syn.universes.map RawUniv.param` is `Level.param`. -/
theorem ulevel_denotes_params (ps : List Name) :
    List.Forall₂ (ULevel.Denotes ps)
      ((ps.map RawUniv.param).map ULevel.ofRaw)
      ((List.finRange ps.length).map Level.param) := by
  have haux : ∀ (k : Nat) (hk : k ≤ ps.length),
      List.Forall₂ (ULevel.Denotes ps)
        (((ps.take k).map RawUniv.param).map ULevel.ofRaw)
        (((List.finRange ps.length).take k).map Level.param) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : k < ps.length := hk
      have ht1 : ps.take (k + 1) = ps.take k ++ [ps[k]] := List.take_succ_eq_append_getElem hlt
      have ht2 : (List.finRange ps.length).take (k + 1) =
          (List.finRange ps.length).take k ++ [⟨k, hlt⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hlt])]; simp
      rw [ht1, ht2]
      simp only [List.map_append, List.map_cons, List.map_nil]
      exact list_forall2_append (ih (Nat.le_of_succ_le hk)) (.cons (.param ⟨k, hlt⟩) .nil)
  have hfull := haux ps.length (Nat.le_refl _)
  rw [List.take_of_length_le (Nat.le_refl _), List.take_of_length_le (by simp)] at hfull
  exact hfull

private theorem tele_le_end_rt {α : Nat → Type} {a b : Nat} (Δ : Tele α a b) : a ≤ b := by
  induction Δ with
  | nil => exact Nat.le_refl _
  | snoc _ _ ih => exact Nat.le_succ_of_le ih

/-- Splitting a telescope `Δ : Ctx ζ ℓ a (a + k + m)` at `a + k` into prefix + suffix. -/
theorem ctx_split_add {ζ : Sigs} {ℓ a k m : Nat} (Δ : Ctx ζ ℓ a (a + k + m)) :
    ∃ (Δ₁ : Ctx ζ ℓ a (a + k)) (Δ₂ : Ctx ζ ℓ (a + k) (a + k + m)),
      Δ = Δ₁ ++ Δ₂ := by
  induction m with
  | zero => exact ⟨Δ, .nil, rfl⟩
  | succ m ih =>
    cases Δ with
    | snoc Δ' A =>
      obtain ⟨Δ₁, Δ₂, rfl⟩ := ih Δ'
      exact ⟨Δ₁, Δ₂.snoc A, rfl⟩

/-- Splitting a closed context `Δ : Ctx ζ ℓ 0 (k + m)` at `k` into prefix + suffix. -/
theorem ctx_split_add0 {ζ : Sigs} {ℓ k m : Nat} (Δ : Ctx ζ ℓ 0 (k + m)) :
    ∃ (Δ₁ : Ctx ζ ℓ 0 k) (Δ₂ : Ctx ζ ℓ k (k + m)),
      Δ = Δ₁ ++ Δ₂ := by
  induction m with
  | zero => exact ⟨Δ, .nil, rfl⟩
  | succ m ih =>
    cases Δ with
    | snoc Δ' A =>
      obtain ⟨Δ₁, Δ₂, rfl⟩ := ih Δ'
      exact ⟨Δ₁, Δ₂.snoc A, rfl⟩

private theorem typeEq_sort_ne_forallE {ζ : Sigs} {E : Env ζ} {ℓ n : Nat} {Δ : Ctx ζ ℓ 0 n}
    (hE : EnvWF E) (hΔ : E[Δ] ⊢ ok) {l : Level ℓ} {t : Expr ζ ℓ n} {t' : Expr ζ ℓ (n + 1)}
    (h : E[Δ] ⊢ .sort l ≡ .forallE t t' typ) : False := by
  have ⟨_, hr⟩ := h.right
  have ⟨⟨_, ht⟩, ⟨_, ht'⟩⟩ := hr.forallE_inv
  have hp : ((Metalean.CoherentShape.piAtom (Metalean.Ty.pairOfTyping (⟨Δ, hΔ⟩ : CtxCat E ℓ).as ht ht')) ∈
      ((Metalean.CoherentShape.rawInterpret (Metalean.CoherentShape.CodeAssignment.piLimit E ℓ) (⟨Δ, hΔ⟩ : CtxCat E ℓ) (.forallE t t')).app _ (𝟙 _).op
        fun _ ↦ ⊥).app (𝟙 _)) := by
    rw [Metalean.CoherentShape.rawInterpret_forallE _ ht ht',
      Metalean.CoherentShape.RawFamily.mem_piAtom_pi_value_iff]
    simp
  rw [← h.rawInterpret_eq hΔ hE, Metalean.CoherentShape.rawInterpret_sort,
    Metalean.CoherentShape.RawFamily.sort_value] at hp
  cases hp with
  | collapse hbot => cases hbot

/-- Splitting `TeleWF` along an appended telescope. -/
theorem teleWF_append_inv {ζ : Sigs} {E : Env ζ} {ℓ a b c : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 a} {Δ₁ : Ctx ζ ℓ a b} {Δ₂ : Ctx ζ ℓ b c}
    (h : TeleWF E P Γ (Δ₁ ++ Δ₂)) :
    TeleWF E P Γ Δ₁ ∧ TeleWF E P (Γ ++ Δ₁) Δ₂ := by
  induction Δ₂ with
  | nil => exact ⟨h, .nil⟩
  | snoc Δ₂' A ih =>
    cases h with
    | snoc h' hA =>
      obtain ⟨h1, h2⟩ := ih h'
      refine ⟨h1, .snoc h2 ?_⟩
      change ∃ u, P u ∧ E[(Γ ++ Δ₁) ++ Δ₂'] ⊢ A : .sort u
      rw [Tele.append_assoc]
      exact hA

/-- Splitting `TeleWF` on a closed context `Δ₁ ++ Δ₂`. -/
theorem teleWF_append_inv0 {ζ : Sigs} {E : Env ζ} {ℓ b c : Nat} {P : Level ℓ → Prop}
    {Δ₁ : Ctx ζ ℓ 0 b} {Δ₂ : Ctx ζ ℓ b c}
    (h : TeleWF E P .nil (Δ₁ ++ Δ₂)) :
    TeleWF E P .nil Δ₁ ∧ TeleWF E P Δ₁ Δ₂ := by
  obtain ⟨h1, h2⟩ := teleWF_append_inv h
  rw [Tele.nil_append] at h2
  exact ⟨h1, h2⟩

/-- Splitting `TeleWF` on a `snoc`. -/
theorem teleWF_snoc_inv {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat} {P : Level ℓ → Prop}
    {Γ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ a b} {A : Expr ζ ℓ b}
    (h : TeleWF E P Γ (Δ.snoc A)) :
    TeleWF E P Γ Δ ∧ ∃ u, P u ∧ E[Γ ++ Δ] ⊢ A : .sort u := by
  cases h with | snoc h' hA => exact ⟨h', hA⟩

/-- `CtxEquiv` is preserved by `Ctx.substN` along a `SubstWF` into the LHS prefix. -/
theorem ctxEquiv_substN_of_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ₁ Γ₂ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ 0 b} {σ : Subst ζ ℓ a b}
    (hΔ : E[Δ] ⊢ ok) (hσ : E[Δ] ⊢ σ ⊣ Γ₁) :
    ∀ {k : Nat} {Θ₁ : Ctx ζ ℓ a (a + k)} {Θ₂ : Ctx ζ ℓ a (a + k)},
      CtxEquiv E (Γ₁ ++ Θ₁) (Γ₂ ++ Θ₂) →
      CtxEquiv E (Δ ++ Ctx.substN σ k Θ₁) (Δ ++ Ctx.substN σ k Θ₂)
  | 0, Θ₁, Θ₂, _ => by
    cases Θ₁ with
    | nil =>
      cases Θ₂ with
      | nil => exact ctxEquiv_refl hΔ
      | snoc Θ₂' _ => exact absurd (tele_le_end_rt Θ₂') (Nat.not_succ_le_self _)
    | snoc Θ₁' _ => exact absurd (tele_le_end_rt Θ₁') (Nat.not_succ_le_self _)
  | k + 1, Θ₁, Θ₂, hEq => by
    cases Θ₁ with
    | snoc Θ₁' A₁ =>
      cases Θ₂ with
      | snoc Θ₂' A₂ =>
        cases hEq with
        | snoc hEq' hA =>
          have hPrev := ctxEquiv_substN_of_ctxEquiv hΔ hσ hEq'
          have hΘ₁' : TeleWF E (fun _ => True) Γ₁ Θ₁' := by
            have hgen : ∀ {m : Nat} (T : Ctx ζ ℓ a m) {T₂ : Ctx ζ ℓ a m},
                CtxEquiv E (Γ₁ ++ T) (Γ₂ ++ T₂) → TeleWF E (fun _ => True) Γ₁ T := by
              intro m T
              induction T with
              | nil => intro _ _; exact .nil
              | snoc T' B ih =>
                intro T₂ h
                cases T₂ with
                | nil => exact absurd (tele_le_end_rt T') (Nat.not_succ_le_self _)
                | snoc T₂' B₂ =>
                  cases h with
                  | snoc h' hB =>
                    obtain ⟨uB, huB⟩ := hB.left
                    exact .snoc (ih h') ⟨uB, trivial, huB⟩
            exact hgen Θ₁' hEq'
          have hlift := SubstWF.liftN hΘ₁' hσ
          exact .snoc hPrev (hA.substitution hlift)

/-- `CtxEquiv` of `Ctx.substN σ₁ k Θ` and `Ctx.substN σ₂ k Θ` for equal substitutions `σ₁ ≡ σ₂ ⊣ Γ₀`. -/
theorem ctxEquiv_substN_same {ζ : Sigs} {E : Env ζ} {ℓ a b : Nat}
    {Γ₀ : Ctx ζ ℓ 0 a} {Δ : Ctx ζ ℓ 0 b} {σ₁ σ₂ : Subst ζ ℓ a b}
    (hΓ₀ : TeleWF E (fun _ => True) .nil Γ₀) (hΔ : E[Δ] ⊢ ok)
    (hσ : E[Δ] ⊢ σ₁ ≡ σ₂ ⊣ Γ₀) :
    ∀ {k : Nat} {Θ : Ctx ζ ℓ a (a + k)},
      TeleWF E (fun _ => True) Γ₀ Θ →
      CtxEquiv E (Δ ++ Ctx.substN σ₁ k Θ) (Δ ++ Ctx.substN σ₂ k Θ)
  | 0, Θ, _ => by
    cases Θ with
    | nil => exact ctxEquiv_refl hΔ
    | snoc Θ' _ => exact absurd (tele_le_end_rt Θ') (Nat.not_succ_le_self _)
  | k + 1, Θ, hΘ => by
    cases Θ with
    | snoc Θ' A =>
      cases hΘ with
      | snoc hΘ' hA =>
        obtain ⟨uA, _, hATy⟩ := hA
        have hPrev := ctxEquiv_substN_same hΓ₀ hΔ hσ hΘ'
        have hClosed : TeleWF E (fun _ => True) .nil (Γ₀ ++ Θ') := by
          have h1 : TeleWF E (fun _ => True) ((Tele.nil : Ctx ζ ℓ 0 0) ++ Γ₀) Θ' := by
            rw [Tele.nil_append]; exact hΘ'
          exact hΓ₀.append h1
        have hlift : E[Δ ++ Ctx.substN σ₁ k Θ'] ⊢ σ₁.liftN k ≡ σ₂.liftN k ⊣ Γ₀ ++ Θ' :=
          SubstEqR.liftN hΘ' hσ
        have hEqA := hClosed.substitution_congr hlift hATy
        exact .snoc hPrev (.ofDefEq hEqA)

/-- General Π-congruence along `CtxEquiv` with convertible return types `R₁ ≡ R₂`. -/
theorem ctxEquiv_pi_congr {ζ : Sigs} {E : Env ζ} {ℓ a : Nat} :
    ∀ {b : Nat} {Γ₀ : Ctx ζ ℓ 0 a} {G₁ G₂ : Ctx ζ ℓ a b} {R₁ R₂ : Expr ζ ℓ b},
      CtxEquiv E (Γ₀ ++ G₁) (Γ₀ ++ G₂) →
      (E[Γ₀ ++ G₁] ⊢ ok) →
      (E[Γ₀ ++ G₁] ⊢ R₁ ≡ R₂ typ) →
      E[Γ₀] ⊢ G₁.pi R₁ ≡ G₂.pi R₂ typ := by
  intro b Γ₀ G₁
  induction G₁ with
  | nil =>
    intro G₂ R₁ R₂ _ _ hR
    cases G₂ with
    | nil => exact hR
    | snoc G₂' _ => exact absurd (tele_le_end_rt G₂') (Nat.not_succ_le_self _)
  | snoc G₁' A₁ ih =>
    intro G₂ R₁ R₂ hEq hwf hR
    cases G₂ with
    | nil => exact absurd (tele_le_end_rt G₁') (Nat.not_succ_le_self _)
    | snoc G₂' A₂ =>
      cases hEq with
      | snoc hEq' hA =>
        cases hwf with
        | snoc hwf' hA₁ =>
          obtain ⟨uA₁, hA₁ty⟩ := hA₁
          obtain ⟨uR₁, hR₁⟩ := hR.left
          have hF1 : E[Γ₀ ++ G₁'] ⊢ .forallE A₁ R₁ ≡ .forallE A₁ R₂ typ :=
            TypeEqR.forallE_cod hA₁ty hR
          have hF2 : E[Γ₀ ++ G₁'] ⊢ .forallE A₁ R₂ ≡ .forallE A₂ R₂ typ := by
            obtain ⟨uR₂, hR₂⟩ := hR.right
            exact TypeEq.forallE_dom hA hR₂
          exact ih hEq' hwf' (hF1.trans hF2)

/-- `Ctx.substN` composition: `Ctx.substN σ k (Ctx.substN τ k Θ) = Ctx.substN (fun v => (τ v).subst σ) k Θ`
(specialized for `σ` extending `τ` on the prefix). -/
theorem ctx_substN_comp {ζ : Sigs} {ℓ a b c : Nat}
    (τ : Subst ζ ℓ a b) (σ : Subst ζ ℓ b c) :
    ∀ {k : Nat} (Θ : Ctx ζ ℓ a (a + k)),
      Ctx.substN σ k (Ctx.substN τ k Θ) = Ctx.substN (fun v => (τ v).subst σ) k Θ
  | 0, Θ => by
    cases Θ with
    | nil => rfl
    | snoc Θ' _ => exact absurd (tele_le_end_rt Θ') (Nat.not_succ_le_self _)
  | k + 1, Θ => by
    cases Θ with
    | snoc Θ' A =>
      change (Ctx.substN σ k (Ctx.substN τ k Θ')).snoc
        ((A.subst (τ.liftN k)).subst (σ.liftN k)) =
        (Ctx.substN (fun v => (τ v).subst σ) k Θ').snoc
        (A.subst (Subst.liftN (fun v => (τ v).subst σ) k))
      rw [ctx_substN_comp τ σ Θ', Expr.subst_subst]
      congr 1; congr 1
      have hliftComp : ∀ (j : Nat), (τ.liftN j).comp (σ.liftN j) = (Subst.liftN (fun v => (τ v).subst σ) j) := by
        intro j
        induction j with
        | zero => rfl
        | succ j ih =>
          funext w
          cases w using Fin.lastCases with
          | last =>
            change ((τ.liftN j).lift (Fin.last _)).subst ((σ.liftN j).lift) =
              (Subst.liftN (fun v => (τ v).subst σ) j).lift (Fin.last _)
            simp [Subst.lift_last, Expr.subst]
          | cast u =>
            change ((τ.liftN j).lift u.castSucc).subst ((σ.liftN j).lift) =
              (Subst.liftN (fun v => (τ v).subst σ) j).lift u.castSucc
            simp only [Subst.lift_castSucc, Expr.wk_subst_lift]
            exact congrArg Expr.wk (congrFun ih u)
      exact hliftComp k

/-- Splitting `Ctx.substN` of an appended context when the prefix is substituted and suffix follows. -/
theorem ctx_substN_append_cast {ζ : Sigs} {ℓ a b k m : Nat}
    (σ : Subst ζ ℓ a b) (Δ₁ : Ctx ζ ℓ a (a + k)) (Δ₂ : Ctx ζ ℓ (a + k) (a + k + m)) :
    Ctx.substN σ (k + m) ((Δ₁ ++ Δ₂).castEnd (Nat.add_assoc a k m)) =
      (Ctx.substN σ k Δ₁ ++ Ctx.substN (σ.liftN k) m Δ₂).castEnd (Nat.add_assoc b k m) := by
  induction Δ₂ using Tele.addInduction with
  | nil => rfl
  | snoc m Δ₂' A ih =>
    have hcastSnoc : ∀ {p q : Nat} (hpq : p = q) (G : Ctx ζ ℓ b p) (B : Expr ζ ℓ p),
        (G.castEnd hpq).snoc (B.rename (Fin.cast hpq)) = (G.snoc B).castEnd (congrArg (· + 1) hpq) := by
      intro p q hpq G B; subst hpq
      rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    have hcastSnocA : ∀ {p q : Nat} (hpq : p = q) (G : Ctx ζ ℓ a p) (B : Expr ζ ℓ p),
        (G.snoc B).castEnd (congrArg (· + 1) hpq) = (G.castEnd hpq).snoc (B.rename (Fin.cast hpq)) := by
      intro p q hpq G B; subst hpq
      rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    change Ctx.substN σ (k + m + 1) (((Δ₁ ++ Δ₂').snoc A).castEnd (congrArg (· + 1) (Nat.add_assoc a k m))) = _
    rw [hcastSnocA (Nat.add_assoc a k m)]
    change (Ctx.substN σ (k + m) ((Δ₁ ++ Δ₂').castEnd (Nat.add_assoc a k m))).snoc _ =
      ((Ctx.substN σ k Δ₁ ++ Ctx.substN (σ.liftN k) m Δ₂').snoc _).castEnd (congrArg (· + 1) (Nat.add_assoc b k m))
    rw [ih, ← hcastSnoc (Nat.add_assoc b k m)]
    congr 1
    rw [Expr.rename_subst, Expr.subst_rename]
    congr 1
    have hliftAdd : ∀ (j : Nat) (v : Var (a + k + j)),
        σ.liftN (k + j) (v.cast (Nat.add_assoc a k j)) =
          ((σ.liftN k).liftN j v).rename (Fin.cast (Nat.add_assoc b k j)) := by
      intro j
      induction j with
      | zero =>
        intro v
        rw [show Fin.cast (Nat.add_assoc b k 0) = Ren.id from rfl, Expr.rename_id]; rfl
      | succ j ihj =>
        intro v
        cases v using Fin.lastCases with
        | last =>
          have hL1 : (Fin.last (a + k + j)).cast (Nat.add_assoc a k (j + 1)) = Fin.last (a + (k + j)) :=
            Fin.ext (by simp; omega)
          change (σ.liftN (k + j)).lift ((Fin.last (a + k + j)).cast _) =
            (((σ.liftN k).liftN j).lift (Fin.last (a + k + j))).rename _
          rw [hL1, Subst.lift_last, Subst.lift_last]
          exact congrArg Expr.var (Fin.ext (by simp; omega))
        | cast u =>
          have hC1 : u.castSucc.cast (Nat.add_assoc a k (j + 1)) = (u.cast (Nat.add_assoc a k j)).castSucc :=
            Fin.ext (by simp)
          change (σ.liftN (k + j)).lift (u.castSucc.cast _) =
            (((σ.liftN k).liftN j).lift u.castSucc).rename _
          rw [hC1, Subst.lift_castSucc, Subst.lift_castSucc, ihj u]
          simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
          congr 1; funext w; ext
          have hw : w.val < b + (k + j) := by omega
          simp [Ren.comp, Ren.wkFrom, hw]
    funext v
    exact hliftAdd m v

/-- Hit case of **S2**: when `e` is a container hit replaced by `privApp ... a tail`,
`restoreMap (x'.subst Ξ_exp.letSubst) ≡ x.subst Ξ_pub.letSubst` in `fe.pubEnv[Ξ_pub.toCtx]`. -/
theorem replaceBody_hit_restore_defeq {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {cb m : Nat}
    {Ξ_exp : LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + cb) m}
    {Ξ_pub : LocalTele (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + cb) m}
    {e : DExpr SessionHead} {hd : SessionHead} {ls : List RawUniv} {args : List (DExpr SessionHead)}
    {ci : ContainerAt SessionHead Name} {absDs : List (DExpr SessionHead)}
    {a : Fin syn.registry.length}
    {x' : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + cb)}
    {x : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + cb)}
    {T_exp : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length m}
    {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m}
    (hspine : e.spine = (.const hd ls, args))
    (hcont : syn.containerFn hd = some ci)
    (hlenArgs : ci.nparams ≤ args.length)
    (habs : (args.take ci.nparams).mapM (DExpr.abstractParam b.params cb 0) = some absDs)
    (hkey : (syn.registry[a]).key = ⟨ci.occ, ci.sortIdx, ls, absDs⟩)
    (hΓe : bev.fe.expEnv[Ξ_exp.toCtx] ⊢ ok)
    (hΓp : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ ok)
    (hctx : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev Ξ_exp.toCtx) Ξ_pub.toCtx)
    (hsub : SubstEquiv bev.fe.pubEnv Ξ_pub.toCtx
      (fun v => restoreMap P b syn bev (Ξ_exp.letSubst v)) Ξ_pub.letSubst)
    (hnp_le : bev.fe.np ≤ m)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ_pub.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp b.types.length)
    (hrdE : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup Ξ_exp (fun _ => none)
      (dexprToTerm bev.priv (privApp SessionHead.priv b.params (syn.universes.map .param) cb a.val (args.drop ci.nparams))) x')
    (hrdP : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup Ξ_pub (fun _ => none) (dexprToTerm bev.priv e) x)
    (htyE : bev.fe.expEnv[Ξ_exp.toCtx] ⊢ x'.subst Ξ_exp.letSubst : T_exp)
    (htyP : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ x.subst Ξ_pub.letSubst : T_pub) :
    bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
      restoreMap P b syn bev (x'.subst Ξ_exp.letSubst) ≡ x.subst Ξ_pub.letSubst : T_pub := by
  let p := b.types.length
  let r := syn.registry.length
  let ℓ₀ := syn.universes.length
  let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
  let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
  let prePub := famAxPrefix P.ζ ℓ₀ p
  let prePubEnv := axEnvPrefix P.E (fun s : Fin p => bev.fe.A (Fin.castAdd r s)) p (Nat.le_refl p)
  have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  let ent := bev.entry a
  -- 1. Identify `hd = .name ci.occ` and container row facts from `ContainerCatalogueT` and `EntryReadsT`.
  have hhd_name : hd = .name ci.occ := by
    cases hd with
    | priv _ => simp [BlockSyn.containerFn] at hcont
    | name nm =>
      simp only [BlockSyn.containerFn, Option.map_eq_some_iff] at hcont
      obtain ⟨⟨n', ci'⟩, hfind, rfl⟩ := hcont
      have hmem := List.mem_of_find?_eq_some hfind
      have hbeq : (fun x : Name × ContainerAt SessionHead Name => x.1 == nm) (n', ci') = true :=
        (List.find?_eq_some_iff_append.mp hfind).1
      have hnm : n' = nm := beq_iff_eq.mp hbeq
      have hcat := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (n', ci') hmem
      exact congrArg SessionHead.name (hnm.symm.trans hcat.1.symm)
  subst hhd_name
  -- 2. Unfold `hrdE` along `privApp` spine: `x' = F (p + a) Level.param` applied to `pVars ++ tailE`.
  unfold privApp at hrdE
  obtain ⟨xhE, xargsE, rfl, hhdRdE, hargsRdE⟩ := reads_foldl_app bev.priv _ _ x' hrdE
  cases hhdRdE with
  | const hlsE hheadE =>
    rename_i lsE_val tE_val
    have hlsE_eq : lsE_val = (List.finRange ℓ₀).map Level.param :=
      ULevel.Denotes.list_det bev.universes_nodup hlsE (ulevel_denotes_params syn.universes)
    have hcoordE := axRoles_coord_fam P.ρ bev.fe.A (expNamesFn b syn bev.priv)
      (expNamesFn_inj bev.primNames_nodup bev.priv_inj (fun a' => (bev.priv_fresh a').2))
      (fun j => by
        cases j using Fin.addCases with
        | left s' =>
          simp only [expNamesFn, Fin.append_left]
          exact coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s'))
        | right a' =>
          simp only [expNamesFn, Fin.append_right]
          exact coord_none_of_not_mem_rows P (bev.priv_fresh a'.val).1)
      (p + r) (Nat.le_refl (p + r)) (Fin.natAdd p a) (Fin.natAdd p a).isLt
    have hexpN : expNamesFn b syn bev.priv (Fin.natAdd p a) = bev.priv a.val := by
      dsimp only [expNamesFn, p, r]; exact Fin.append_right _ _ a
    rw [hexpN] at hcoordE
    have hheadE_val : tE_val = Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param := by
      rw [hlsE_eq] at hheadE
      dsimp only [expAxRoles, p, r, ℓ₀] at hheadE hcoordE
      simp only [SessionHead.close, Roles.head, Bind.bind, hcoordE, Option.bind_some, Roles.denote,
        listToFinFun_finRange_param, Option.map_some, Option.some.injEq] at hheadE
      exact hheadE.symm
    subst hheadE_val
    -- 3. Unfold `hrdP` along `e = args.foldl .app (.const (.name ci.occ) ls)`.
    have heFold : args.foldl .app (.const (.name ci.occ) ls) = e := by
      have h1 := dexpr_spine_eq_foldl e; rw [hspine] at h1; exact h1
    rw [← heFold] at hrdP
    obtain ⟨xhP, xargsP, rfl, hhdRdP, hargsRdP⟩ := reads_foldl_app bev.priv args (.const (.name ci.occ) ls) x hrdP
    cases hhdRdP with
    | const hlsP hheadP =>
      rename_i lsP tP
      -- Identify `xhP = (indHeadSpec fe.pubEnv (ent.η.map prePub) ent.sort ent.us).term.wkClosed` via `EntryReadsT`!
      have hentRd := bev.reads.2.2.2.2.2.1 a
      obtain ⟨hcoordEnt, ⟨husLen, husDen⟩, ⟨hargsLen, hargsEntRd⟩⟩ := hentRd
      simp only [hkey] at hcoordEnt husLen husDen hargsLen hargsEntRd
      have husLen' : (ls.map ULevel.ofRaw).length = ent.J.nlevels := husLen
      have hlsP_eq : lsP = (List.finRange ent.J.nlevels).map ent.us := by
        have hfa : List.Forall₂ (ULevel.Denotes syn.universes) (ls.map ULevel.ofRaw)
            ((List.finRange ent.J.nlevels).map ent.us) := by
          have haux : ∀ (k : Nat) (hk : k ≤ ent.J.nlevels),
              List.Forall₂ (ULevel.Denotes syn.universes)
                ((ls.map ULevel.ofRaw).take k)
                (((List.finRange ent.J.nlevels).take k).map ent.us) := by
            intro k; induction k with
            | zero => intro _; simp
            | succ k ih =>
              intro hk
              have hlt : k < ent.J.nlevels := hk
              have hlt' : k < (ls.map ULevel.ofRaw).length := by omega
              rw [List.take_succ_eq_append_getElem hlt',
                List.take_succ_eq_append_getElem (by simp [hlt])]
              simp only [List.map_append, List.map_cons, List.map_nil, List.getElem_finRange]
              exact list_forall2_append (ih (Nat.le_of_succ_le hk)) (.cons (husDen ⟨k, hlt⟩) .nil)
          have hfull := haux ent.J.nlevels (Nat.le_refl _)
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by simp)] at hfull
          exact hfull
        exact ULevel.Denotes.list_det bev.universes_nodup hlsP hfa
      have hcoordPubEnt : ρpub.coord ci.occ = some (.ind (ent.η.map prePub) ent.sort) := by
        have hextPub := axRoles_extends P.ρ (fun s' : Fin p => bev.fe.A (Fin.castAdd r s'))
          (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
          (fun s' => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s')))
          p (Nat.le_refl p)
        have h1 := hextPub.coord_mono ci.occ (.ind ent.η ent.sort) hcoordEnt
        change ρpub.coord ci.occ = some (RoleCoord.map prePubEnv.sigs (.ind ent.η ent.sort)) at h1
        simpa [RoleCoord.map, hprePubSigs] using h1
      have hheadP_val : tP = (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).term := by
        rw [hlsP_eq] at hheadP
        have hltf : listToFinFun ((List.finRange ent.J.nlevels).map ent.us) ent.J.nlevels = some ent.us := by
          unfold listToFinFun
          rw [dite_eq_left (by simp)]
          congr 1; funext j; simp
        change ρpub.head ci.occ _ = some tP at hheadP
        simp only [Roles.head, Bind.bind, hcoordPubEnt, Option.bind_some, Roles.denote, hltf,
          Option.map_some, Option.some.injEq] at hheadP
        exact hheadP.symm
      subst hheadP_val
      -- 4. Compare lengths: `ci.nparams = ent.J.nparams` and `tail.length ≤ ent.J.nindices ent.sort = bev.fe.nidx (p + a)`.
      have hci_nparams : ci.nparams = ent.J.nparams := by
        have h1 : absDs.length = (args.take ci.nparams).length :=
          (List.mapM_eq_some_iff_forall₂.mp habs).length_eq.symm
        have h2 : (args.take ci.nparams).length = ci.nparams := by
          rw [List.length_take]; omega
        have h3 : (absDs.map OpenTerm.ofDExpr).length = ent.J.nparams := hargsLen
        simp only [List.length_map] at h3
        omega
      let tail := args.drop ci.nparams
      have htail_len : tail.length = args.length - ci.nparams := List.length_drop
      have htailLen : (List.ofFn (fun j : Fin b.params => DExpr.bound (cb + (b.params - 1 - j.val))) ++ tail).length =
          bev.fe.np + tail.length := by
        simp [tail, bev.np_eq]
      -- Extract `pVars` and `tailE` from `xargsE`, and `paramP` and `tailP` from `xargsP`.
      let tailE : Fin tail.length → Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (bev.fe.np + cb) :=
        fun i => xargsE ⟨b.params + i.val, by have := i.isLt; simp [tail] at this ⊢; omega⟩
      let tailP : Fin tail.length → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ (bev.fe.np + cb) :=
        fun i => xargsP ⟨ci.nparams + i.val, by have := i.isLt; omega⟩
      let paramP : Fin ent.J.nparams → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ (bev.fe.np + cb) :=
        fun q => xargsP ⟨q.val, by omega⟩
      -- Show `xargsE q` (for `q < b.params`) is `.var q`!
      have hpE_var : ∀ q : Fin bev.fe.np,
          xargsE ⟨q.val, by have := q.isLt; have := bev.np_eq; simp; omega⟩ = .var ⟨q.val, by omega⟩ := by
        intro q
        have hqLt : q.val < b.params := by have := q.isLt; have := bev.np_eq; omega
        have hqRd := hargsRdE ⟨q.val, by simp; omega⟩
        rw [Fin.getElem_fin] at hqRd
        have hget : (List.ofFn (fun j : Fin b.params => DExpr.bound (cb + (b.params - 1 - j.val))) ++ List.drop ci.nparams args)[q.val]'(by simp; omega) =
            .bound (cb + (b.params - 1 - q.val)) := by
          rw [List.getElem_append_left (by simp; omega), List.getElem_ofFn]
        rw [hget] at hqRd
        generalize hx : xargsE ⟨q.val, by simp; omega⟩ = xq at hqRd
        cases hqRd with
        | bound hlt =>
          have hfin : (⟨bev.fe.np + cb - 1 - (cb + (b.params - 1 - q.val)), by omega⟩ : Var (bev.fe.np + cb)) =
              ⟨q.val, by omega⟩ := Fin.ext (by have := bev.np_eq; have := q.isLt; dsimp only; omega)
          exact congrArg Expr.var hfin
      -- Rewrite `x'.subst Ξ_exp.letSubst` and `x.subst Ξ_pub.letSubst` using `Fin.append`!
      have hx'Eq : ((Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps xargsE).subst Ξ_exp.letSubst =
          (Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps
            (Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
              (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst)) := by
        rw [Expr.subst_apps, Expr.wkClosed_subst]
        have happsCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
            (f : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ m) (xs : Fin k₁ → Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ m),
            f.apps xs = f.apps (fun j : Fin k₂ => xs (j.cast hk.symm)) := by
          intro k₁ k₂ hk f xs; subst hk; rfl
        rw [happsCast htailLen]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q =>
          rw [Fin.append_left]
          have h1 : xargsE ((Fin.castAdd tail.length q).cast htailLen.symm) = .var ⟨q.val, by omega⟩ :=
            hpE_var q
          rw [h1]; rfl
        | right i =>
          rw [Fin.append_right]
          have h1 : ((Fin.natAdd bev.fe.np i).cast htailLen.symm) =
              ⟨b.params + i.val, by have := i.isLt; simp [tail] at this ⊢; omega⟩ := Fin.ext (by simp [bev.np_eq])
          rw [h1]
      have hargsLenEq : args.length = ent.J.nparams + tail.length := by
        simp [tail, hci_nparams]; omega
      have hxEq : ((indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).term.wkClosed.apps xargsP).subst Ξ_pub.letSubst =
          (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).term.wkClosed.apps
            (Fin.append (fun q : Fin ent.J.nparams => (paramP q).subst Ξ_pub.letSubst)
              (fun i : Fin tail.length => (tailP i).subst Ξ_pub.letSubst)) := by
        rw [Expr.subst_apps, Expr.wkClosed_subst]
        have happsCast : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
            (f : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ m) (xs : Fin k₁ → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ m),
            f.apps xs = f.apps (fun j : Fin k₂ => xs (j.cast hk.symm)) := by
          intro k₁ k₂ hk f xs; subst hk; rfl
        rw [happsCast hargsLenEq]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q =>
          rw [Fin.append_left]
          have h1 : (Fin.castAdd tail.length q).cast hargsLenEq.symm = ⟨q.val, by omega⟩ := Fin.ext rfl
          rw [h1]
        | right i =>
          rw [Fin.append_right]
          have h1 : (Fin.natAdd ent.J.nparams i).cast hargsLenEq.symm = ⟨ci.nparams + i.val, by have := i.isLt; omega⟩ :=
            Fin.ext (by simp [hci_nparams])
          rw [h1]
      -- 5. Bound `tail.length ≤ bev.fe.nidx (Fin.natAdd p a)` from `htyE` in `fe.teleEnv`!
      have htyE_tele : bev.fe.teleEnv[Ξ_exp.toCtx] ⊢
          (Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps
            (Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
              (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst)) : T_exp := by
        rw [← hx'Eq]; exact bev.fe.exp_to_tele htyE
      have hEnvTele : EnvWF bev.fe.teleEnv := bev.fe.teleEnv_envWF P.wf
      have hΓeTele : bev.fe.teleEnv[Ξ_exp.toCtx] ⊢ ok := bev.fe.exp_to_tele_ctxWF hΓe
      have htailLe : tail.length ≤ bev.fe.nidx (Fin.natAdd p a) := by
        by_contra hgt
        have hlt : bev.fe.nidx (Fin.natAdd p a) < tail.length := Nat.lt_of_not_le hgt
        let fullArgs : Fin (bev.fe.np + bev.fe.nidx (Fin.natAdd p a)) →
            Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ m :=
          fun v => Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
            (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst) ⟨v.val, by omega⟩
        have hdown : ∀ (d k : Nat) (hd : k + d = bev.fe.np + tail.length),
            ∃ Tk, bev.fe.teleEnv[Ξ_exp.toCtx] ⊢
              (Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps
                (fun v : Fin k => Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
                  (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst) ⟨v.val, by omega⟩) : Tk := by
          intro d
          induction d with
          | zero =>
            intro k hd
            have hkEq : k = bev.fe.np + tail.length := by omega
            subst hkEq
            exact ⟨T_exp, htyE_tele⟩
          | succ d ihd =>
            intro k hd
            obtain ⟨T1, hT1⟩ := ihd (k + 1) (by omega)
            have hsnoc :
                (Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps
                  (fun v : Fin (k + 1) => Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
                    (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst) ⟨v.val, by omega⟩) =
                Expr.app
                  ((Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps
                    (fun v : Fin k => Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
                      (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst) ⟨v.val, by omega⟩))
                  (Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
                    (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst) ⟨k, by omega⟩) := by
              simp [Expr.apps, Fin.foldl_succ_last]
            rw [hsnoc] at hT1
            obtain ⟨Af, Bf, hfTy, _, _⟩ := Defeq.app_inv hT1
            exact ⟨.forallE Af Bf, hfTy⟩
        obtain ⟨Tover, hTover⟩ := hdown (bev.fe.np + tail.length - (bev.fe.np + bev.fe.nidx (Fin.natAdd p a) + 1))
          (bev.fe.np + bev.fe.nidx (Fin.natAdd p a) + 1) (by omega)
        have hsnoc :
            (Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps
              (fun v : Fin (bev.fe.np + bev.fe.nidx (Fin.natAdd p a) + 1) =>
                Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
                  (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst) ⟨v.val, by omega⟩) =
            Expr.app
              ((Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps fullArgs)
              (Fin.append (fun q : Fin bev.fe.np => Ξ_exp.letSubst ⟨q.val, by omega⟩)
                (fun i : Fin tail.length => (tailE i).subst Ξ_exp.letSubst)
                ⟨bev.fe.np + bev.fe.nidx (Fin.natAdd p a), by omega⟩) := by
          simp [Expr.apps, Fin.foldl_succ_last, fullArgs]
        rw [hsnoc] at hTover
        obtain ⟨Af, Bf, hfTy, _, _⟩ := Defeq.app_inv hTover
        -- `fullArgs` saturates `F (p + a)`, so its type is `.sort bev.fe.level`!
        have hFty : bev.fe.teleEnv[Ξ_exp.toCtx] ⊢
            (Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed :
            (((bev.fe.params ++ bev.fe.indices (Fin.natAdd p a)).map (famAxPrefix P.ζ ℓ₀ (p + r))).pi
              (.sort bev.fe.level)).wkClosed := by
          have hct := axEnvAux_get_fam P.E bev.fe.teleTypes (p + r) (Nat.le_refl (p + r)) (Fin.natAdd p a)
          have hAt : P.E[.nil] ⊢ bev.fe.teleTypes (Fin.natAdd p a) : .sort (bev.fe.uA (Fin.natAdd p a)) :=
            (bev.fe.A_conv (Fin.natAdd p a)).right
          have hAtMap : bev.fe.teleEnv[.nil] ⊢
              (bev.fe.teleTypes (Fin.natAdd p a)).map (famAxPrefix P.ζ ℓ₀ (p + r)) :
              .sort (bev.fe.uA (Fin.natAdd p a)) := by
            have hm := Defeq.map (axEnvPrefix P.E bev.fe.teleTypes (p + r) (Nat.le_refl (p + r))) hAt
            rwa [axEnvPrefix_sigs] at hm
          have hAtWk : bev.fe.teleEnv[Ξ_exp.toCtx] ⊢
              ((bev.fe.teleTypes (Fin.natAdd p a)).map (famAxPrefix P.ζ ℓ₀ (p + r))).wkClosed :
              .sort (bev.fe.uA (Fin.natAdd p a)) := by
            simpa [Expr.wkClosed] using Defeq.wkClosed (Γ := Ξ_exp.toCtx) hAtMap
          have hc : bev.fe.teleEnv[Ξ_exp.toCtx] ⊢
              .const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param :
              Expr.wkClosed ((bev.fe.teleEnv.get (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a))).constType{Level.param}) :=
            Defeq.constDF (by rw [hct, Expr.instL_param]; exact hAtWk)
          rw [hct, Expr.instL_param, FormerEv.teleTypes, Ctx.map_pi] at hc
          simpa [Expr.wkClosed, Expr.map, Fin.natAdd, ℓ₀] using hc
        have ⟨_, hsort_eq⟩ := apps_substWF hEnvTele hΓeTele
          ((bev.fe.params ++ bev.fe.indices (Fin.natAdd p a)).map (famAxPrefix P.ζ ℓ₀ (p + r)))
          (.sort bev.fe.level) fullArgs hFty hfTy
        exact typeEq_sort_ne_forallE hEnvTele hΓeTele hsort_eq.symm
      -- 6. Split `fe.params ++ fe.indices (p + a)` at `fe.np + tail.length`, and `B_pub.argTele` at `ent.J.nparams + tail.length`!
      let rem := bev.fe.nidx (Fin.natAdd p a) - tail.length
      have hremEq : bev.fe.np + tail.length + rem = bev.fe.np + bev.fe.nidx (Fin.natAdd p a) := by omega
      have hremEqC : ent.J.nparams + tail.length + rem = ent.J.nparams + ent.J.nindices ent.sort := by
        have := ent.nidx_eq; dsimp only [p, rem] at *; omega
      obtain ⟨Δ₁, Δ₂, hΔsplit⟩ := ctx_split_add0 (k := bev.fe.np + tail.length) (m := rem)
        (((bev.fe.params ++ bev.fe.indices (Fin.natAdd p a)).map prePub).castEnd hremEq.symm)
      let B_pub := (bev.fe.pubEnv.get (ent.η.map prePub)).block
      obtain ⟨BΔ₁, BΔ₂, hBΔsplit⟩ := ctx_split_add0 (k := ent.J.nparams + tail.length) (m := rem)
        (((B_pub.argTele ent.sort){ent.us}).castEnd hremEqC.symm)
      -- 7. Compare `paramP q` with `(ent.d q).subst paramVars` via `reads_lift_dexpr` + `reads_unique_defeq_gen`!
      have hΓpParams : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := by
        have htele := bev.fe.params_wf.map prePubEnv
        simpa [FormerEv.paramsUp, hprePubSigs] using htele.appendCtxWF .nil
      have hparamP_eq : ∀ q : Fin ent.J.nparams,
          bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
            (ent.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩) ≡
            (paramP q).subst Ξ_pub.letSubst :
            B_pub.paramType ent.us (fun q' => (ent.d q').subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩)) q := by
        -- First show `args[q] = DExpr.lift cb 0 absDs[q]` reads as `(ent.d q).rename (Fin.castAdd cb)` at `Ξ_pub`!
        have hsubP : LocalTeleSubst bev.fe.pubEnv (LocalTele.ofCtx (bev.fe.paramsUp p)) Ξ_pub
            (fun v : Fin bev.fe.np => .var (Ren.liftN (Fin.castAdd cb) 0 v))
            (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩) := by
          refine ⟨?_, ?_⟩
          · rw [localTele_ofCtx_toCtx]; exact hparamWF
          · intro v
            rw [localTele_ofCtx_letSubst]
            change Expr.subst (fun v => Expr.var ⟨v.val, by omega⟩) (Expr.var v) =
              Expr.subst Ξ_pub.letSubst (Expr.var (Fin.castAdd cb v))
            simp only [Expr.subst]
            exact (hparamVar v).symm
        have hliftRd : ∀ q : Fin ent.J.nparams,
            Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup Ξ_pub (fun _ => none)
              (dexprToTerm bev.priv (args[q.val]'(by omega)))
              ((ent.d q).rename (Fin.castAdd cb)) := fun q => by
          have habsLen : absDs.length = ent.J.nparams := by
            have h3 := hargsLen; simp only [List.length_map] at h3; exact h3
          have hliftEq : args[q.val]'(by omega) =
              DExpr.lift cb 0 (absDs[q.val]'(by omega)) := by
            have hfa := List.mapM_eq_some_iff_forall₂.mp habs
            have hq_take : q.val < (args.take ci.nparams).length := by rw [List.length_take]; omega
            have hq_abs : q.val < absDs.length := by omega
            have hrel := List.forall₂_iff_get.mp hfa |>.2 q.val hq_take hq_abs
            simp only [List.get_eq_getElem, List.getElem_take] at hrel
            exact dexpr_abstractParam_eq_lift b.params cb 0 hrel
          rw [hliftEq]
          have hdRd0 := (hargsEntRd q).1
          have hdRd1 : Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
              (LocalTele.ofCtx (bev.fe.paramsUp p)) (fun _ => none)
              (dexprToTerm bev.priv (absDs[q.val]'(by omega))) (ent.d q) := by
            simpa [dexprToTerm, List.getElem_map] using hdRd0
          have h1 := reads_lift_dexpr hEnvPub bev.priv (a := bev.fe.np) (depth := cb) (inner := 0)
            (by rw [localTele_ofCtx_toCtx]; exact hΓpParams) hsubP hdRd1
            (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact entryEv_d_typed P b syn bev a q)
          exact h1
        intro q
        have htyD : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
            (ent.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩) :
            B_pub.paramType ent.us (fun q' => (ent.d q').subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩)) q := by
          have h := (entryEv_d_typed P b syn bev a q).substitution hparamWF
          rwa [Inductive.paramType_subst] at h
        have hrenSub : ((ent.d q).rename (Fin.castAdd cb)).subst Ξ_pub.letSubst =
            (ent.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩) := by
          rw [Expr.rename_subst]
          congr 1; funext v; exact hparamVar v
        have hco := reads_unique_defeq_gen hEnvPub hΓp (ctxEquiv_refl hΓp) (ctxEquiv_refl hΓp)
          (fun _ => .inl rfl) (fun _ => .inl rfl) (fun _ => .inl rfl)
          (fun _ _ _ h1 => by cases h1) (hliftRd q) (hargsRdP ⟨q.val, by omega⟩) (by rwa [hrenSub])
        rwa [hrenSub] at hco
      -- 8. Get `SubstWF` for `x'`'s arguments into `Δ₁` (in `fe.pubEnv`) and `x`'s arguments into `BΔ₁`!
      let pRest : Fin bev.fe.np → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ m :=
        fun q => restoreMap P b syn bev (Ξ_exp.letSubst ⟨q.val, by omega⟩)
      let tailRest : Fin tail.length → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ m :=
        fun i => restoreMap P b syn bev ((tailE i).subst Ξ_exp.letSubst)
      have hRestEq : restoreMap P b syn bev
          (((Expr.const (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed.apps xargsE).subst Ξ_exp.letSubst) =
          (restoreTerm P b syn bev (Fin.natAdd p a) Level.param).wkClosed.apps (Fin.append pRest tailRest) := by
        rw [hx'Eq, restoreMap, axMap_apps]
        have hconstRest : axMap prePub (restoreTerm P b syn bev)
            ((Expr.const (n := 0) (famAxHeadOf P.ζ ℓ₀ (p + r) (Fin.natAdd p a)) Level.param).wkClosed (n := m)) =
            (restoreTerm P b syn bev (Fin.natAdd p a) Level.param).wkClosed (n := m) := by
          rw [Expr.wkClosed_eq_rename, ← axMap_rename]
          change Expr.rename Fin.elim0
              (axMap prePub (restoreTerm P b syn bev)
                (Expr.const (n := 0) (famAxHeadOf P.ζ syn.universes.length (b.types.length + syn.registry.length) (Fin.natAdd p a)) Level.param)) =
            (restoreTerm P b syn bev (Fin.natAdd p a) Level.param).wkClosed (n := m)
          rw [axMap_const_fam, Expr.wkClosed_eq_rename, Expr.wkClosed_eq_rename, Expr.rename_rename]
          exact congrArg (Expr.rename · _) (funext fun v => v.elim0)
        rw [hconstRest]
        congr 1; funext v
        cases v using Fin.addCases with
        | left q => rw [Fin.append_left, Fin.append_left]; rfl
        | right i => rw [Fin.append_right, Fin.append_right]; rfl
      -- Compare `pRest q ≡ .var q`!
      have hpRest_eq : ∀ q : Fin bev.fe.np,
          bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ pRest q ≡ .var ⟨q.val, by omega⟩ :
            ((bev.fe.paramsUp p).get q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩) := fun q => by
        have hvar := hparamWF q
        rcases hsub ⟨q.val, by omega⟩ with heq | ⟨Tv, hdv⟩
        · have h1 : pRest q = .var ⟨q.val, by omega⟩ := heq.trans (hparamVar q)
          rwa [h1]
        · rw [hparamVar q] at hdv
          have htyEq := Defeq.uniqTy hEnvPub hΓp hdv.right hvar
          exact htyEq.conv hdv
      -- Extract `SubstWF` of `Fin.append pRest tailRest` into `Δ₁`!
      have htyRest : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
          (restoreTerm P b syn bev (Fin.natAdd p a) Level.param).wkClosed.apps (Fin.append pRest tailRest) :
          restoreMap P b syn bev T_exp := by
        rw [← hRestEq]
        exact ctxEquiv_toRight hctx (restoreMap_defeq P b syn bev hlay htyE)
      have hTeleΔ : TeleWF bev.fe.pubEnv (fun _ => True) .nil (Δ₁ ++ Δ₂) := by
        rw [← hΔsplit]
        have h0 := (bev.fe.params_wf.append (by simpa using bev.fe.indices_wf (Fin.natAdd p a))).map prePubEnv
        have h1 : TeleWF bev.fe.pubEnv (fun _ => True) .nil
            ((bev.fe.params ++ bev.fe.indices (Fin.natAdd p a)).map prePub) := by
          simpa [hprePubSigs] using h0
        have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁),
            TeleWF bev.fe.pubEnv (fun _ => True) .nil G →
            TeleWF bev.fe.pubEnv (fun _ => True) .nil (G.castEnd hn) := by
          intro n₁ n₂ hn G hG; subst hn; exact hG
        exact hcast hremEq.symm _ h1
      have ⟨hΔ₁_wf, hΔ₂_wf⟩ := teleWF_append_inv0 hTeleΔ
      have hRestTermTy : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
          (restoreTerm P b syn bev (Fin.natAdd p a) Level.param).wkClosed :
          ((Δ₁ ++ Δ₂).pi (.sort bev.fe.level)).wkClosed := by
        have h1 := (restoreAxInst P b syn bev hlay).term_typed (Fin.natAdd p a) (Level.param (ℓ := ℓ₀))
        have hpi : ((bev.fe.teleTypes (Fin.natAdd p a)).map prePubEnv.sigs){Level.param (ℓ := ℓ₀)} =
            (Δ₁ ++ Δ₂).pi (.sort bev.fe.level) := by
          rw [← hΔsplit]
          have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
              (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁) (u : Level ℓ₀),
              Ctx.pi (.sort u) (G.castEnd hn) = G.pi (.sort u) := by
            intro n₁ n₂ hn G u; subst hn; rfl
          rw [hcastPi hremEq.symm]
          simp only [FormerEv.teleTypes, hprePubSigs, Expr.instL_param]
          rw [Ctx.map_pi]; rfl
        rw [hpi] at h1
        exact h1.wkClosed
      rw [tele_append_pi] at hRestTermTy
      have hSubRest : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ Fin.append pRest tailRest ⊣ Δ₁ :=
        (apps_substWF hEnvPub hΓp Δ₁ (Δ₂.pi (.sort bev.fe.level)) (Fin.append pRest tailRest) hRestTermTy htyRest).1
      -- Similarly for `x` into `BΔ₁`!
      have hTeleBΔ : TeleWF bev.fe.pubEnv (fun _ => True) .nil (BΔ₁ ++ BΔ₂) := by
        rw [← hBΔsplit]
        have hB := hEnvPub.inductiveWF (ent.η.map prePub)
        have h1 : TeleWF bev.fe.pubEnv (fun _ => True) .nil ((B_pub.argTele ent.sort){ent.us}) := by
          have hp0 := hB.params.instLevel (Q := fun _ => True) ent.us fun _ => trivial
          have hi0 := hB.indices ent.sort |>.instLevel (Q := fun _ => True) ent.us fun _ => trivial
          have hi1 : TeleWF bev.fe.pubEnv (fun _ => True)
              ((Tele.nil : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0 0) ++ B_pub.params{ent.us})
              ((B_pub.indices ent.sort){ent.us}) := by
            rw [Tele.nil_append]; exact hi0
          have h2 := hp0.append hi1
          rw [Inductive.argTele, Ctx.instL_append]; exact h2
        have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁),
            TeleWF bev.fe.pubEnv (fun _ => True) .nil G →
            TeleWF bev.fe.pubEnv (fun _ => True) .nil (G.castEnd hn) := by
          intro n₁ n₂ hn G hG; subst hn; exact hG
        exact hcast hremEqC.symm _ h1
      have ⟨hBΔ₁_wf, hBΔ₂_wf⟩ := teleWF_append_inv0 hTeleBΔ
      have hIndTermTy : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
          (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).term.wkClosed :
          (BΔ₁.pi (BΔ₂.pi (.sort (B_pub.level{ent.us})))).wkClosed := by
        have ⟨hHt, hHb⟩ := indHeadSpec_wf (η := ent.η.map prePub) (s := ent.sort) (ls := ent.us) hEnvPub
        have h1 := (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).term_hasType (Γ := Ξ_pub.toCtx) hHt hHb
        have hpi : (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).type =
            BΔ₁.pi (BΔ₂.pi (.sort (B_pub.level{ent.us}))) := by
          rw [← tele_append_pi, ← hBΔsplit]
          have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
              (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁) (u : Level ℓ₀),
              Ctx.pi (.sort u) (G.castEnd hn) = G.pi (.sort u) := by
            intro n₁ n₂ hn G u; subst hn; rfl
          rw [hcastPi hremEqC.symm]; rfl
        rwa [hpi] at h1
      rw [hxEq] at htyP
      have hSubPub : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
          Fin.append (fun q : Fin ent.J.nparams => (paramP q).subst Ξ_pub.letSubst)
            (fun i : Fin tail.length => (tailP i).subst Ξ_pub.letSubst) ⊣ BΔ₁ :=
        (apps_substWF hEnvPub hΓp BΔ₁ (BΔ₂.pi (.sort (B_pub.level{ent.us}))) _ hIndTermTy htyP).1
      -- 9. Compare `tailRest i ≡ (tailP i).subst Ξ_pub.letSubst` by `restore_reads_equiv_gen`!
      have htail_eq : ∀ i : Fin tail.length,
          bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ tailRest i ≡ (tailP i).subst Ξ_pub.letSubst :
            (BΔ₁.get (Fin.natAdd ent.J.nparams i)).subst
              (Fin.append (fun q : Fin ent.J.nparams => (paramP q).subst Ξ_pub.letSubst)
                (fun j : Fin tail.length => (tailP j).subst Ξ_pub.letSubst)) := fun i => by
        have hti_ty := hSubPub (Fin.natAdd ent.J.nparams i)
        simp only [Fin.append_right] at hti_ty
        have hiTail : i.val < (List.drop ci.nparams args).length := i.isLt
        have hrdTiE := hargsRdE ⟨b.params + i.val, by simp; omega⟩
        rw [Fin.getElem_fin] at hrdTiE
        have hgetE : (List.ofFn (fun j : Fin b.params => DExpr.bound (cb + (b.params - 1 - j.val))) ++ List.drop ci.nparams args)[b.params + i.val]'(by simp; omega) =
            tail[i] := by
          rw [List.getElem_append_right (by simp)]
          simp [tail]
        rw [hgetE] at hrdTiE
        have hrdTiP := hargsRdP ⟨ci.nparams + i.val, by have := i.isLt; omega⟩
        rw [Fin.getElem_fin] at hrdTiP
        have hgetP : args[ci.nparams + i.val]'(by have := i.isLt; omega) = tail[i] := by
          simp [tail, List.getElem_drop]
        rw [hgetP] at hrdTiP
        exact restore_reads_equiv_gen P b syn bev hlay hΓp hctx hsub hrdTiE hrdTiP hti_ty
      -- 10. β-reduce both sides partially using `ctx_lam_wkClosed_apps_beta_partial`, then match by `auxIdxEq_pub` + `ctx_lam_congr_ctxEquiv`!
      let restBody : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ (bev.fe.np + tail.length + rem) :=
        .ind (ent.η.map prePub) ent.sort ent.us
          (fun q => (ent.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
          (fun i => .var ⟨bev.fe.np + (i.cast ent.nidx_eq).val, by have := (i.cast ent.nidx_eq).isLt; dsimp only [p] at hremEq; omega⟩)
      have hRestTermEq : restoreTerm P b syn bev (Fin.natAdd p a) Level.param = (Δ₁ ++ Δ₂).lam restBody := by
        unfold restoreTerm
        have hts : toSortIdx p r (Fin.natAdd p a) = .inr a := by
          unfold toSortIdx; simp [show ¬ (p + a.val < p) by omega]
        rw [hts, ← hΔsplit]
        have hcastLam : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁) (body : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ n₁),
            Ctx.lam (body.rename (Fin.cast hn)) (G.castEnd hn) = G.lam body := by
          intro n₁ n₂ hn G body; subst hn
          rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
        have h1 := hcastLam hremEq.symm ((bev.fe.params ++ bev.fe.indices (Fin.natAdd p a)).map prePub)
          (.ind (ent.η.map prePub) ent.sort ent.us
            (fun q => (ent.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
            (fun i => .var ⟨bev.fe.np + (i.cast ent.nidx_eq).val, by have := (i.cast ent.nidx_eq).isLt; dsimp only [p]; omega⟩))
        have hren : (.ind (ent.η.map prePub) ent.sort ent.us
            (fun q => (ent.d q).subst (fun v : Fin bev.fe.np => .var ⟨v.val, by omega⟩))
            (fun i => .var ⟨bev.fe.np + (i.cast ent.nidx_eq).val, by have := (i.cast ent.nidx_eq).isLt; dsimp only [p]; omega⟩) : Expr _ _ _).rename (Fin.cast hremEq.symm) = restBody := by
          simp only [Expr.rename, restBody]
          congr 1
          · funext q; rw [Expr.subst_rename]; rfl
        rw [hren] at h1
        rw [h1]
        simp only [Ctx.instL_param, Expr.instL_param]
        congr 2; funext k; exact Level.inst_id _
      let indBody : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ (ent.J.nparams + tail.length + rem) :=
        .ind (ent.η.map prePub) ent.sort ent.us
          (fun q => .var ⟨q.val, by omega⟩)
          (fun i => .var ⟨ent.J.nparams + i.val, by have := i.isLt; omega⟩)
      have hIndTermEq : (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).term =
          (BΔ₁ ++ BΔ₂).lam indBody := by
        rw [← hBΔsplit]
        have hcastLam : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁) (body : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ n₁),
            Ctx.lam (body.rename (Fin.cast hn)) (G.castEnd hn) = G.lam body := by
          intro n₁ n₂ hn G body; subst hn
          rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
        have h1 := hcastLam hremEqC.symm ((B_pub.argTele ent.sort){ent.us})
          (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).body
        have hren : (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).body.rename
            (Fin.cast hremEqC.symm) = indBody := by
          simp [indHeadSpec, Expr.rename, indBody]
        rw [hren] at h1
        exact h1.symm
      -- Body typing for `restBody` in `Δ₁ ++ Δ₂` and `indBody` in `BΔ₁ ++ BΔ₂`:
      have hΔwf : bev.fe.pubEnv[Δ₁ ++ Δ₂] ⊢ ok := by simpa using hTeleΔ.appendCtxWF .nil
      have hBΔwf : bev.fe.pubEnv[BΔ₁ ++ BΔ₂] ⊢ ok := by simpa using hTeleBΔ.appendCtxWF .nil
      have hrestBodyTy : bev.fe.pubEnv[Δ₁ ++ Δ₂] ⊢ restBody : .sort bev.fe.level := by
        have h1 : bev.fe.pubEnv[.nil] ⊢ restoreTerm P b syn bev (Fin.natAdd p a) Level.param :
            ((bev.fe.teleTypes (Fin.natAdd p a)).map prePubEnv.sigs){Level.param} :=
          (restoreAxInst P b syn bev hlay).term_typed (Fin.natAdd p a) Level.param
        rw [hRestTermEq] at h1
        have hpi : ((bev.fe.teleTypes (Fin.natAdd p a)).map prePubEnv.sigs){Level.param (ℓ := syn.universes.length)} =
            (Δ₁ ++ Δ₂).pi (.sort bev.fe.level) := by
          rw [← hΔsplit]
          have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
              (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁) (u : Level ℓ₀),
              Ctx.pi (.sort u) (G.castEnd hn) = G.pi (.sort u) := by
            intro n₁ n₂ hn G u; subst hn; rfl
          rw [hcastPi hremEq.symm]
          simp only [FormerEv.teleTypes, hprePubSigs, Expr.instL_param]
          rw [Ctx.map_pi]; rfl
        rw [hpi] at h1
        -- Peel `Δ₁ ++ Δ₂` using `lam_inv`!
        have hpeel : ∀ {a b : Nat} {Γ₀ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 a}
            (Θ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ a b)
            (bd rt : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ b),
            (bev.fe.pubEnv[Γ₀ ++ Θ] ⊢ ok) → (bev.fe.pubEnv[Γ₀] ⊢ Θ.lam bd : Θ.pi rt) →
            bev.fe.pubEnv[Γ₀ ++ Θ] ⊢ bd : rt := by
          intro a b Γ₀ Θ
          induction Θ with
          | nil => intro _ _ _ h; exact h
          | snoc Θ' A ih =>
            intro bd rt hwf h
            cases hwf with
            | snoc hmidWF _ =>
              have hmid := ih (.lam A bd) (.forallE A rt) hmidWF h
              obtain ⟨B', hbdTy, hconv⟩ := Defeq.lam_inv hmid hmidWF
              have ⟨_, hB'⟩ := TypeEq.forallE_inj hEnvPub hmidWF hconv
              exact hB'.symm.conv hbdTy
        simpa [Tele.nil_append] using hpeel (Γ₀ := .nil) (Δ₁ ++ Δ₂) restBody (.sort bev.fe.level)
          (by simpa [Tele.nil_append] using hΔwf) h1
      have hindBodyTy : bev.fe.pubEnv[BΔ₁ ++ BΔ₂] ⊢ indBody : .sort (B_pub.level{ent.us}) := by
        have ⟨_, hHb⟩ := indHeadSpec_wf (η := ent.η.map prePub) (s := ent.sort) (ls := ent.us) hEnvPub
        rw [← hBΔsplit]
        have hcastTy : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁) (e₁ e₂ : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ n₁),
            (bev.fe.pubEnv[G] ⊢ e₁ : e₂) →
            bev.fe.pubEnv[G.castEnd hn] ⊢ e₁.rename (Fin.cast hn) : e₂.rename (Fin.cast hn) := by
          intro n₁ n₂ hn G e₁ e₂ h; subst hn
          rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id, Expr.rename_id]; exact h
        have h1 := hcastTy hremEqC.symm _ _ _ hHb
        have hren : (indHeadSpec bev.fe.pubEnv (ent.η.map prePub) ent.sort ent.us).body.rename
            (Fin.cast hremEqC.symm) = indBody := by simp [indHeadSpec, Expr.rename, indBody]
        simpa [hren, indHeadSpec, Expr.rename] using h1
      -- Run `ctx_lam_wkClosed_apps_beta_partial` on both sides!
      have hbetaRest := ctx_lam_wkClosed_apps_beta_partial Δ₁ Δ₂ restBody (.sort bev.fe.level)
        (Fin.append pRest tailRest) hΔ₁_wf hΔ₂_wf Defeq.sortDF hrestBodyTy hSubRest
      have hbetaPub := ctx_lam_wkClosed_apps_beta_partial BΔ₁ BΔ₂ indBody (.sort (B_pub.level{ent.us}))
        (Fin.append (fun q : Fin ent.J.nparams => (paramP q).subst Ξ_pub.letSubst)
          (fun i : Fin tail.length => (tailP i).subst Ξ_pub.letSubst))
        hBΔ₁_wf hBΔ₂_wf Defeq.sortDF hindBodyTy hSubPub
      rw [← hRestTermEq] at hbetaRest
      rw [← hIndTermEq] at hbetaPub
      -- Now match the two partially-reduced λ-terms using `auxIdxEq_pub_ctxEquiv` + `ctxEquiv_substN_*`!
      let Δ₂' := Ctx.substN (Fin.append pRest tailRest) rem Δ₂
      let paramP_sub : Fin ent.J.nparams → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ m :=
        fun q => (paramP q).subst Ξ_pub.letSubst
      let tailP_sub : Fin tail.length → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ m :=
        fun i => (tailP i).subst Ξ_pub.letSubst
      let BΔ₂' := Ctx.substN (Fin.append paramP_sub tailP_sub) rem BΔ₂
      have hΔ₂'WF : bev.fe.pubEnv[Ξ_pub.toCtx ++ Δ₂'] ⊢ ok :=
        (hΔ₂_wf.substitution hSubRest).appendCtxWF hΓp
      have hB_blkPub : B_pub = (P.E.get ent.η).block.map prePub :=
        (congrArg Entry.block (axEnvAux_get_base P.E _ p (Nat.le_refl p) ent.η)).trans (Entry.block_map _ _)
      -- Step A: `SubstEq` between `pRest` and `paramVars` in `fe.paramsUp p`!
      let paramVars : Subst (famAxSigs P.ζ ℓ₀ p) ℓ₀ bev.fe.np m := fun v => .var ⟨v.val, by omega⟩
      have hTeleParamsPub : TeleWF bev.fe.pubEnv (fun _ => True) .nil (bev.fe.paramsUp p) := by
        have h1 := bev.fe.params_wf.map prePubEnv
        simpa [FormerEv.paramsUp, hprePubSigs] using h1
      have hpRest_subEq_var : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ paramVars ≡ pRest ⊣ bev.fe.paramsUp p :=
        fun q => (hpRest_eq q).symm
      have hpRest_subEq : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ pRest ≡ paramVars ⊣ bev.fe.paramsUp p := by
        intro q
        have hconv := hTeleParamsPub.get_instL_subst_congr Level.param q
          (by simpa [Ctx.instL_param] using hpRest_subEq_var)
        obtain ⟨u, hu⟩ := hconv
        have hu' : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
            ((bev.fe.paramsUp p).get q).subst paramVars ≡
            ((bev.fe.paramsUp p).get q).subst pRest : .sort u := by
          simpa [Expr.instL_param] using hu
        exact Defeq.defeqDF hu' (hpRest_eq q)
      have hpRest_wf : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ pRest ⊣ bev.fe.paramsUp p :=
        fun q => (hpRest_subEq q).left
      -- Step B: Transport `(ent.d q).subst pRest ≡ paramP_sub q` at `B_pub.paramType`!
      have hd_pRest_eq_paramP : ∀ q : Fin ent.J.nparams,
          bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ (ent.d q).subst pRest ≡ paramP_sub q :
            B_pub.paramType ent.us (fun q' => (ent.d q').subst pRest) q := fun q => by
        have h1 : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
            (ent.d q).subst pRest ≡ (ent.d q).subst paramVars :
            B_pub.paramType ent.us (fun q' => (ent.d q').subst pRest) q := by
          have h := hTeleParamsPub.substitution_congr hpRest_subEq
            (entryEv_d_typed P b syn bev a q)
          rwa [Inductive.paramType_subst] at h
        have htyConv : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
            B_pub.paramType ent.us (fun q' => (ent.d q').subst paramVars) q ≡
            B_pub.paramType ent.us (fun q' => (ent.d q').subst pRest) q typ := by
          have hB := hEnvPub.inductiveWF (ent.η.map prePub)
          have hsubD : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
              (fun q' => (ent.d q').subst pRest) ≡ (fun q' => (ent.d q').subst paramVars) ⊣ B_pub.params{ent.us} :=
            Inductive.paramSubstEq fun q' => by
              have h := hTeleParamsPub.substitution_congr hpRest_subEq
                (entryEv_d_typed P b syn bev a q')
              rwa [Inductive.paramType_subst] at h
          have hget := hB.params.get_instL_subst_congr HeadRuleSet.all_quotRegular ent.us q hsubD
          obtain ⟨u, hu⟩ := hget
          rw [← Inductive.paramType_eq_get_subst, ← Inductive.paramType_eq_get_subst]
          exact (TypeEq.ofDefEq hu).symm
        exact h1.trans (htyConv.conv (hparamP_eq q))
      -- Step C: Split `auxIdxEq_pub_ctxEquiv` at `bev.fe.np + tail.length` and substitute `Fin.append pRest tailRest`!
      have hEqIdx0 := auxIdxEq_pub_ctxEquiv P b syn bev hlay a
      dsimp only at hEqIdx0
      have hEqIdxCast : CtxEquiv bev.fe.pubEnv (Δ₁ ++ Δ₂)
          ((bev.fe.paramsUp p ++
            (((((P.E.get ent.η).block.indices ent.sort).map prePub){ent.us}).substN ent.d (ent.J.nindices ent.sort)).castEnd
              (by dsimp only [p]; rw [ent.nidx_eq])).castEnd hremEq.symm) := by
        rw [← hΔsplit]
        have hΓeq : bev.fe.paramsUp b.types.length ++ (bev.fe.indices (Fin.natAdd b.types.length a)).map (famAxPrefix P.ζ ℓ₀ b.types.length) =
            (bev.fe.params ++ bev.fe.indices (Fin.natAdd p a)).map prePub := by
          simp [FormerEv.paramsUp, p, ℓ₀, prePub, Ctx.map_append]
        rw [hΓeq] at hEqIdx0
        have hcastEq : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) {G₁ G₂ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁},
            CtxEquiv bev.fe.pubEnv G₁ G₂ → CtxEquiv bev.fe.pubEnv (G₁.castEnd hn) (G₂.castEnd hn) := by
          intro n₁ n₂ hn G₁ G₂ h; subst hn; exact h
        exact hcastEq hremEq.symm hEqIdx0
      -- Express the RHS of `hEqIdxCast` as `(bev.fe.paramsUp p ++ Ctx.substN ent.d tail.length BIdx₁) ++ Ctx.substN (Subst.liftN ent.d tail.length) rem BIdx₂`!
      obtain ⟨BIdx₁, BIdx₂, hBIdxSplit⟩ := ctx_split_add (a := ent.J.nparams) (k := tail.length) (m := rem)
        ((((B_pub.indices ent.sort){ent.us}).castEnd hremEqC.symm))
      have hBΔ_eq : BΔ₁ = B_pub.params{ent.us} ++ BIdx₁ ∧ BΔ₂ = BIdx₂ := by
        have hfull : (B_pub.params{ent.us} ++ BIdx₁) ++ BIdx₂ = BΔ₁ ++ BΔ₂ := by
          rw [← hBΔsplit, Tele.append_assoc, ← hBIdxSplit]
          have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
              (G₁ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 ent.J.nparams)
              (G₂ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ ent.J.nparams n₁),
              G₁ ++ G₂.castEnd hn = (G₁ ++ G₂).castEnd hn := by
            intro n₁ n₂ hn G₁ G₂; subst hn; rfl
          rw [hcastApp hremEqC.symm, ← Ctx.instL_append]; rfl
        have hsplitInj : ∀ {a₀ b₀ : Nat} {L₁ L₂ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 a₀}
            {R₁ R₂ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ a₀ b₀},
            L₁ ++ R₁ = L₂ ++ R₂ → L₁ = L₂ ∧ R₁ = R₂ := by
          intro a₀ b₀ L₁ L₂ R₁
          induction R₁ with
          | nil =>
            intro R₂ h
            cases R₂ with
            | nil => exact ⟨h, rfl⟩
            | snoc R₂' _ => exact absurd (tele_le_end_rt R₂') (Nat.not_succ_le_self _)
          | snoc R₁' A₁ ihm =>
            intro R₂ h
            cases R₂ with
            | nil => exact absurd (tele_le_end_rt R₁') (Nat.not_succ_le_self _)
            | snoc R₂' A₂ =>
              injection h with _ hL hA
              have ⟨h1, h2⟩ := ihm hL
              subst h1; subst h2; subst hA
              exact ⟨rfl, rfl⟩
        have ⟨h1, h2⟩ := hsplitInj hfull
        exact ⟨h1.symm, h2.symm⟩
      have hRHS_split :
          ((bev.fe.paramsUp p ++
            (((((P.E.get ent.η).block.indices ent.sort).map prePub){ent.us}).substN ent.d (ent.J.nindices ent.sort)).castEnd
              (by dsimp only [p]; rw [ent.nidx_eq])).castEnd hremEq.symm) =
          (bev.fe.paramsUp p ++ Ctx.substN ent.d tail.length BIdx₁) ++
            Ctx.substN (Subst.liftN ent.d tail.length) rem BIdx₂ := by
        have hBidxMap : (((P.E.get ent.η).block.indices ent.sort).map prePub){ent.us} = (B_pub.indices ent.sort){ent.us} := by
          rw [hB_blkPub]; rfl
        rw [hBidxMap, Tele.append_assoc]
        have hcastApp : ∀ {n₁ n₂ n₃ : Nat} (h12 : n₁ = n₂) (h23 : n₂ = n₃)
            (G₁ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 bev.fe.np)
            (G₂ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ bev.fe.np n₁),
            (G₁ ++ G₂.castEnd h12).castEnd h23 = G₁ ++ G₂.castEnd (h12.trans h23) := by
          intro n₁ n₂ n₃ h12 h23 G₁ G₂; subst h12; subst h23; rfl
        rw [hcastApp]
        congr 1
        have hcastSubstN : ∀ {k₁ k₂ : Nat} (hk : k₁ = k₂)
            (Θ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ ent.J.nparams (ent.J.nparams + k₁)),
            (Ctx.substN ent.d k₁ Θ).castEnd (congrArg (bev.fe.np + ·) hk) =
              Ctx.substN ent.d k₂ (Θ.castEnd (congrArg (ent.J.nparams + ·) hk)) := by
          intro k₁ k₂ hk Θ; subst hk; rfl
        have hkEq : ent.J.nindices ent.sort = tail.length + rem := by have := ent.nidx_eq; omega
        have h1 := hcastSubstN hkEq ((B_pub.indices ent.sort){ent.us})
        have h2 := ctx_substN_append_cast ent.d BIdx₁ BIdx₂
        have h3 : (((B_pub.indices ent.sort){ent.us}).castEnd (congrArg (ent.J.nparams + ·) hkEq)) =
            (BIdx₁ ++ BIdx₂).castEnd (Nat.add_assoc ent.J.nparams tail.length rem) := by
          have hcastTrans : ∀ {n₁ n₂ n₃ : Nat} (h1 : n₁ = n₂) (h2 : n₂ = n₃)
              (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ ent.J.nparams n₁),
              (G.castEnd h1).castEnd h2 = G.castEnd (h1.trans h2) := by
            intro _ _ _ h1 h2 _; subst h1; subst h2; rfl
          rw [← hBIdxSplit, hcastTrans]
        rw [h3, h2] at h1
        have hcastInv : ∀ {n₁ n₂ : Nat} (h12 : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ bev.fe.np n₁),
            (G.castEnd h12).castEnd h12.symm = G := by
          intro _ _ h12 _; subst h12; rfl
        have hcastTrans2 : ∀ {n₁ n₂ n₃ : Nat} (h1 : n₁ = n₂) (h2 : n₂ = n₃)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ bev.fe.np n₁),
            (G.castEnd h1).castEnd h2 = G.castEnd (h1.trans h2) := by
          intro _ _ _ h1 h2 _; subst h1; subst h2; rfl
        have h4 := congrArg (fun X => X.castEnd (Nat.add_assoc bev.fe.np tail.length rem).symm) h1
        rw [hcastTrans2, hcastInv] at h4
        exact h4
      rw [hRHS_split] at hEqIdxCast
      -- Apply `ctxEquiv_substN_of_ctxEquiv` with `hSubRest`!
      have hCtxStep1 : CtxEquiv bev.fe.pubEnv (Ξ_pub.toCtx ++ Δ₂')
          (Ξ_pub.toCtx ++ Ctx.substN (Fin.append (fun q => (ent.d q).subst pRest) tailRest) rem BΔ₂) := by
        have h1 := ctxEquiv_substN_of_ctxEquiv hΓp hSubRest hEqIdxCast
        rw [ctx_substN_comp] at h1
        have hfunEq : (fun v : Var (ent.J.nparams + tail.length) =>
            (Subst.liftN ent.d tail.length v).subst (Fin.append pRest tailRest)) =
            Fin.append (fun q => (ent.d q).subst pRest) tailRest := by
          funext v
          cases v using Fin.addCases with
          | left q =>
            rw [Fin.append_left]
            have hca : ∀ (k : Nat) (q : Fin ent.J.nparams),
                Subst.liftN ent.d k (q.castAdd k) = (ent.d q).rename (Fin.castAdd k) := by
              intro k; induction k with
              | zero => intro q; change ent.d q = (ent.d q).rename Ren.id; exact (Expr.rename_id _).symm
              | succ k ihk =>
                intro q
                change (Subst.liftN ent.d k).lift (q.castAdd k).castSucc = _
                rw [Subst.lift_castSucc, ihk q]
                simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
                congr 1; funext w; ext; simp [Ren.comp, Ren.wkFrom, show w.val < bev.fe.np + k by omega]
            rw [hca tail.length q, Expr.rename_subst]
            congr 1; funext w; simp only [Subst.precomp, Fin.append_left]
          | right j =>
            rw [Fin.append_right]
            have hna : ∀ (k : Nat) (j : Fin k),
                Subst.liftN ent.d k (Fin.natAdd ent.J.nparams j) = .var (Fin.natAdd bev.fe.np j) := by
              intro k; induction k with
              | zero => intro j; exact j.elim0
              | succ k ihk =>
                intro j
                cases j using Fin.lastCases with
                | last =>
                  have h1 : Fin.natAdd ent.J.nparams (Fin.last k) = Fin.last (ent.J.nparams + k) := Fin.ext (by simp)
                  have h2 : Fin.natAdd bev.fe.np (Fin.last k) = Fin.last (bev.fe.np + k) := Fin.ext (by simp)
                  change (Subst.liftN ent.d k).lift (Fin.natAdd ent.J.nparams (Fin.last k)) = _
                  rw [h1, h2, Subst.lift_last]
                | cast j =>
                  have h1 : Fin.natAdd ent.J.nparams j.castSucc = (Fin.natAdd ent.J.nparams j).castSucc := Fin.ext (by simp)
                  change (Subst.liftN ent.d k).lift (Fin.natAdd ent.J.nparams j.castSucc) = _
                  rw [h1, Subst.lift_castSucc, ihk j]
                  simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd bev.fe.np j).isLt, ↓reduceDIte]
                  exact congrArg Expr.var (Fin.ext (by simp))
            rw [hna tail.length j]; simp [Expr.subst, Fin.append_right]
        rw [hfunEq, ← hBΔ_eq.2] at h1
        exact h1
      -- Step D: Build `SubstEq bev.fe.pubEnv BΔ₁ Ξ_pub.toCtx (Fin.append (ent.d.subst pRest) tailRest) (Fin.append paramP_sub tailP_sub)`!
      have hSubEqB : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
          Fin.append (fun q => (ent.d q).subst pRest) tailRest ≡
          Fin.append paramP_sub tailP_sub ⊣ BΔ₁ := by
        -- Prove by induction on `k ≤ tail.length` on `B_pub.params{ent.us} ++ BIdx₁`!
        rw [hBΔ_eq.1]
        have hB := hEnvPub.inductiveWF (ent.η.map prePub)
        have hbase : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
            (fun q => (ent.d q).subst pRest) ≡ paramP_sub ⊣ B_pub.params{ent.us} :=
          Inductive.paramSubstEq hd_pRest_eq_paramP
        have hBIdx₁_wf : TeleWF bev.fe.pubEnv (fun _ => True) (B_pub.params{ent.us}) BIdx₁ := by
          rw [hBΔ_eq.1] at hBΔ₁_wf
          exact (teleWF_append_inv0 hBΔ₁_wf).2
        have hext : ∀ {k : Nat} (Θ : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ ent.J.nparams (ent.J.nparams + k))
            (hΘ : TeleWF bev.fe.pubEnv (fun _ => True) (B_pub.params{ent.us}) Θ)
            (t₁ t₂ : Fin k → Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ m)
            (ht : ∀ i : Fin k, bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ t₁ i ≡ t₂ i :
              ((B_pub.params{ent.us} ++ Θ).get (Fin.natAdd ent.J.nparams i)).subst (Fin.append paramP_sub t₂)),
            bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
              Fin.append (fun q => (ent.d q).subst pRest) t₁ ≡ Fin.append paramP_sub t₂ ⊣
              (B_pub.params{ent.us} ++ Θ) := by
          intro k Θ
          induction Θ using Tele.addInduction with
          | nil =>
            intro _ t₁ t₂ _
            have h1 : Fin.append (fun q => (ent.d q).subst pRest) t₁ = fun q => (ent.d q).subst pRest := by
              funext v; cases v using Fin.addCases with | left q => simp | right i => exact i.elim0
            have h2 : Fin.append paramP_sub t₂ = paramP_sub := by
              funext v; cases v using Fin.addCases with | left q => simp | right i => exact i.elim0
            rw [h1, h2]; exact hbase
          | snoc k' Θ' A ih =>
            intro hΘ t₁ t₂ ht
            obtain ⟨hΘ', uA, _, hATy⟩ := teleWF_snoc_inv hΘ
            have hprev := ih hΘ' (fun i => t₁ i.castSucc) (fun i => t₂ i.castSucc) (fun i => by
              have hi := ht i.castSucc
              have hget : ((B_pub.params{ent.us} ++ Θ'.snoc A).get (Fin.natAdd ent.J.nparams i.castSucc)).subst
                  (Fin.append paramP_sub t₂) =
                  ((B_pub.params{ent.us} ++ Θ').get (Fin.natAdd ent.J.nparams i)).subst
                  (Fin.append paramP_sub (fun j => t₂ j.castSucc)) := by
                have h1 : Fin.natAdd ent.J.nparams i.castSucc = (Fin.natAdd ent.J.nparams i).castSucc := Fin.ext (by simp)
                rw [h1]
                have hgetSnoc : (B_pub.params{ent.us} ++ Θ'.snoc A).get (Fin.natAdd ent.J.nparams i).castSucc =
                    ((B_pub.params{ent.us} ++ Θ').get (Fin.natAdd ent.J.nparams i)).wk := by
                  change Ctx.get (Fin.natAdd ent.J.nparams i).castSucc ((B_pub.params{ent.us} ++ Θ').snoc A) = _
                  have hne : (Fin.natAdd ent.J.nparams i).castSucc.val ≠ ent.J.nparams + k' := by
                    have := i.isLt; simp; omega
                  simp only [Ctx.get, hne, ↓reduceDIte]; rfl
                rw [hgetSnoc, Expr.wk_subst]
                congr 1; funext v; cases v using Fin.addCases with
                | left q =>
                  rw [Fin.append_left]
                  change Fin.append paramP_sub t₂ (q.castAdd k').castSucc = paramP_sub q
                  rw [show (q.castAdd k').castSucc = q.castAdd (k' + 1) from Fin.ext rfl, Fin.append_left]
                | right j =>
                  rw [Fin.append_right]
                  change Fin.append paramP_sub t₂ (Fin.natAdd ent.J.nparams j).castSucc = t₂ j.castSucc
                  rw [show (Fin.natAdd ent.J.nparams j).castSucc = Fin.natAdd ent.J.nparams j.castSucc from Fin.ext rfl,
                    Fin.append_right]
              rwa [hget] at hi)
            have hClosed' : TeleWF bev.fe.pubEnv (fun _ => True) .nil (B_pub.params{ent.us} ++ Θ') := by
              have hp := hB.params.instLevel (Q := fun _ => True) ent.us fun _ => trivial
              have h1 : TeleWF bev.fe.pubEnv (fun _ => True)
                  ((Tele.nil : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length 0 0) ++ B_pub.params{ent.us}) Θ' := by
                rw [Tele.nil_append]; exact hΘ'
              exact hp.append h1
            have hAconv := hClosed'.substitution_congr hprev hATy
            have hlast := ht (Fin.last k')
            have hgetLast : ((B_pub.params{ent.us} ++ Θ'.snoc A).get (Fin.natAdd ent.J.nparams (Fin.last k'))).subst
                (Fin.append paramP_sub t₂) =
                A.subst (Fin.append paramP_sub (fun j => t₂ j.castSucc)) := by
              have h1 : Fin.natAdd ent.J.nparams (Fin.last k') = Fin.last (ent.J.nparams + k') := Fin.ext (by simp)
              rw [h1]
              have hgetSnoc : (B_pub.params{ent.us} ++ Θ'.snoc A).get (Fin.last (ent.J.nparams + k')) = A.wk := by
                change Ctx.get (Fin.last (ent.J.nparams + k')) ((B_pub.params{ent.us} ++ Θ').snoc A) = _
                simp only [Ctx.get, Fin.val_last, ↓reduceDIte]
              rw [hgetSnoc, Expr.wk_subst]
              congr 1; funext v; cases v using Fin.addCases with
              | left q =>
                rw [Fin.append_left]
                change Fin.append paramP_sub t₂ (q.castAdd k').castSucc = paramP_sub q
                rw [show (q.castAdd k').castSucc = q.castAdd (k' + 1) from Fin.ext rfl, Fin.append_left]
              | right j =>
                rw [Fin.append_right]
                change Fin.append paramP_sub t₂ (Fin.natAdd ent.J.nparams j).castSucc = t₂ j.castSucc
                rw [show (Fin.natAdd ent.J.nparams j).castSucc = Fin.natAdd ent.J.nparams j.castSucc from Fin.ext rfl,
                  Fin.append_right]
            rw [hgetLast] at hlast
            have hlast' := Defeq.defeqDF hAconv.symm hlast
            have hres := SubstEqR.extend hlast' hprev
            have hEq1 : Subst.extend (Fin.append (fun q => (ent.d q).subst pRest) (fun i => t₁ i.castSucc)) (t₁ (Fin.last k')) =
                Fin.append (fun q => (ent.d q).subst pRest) t₁ := by
              funext v; cases v using Fin.lastCases with
              | last =>
                rw [Subst.extend_last]
                have h1 : Fin.last (ent.J.nparams + k') = Fin.natAdd ent.J.nparams (Fin.last k') := Fin.ext (by simp)
                rw [h1, Fin.append_right]
              | cast u =>
                rw [Subst.extend_castSucc]
                cases u using Fin.addCases with
                | left q =>
                  rw [Fin.append_left]
                  have h1 : (q.castAdd k').castSucc = q.castAdd (k' + 1) := Fin.ext (by simp)
                  rw [h1, Fin.append_left]
                | right j =>
                  rw [Fin.append_right]
                  have h1 : (Fin.natAdd ent.J.nparams j).castSucc = Fin.natAdd ent.J.nparams j.castSucc := Fin.ext (by simp)
                  rw [h1, Fin.append_right]
            have hEq2 : Subst.extend (Fin.append paramP_sub (fun i => t₂ i.castSucc)) (t₂ (Fin.last k')) =
                Fin.append paramP_sub t₂ := by
              funext v; cases v using Fin.lastCases with
              | last =>
                rw [Subst.extend_last]
                have h1 : Fin.last (ent.J.nparams + k') = Fin.natAdd ent.J.nparams (Fin.last k') := Fin.ext (by simp)
                rw [h1, Fin.append_right]
              | cast u =>
                rw [Subst.extend_castSucc]
                cases u using Fin.addCases with
                | left q =>
                  rw [Fin.append_left]
                  have h1 : (q.castAdd k').castSucc = q.castAdd (k' + 1) := Fin.ext (by simp)
                  rw [h1, Fin.append_left]
                | right j =>
                  rw [Fin.append_right]
                  have h1 : (Fin.natAdd ent.J.nparams j).castSucc = Fin.natAdd ent.J.nparams j.castSucc := Fin.ext (by simp)
                  rw [h1, Fin.append_right]
            rwa [hEq1, hEq2] at hres
        exact hext BIdx₁ hBIdx₁_wf tailRest tailP_sub (fun i => by rw [← hBΔ_eq.1]; exact htail_eq i)
      -- Step E: Combine `hCtxStep1` and `ctxEquiv_substN_same` to get `hCtxRem`!
      have hCtxRem : CtxEquiv bev.fe.pubEnv (Ξ_pub.toCtx ++ Δ₂') (Ξ_pub.toCtx ++ BΔ₂') :=
        ctxEquiv_trans hCtxStep1 (ctxEquiv_substN_same hBΔ₁_wf hΓp hSubEqB hBΔ₂_wf)
      -- Now match the two `.ind` bodies in `Ξ_pub.toCtx ++ Δ₂'`!
      have hlvlEq : B_pub.level{ent.us} = bev.fe.level := by
        rw [hB_blkPub]; exact ent.level_eq
      have hSubEqB_full : bev.fe.pubEnv[Ξ_pub.toCtx ++ Δ₂'] ⊢
          Subst.liftN (Fin.append (fun q => (ent.d q).subst pRest) tailRest) rem ≡
          Subst.liftN (Fin.append paramP_sub tailP_sub) rem ⊣ (BΔ₁ ++ BΔ₂) := by
        have h1 := SubstEqR.liftN hBΔ₂_wf hSubEqB
        exact fun v => ctxEquiv_toRight (ctxEquiv_symm hCtxStep1) (h1 v)
      have hbodyEq : bev.fe.pubEnv[Ξ_pub.toCtx ++ Δ₂'] ⊢
          restBody.subst (Subst.liftN (Fin.append pRest tailRest) rem) ≡
          indBody.subst (Subst.liftN (Fin.append paramP_sub tailP_sub) rem) :
          .sort bev.fe.level := by
        rw [← hlvlEq]
        -- Note `indBody.subst (Subst.liftN (append (d.subst pRest) tailRest) rem) = restBody.subst (Subst.liftN (append pRest tailRest) rem)`!
        have hrestEqInd : restBody.subst (Subst.liftN (Fin.append pRest tailRest) rem) =
            indBody.subst (Subst.liftN (Fin.append (fun q => (ent.d q).subst pRest) tailRest) rem) := by
          simp only [restBody, indBody, Expr.subst]
          congr 1
          · funext q
            rw [Expr.subst_subst]
            have h1 : (⟨q.val, by omega⟩ : Var (ent.J.nparams + tail.length + rem)) =
                (Fin.castAdd tail.length q).castAdd rem := Fin.ext rfl
            rw [h1]
            have hca : ∀ {m₀ n₀ : Nat} (σ : Subst (famAxSigs P.ζ ℓ₀ p) ℓ₀ m₀ n₀) (k : Nat) (v : Fin m₀),
                σ.liftN k (v.castAdd k) = (σ v).rename (Fin.castAdd k) := by
              intro m₀ n₀ σ k; induction k with
              | zero => intro v; change σ v = (σ v).rename Ren.id; exact (Expr.rename_id _).symm
              | succ k ihk =>
                intro v; change (σ.liftN k).lift (v.castAdd k).castSucc = _
                rw [Subst.lift_castSucc, ihk v]
                simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
                congr 1; funext w; ext; simp [Ren.comp, Ren.wkFrom, show w.val < n₀ + k by omega]
            rw [hca, Fin.append_left, Expr.subst_rename]
            congr 1; funext w
            have hw : (⟨w.val, by omega⟩ : Var (bev.fe.np + tail.length + rem)) =
                (Fin.castAdd tail.length w).castAdd rem := Fin.ext rfl
            simp only [Subst.comp, Subst.rename, Expr.subst, hw, hca, Fin.append_left]
          · funext i
            have hiCast : (i.cast ent.nidx_eq).val = i.val := rfl
            by_cases hlt : i.val < tail.length
            · have h1 : (⟨bev.fe.np + (i.cast ent.nidx_eq).val, by have := (i.cast ent.nidx_eq).isLt; omega⟩ :
                  Var (bev.fe.np + tail.length + rem)) =
                  (Fin.natAdd bev.fe.np ⟨i.val, hlt⟩).castAdd rem := Fin.ext (by simp)
              have h2 : (⟨ent.J.nparams + i.val, by have := i.isLt; omega⟩ :
                  Var (ent.J.nparams + tail.length + rem)) =
                  (Fin.natAdd ent.J.nparams ⟨i.val, hlt⟩).castAdd rem := Fin.ext (by simp)
              rw [h1, h2]
              have hca : ∀ {m₀ n₀ : Nat} (σ : Subst (famAxSigs P.ζ ℓ₀ p) ℓ₀ m₀ n₀) (k : Nat) (v : Fin m₀),
                  σ.liftN k (v.castAdd k) = (σ v).rename (Fin.castAdd k) := by
                intro m₀ n₀ σ k; induction k with
                | zero => intro v; change σ v = (σ v).rename Ren.id; exact (Expr.rename_id _).symm
                | succ k ihk =>
                  intro v; change (σ.liftN k).lift (v.castAdd k).castSucc = _
                  rw [Subst.lift_castSucc, ihk v]
                  simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
                  congr 1; funext w; ext; simp [Ren.comp, Ren.wkFrom, show w.val < n₀ + k by omega]
              rw [hca, hca, Fin.append_right, Fin.append_right]
            · have h1 : (⟨bev.fe.np + (i.cast ent.nidx_eq).val, by have := (i.cast ent.nidx_eq).isLt; omega⟩ :
                  Var (bev.fe.np + tail.length + rem)) =
                  Fin.natAdd (bev.fe.np + tail.length) ⟨i.val - tail.length, by have := (i.cast ent.nidx_eq).isLt; omega⟩ :=
                Fin.ext (by dsimp; omega)
              have h2 : (⟨ent.J.nparams + i.val, by have := i.isLt; omega⟩ :
                  Var (ent.J.nparams + tail.length + rem)) =
                  Fin.natAdd (ent.J.nparams + tail.length) ⟨i.val - tail.length, by have := ent.nidx_eq; have := i.isLt; omega⟩ :=
                Fin.ext (by dsimp; omega)
              rw [h1, h2]
              have hna : ∀ {m₀ n₀ : Nat} (σ : Subst (famAxSigs P.ζ ℓ₀ p) ℓ₀ m₀ n₀) (k : Nat) (j : Fin k),
                  σ.liftN k (Fin.natAdd m₀ j) = .var (Fin.natAdd n₀ j) := by
                intro m₀ n₀ σ k; induction k with
                | zero => intro j; exact j.elim0
                | succ k ihk =>
                  intro j; cases j using Fin.lastCases with
                  | last =>
                    have h1 : Fin.natAdd m₀ (Fin.last k) = Fin.last (m₀ + k) := Fin.ext (by simp)
                    have h2 : Fin.natAdd n₀ (Fin.last k) = Fin.last (n₀ + k) := Fin.ext (by simp)
                    change (σ.liftN k).lift (Fin.natAdd m₀ (Fin.last k)) = _
                    rw [h1, h2, Subst.lift_last]
                  | cast j =>
                    have h1 : Fin.natAdd m₀ j.castSucc = (Fin.natAdd m₀ j).castSucc := Fin.ext (by simp)
                    change (σ.liftN k).lift (Fin.natAdd m₀ j.castSucc) = _
                    rw [h1, Subst.lift_castSucc, ihk j]
                    simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd n₀ j).isLt, ↓reduceDIte]
                    exact congrArg Expr.var (Fin.ext (by simp))
              rw [hna, hna]
        rw [hrestEqInd]
        exact hTeleBΔ.substitution_congr hSubEqB_full hindBodyTy
      have hlamEq := ctx_lam_congr_ctxEquiv hEnvPub hCtxRem hΔ₂'WF hbodyEq
      -- Combine `hbetaRest`, `hlamEq`, `hbetaPub.symm`, and retype to `T_pub`!
      rw [hRestEq, hxEq]
      have hpiEq : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
          Δ₂'.pi (.sort bev.fe.level) ≡ BΔ₂'.pi (.sort (B_pub.level{ent.us})) typ := by
        rw [hlvlEq]
        exact ctxEquiv_pi_congr hCtxRem hΔ₂'WF (.ofDefEq Defeq.sortDF)
      have h1 := hbetaRest.trans hlamEq
      have h2 := (hpiEq.conv h1).trans hbetaPub.symm
      have htyEq := Defeq.uniqTy hEnvPub hΓp h2.right htyP
      exact htyEq.conv h2

/-- **S2 (`replaceBody_restore_defeq`):** if `ReplaceBodyAt` transforms `e` to `out` with
`σ.1 <+: syn.registry` and `τ.1 <+: syn.registry`, then `restoreMap (x'.subst Ξ_exp.letSubst)`
is definitionally equal to `x.subst Ξ_pub.letSubst` in `fe.pubEnv[Ξ_pub.toCtx]`. -/
theorem replaceBody_restore_defeq {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {cb : Nat} {e out : DExpr SessionHead}
    {σ τ : Leap.SessionTheory.RunState SessionHead Name}
    (hrb : ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
      sessionLitSupport b.params (syn.universes.map .param) cb e σ out τ)
    (hσ : σ.1 <+: syn.registry) (hτ : τ.1 <+: syn.registry) :
    ∀ {m : Nat}
      {Ξ_exp : LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length (bev.fe.np + cb) m}
      {Ξ_pub : LocalTele (famAxSigs P.ζ syn.universes.length b.types.length)
        syn.universes.length (bev.fe.np + cb) m}
      {x' : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length (bev.fe.np + cb)}
      {x : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
        syn.universes.length (bev.fe.np + cb)}
      {T_exp : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
        syn.universes.length m}
      {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m},
      (bev.fe.expEnv[Ξ_exp.toCtx] ⊢ ok) →
      (bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ ok) →
      CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev Ξ_exp.toCtx) Ξ_pub.toCtx →
      SubstEquiv bev.fe.pubEnv Ξ_pub.toCtx
        (fun v => restoreMap P b syn bev (Ξ_exp.letSubst v)) Ξ_pub.letSubst →
      (hnp_le : bev.fe.np ≤ m) →
      (∀ q : Fin bev.fe.np, Ξ_pub.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩) →
      (bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp b.types.length) →
      Reads bev.fe.expEnv .all
        (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
        syn.universes bev.universes_nodup Ξ_exp (fun _ => none) (dexprToTerm bev.priv out) x' →
      Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
        syn.universes bev.universes_nodup Ξ_pub (fun _ => none) (dexprToTerm bev.priv e) x →
      (bev.fe.expEnv[Ξ_exp.toCtx] ⊢ x'.subst Ξ_exp.letSubst : T_exp) →
      (bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ x.subst Ξ_pub.letSubst : T_pub) →
      bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        restoreMap P b syn bev (x'.subst Ξ_exp.letSubst) ≡ x.subst Ξ_pub.letSubst : T_pub := by
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  induction hrb with
  | @existing cb e hd ls args ci absDs σ hhit habs a hkey =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
    have haLt : a.val < syn.registry.length := Nat.lt_of_lt_of_le a.isLt hσ.length_le
    obtain ⟨tl, htl⟩ := hσ
    have hkeyF : (syn.registry[(⟨a.val, haLt⟩ : Fin syn.registry.length)]).key =
        ⟨ci.occ, ci.sortIdx, ls, absDs⟩ := by
      have hget : syn.registry[a.val]'haLt = σ.1[a.val]'a.isLt := by
        simp only [← htl, List.getElem_append_left a.isLt]
      simpa [hget] using hkey
    exact replaceBody_hit_restore_defeq P b syn bev hlay hhit.1 hhit.2.1 hhit.2.2.2.1 habs hkeyF
      hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
  | @allocate cb e hd ls args ci absDs σ entries hhit habs _ hsib hsortLt =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
    have haLt : σ.1.length + ci.sortIdx < syn.registry.length := by
      have hlen := hτ.length_le
      simp only [List.length_append] at hlen
      omega
    obtain ⟨tl, htl⟩ := hτ
    obtain ⟨hso, _, hne, hspec⟩ := hsib
    have hciOcc : ci.siblingOccs[ci.sortIdx]'(by omega) = ci.occ := by
      have hcont := hhit.2.1
      cases hd with
      | priv _ => simp [BlockSyn.containerFn] at hcont
      | name nm =>
        simp only [BlockSyn.containerFn, Option.map_eq_some_iff] at hcont
        obtain ⟨⟨n', ci'⟩, hfind, rfl⟩ := hcont
        have hmem := List.mem_of_find?_eq_some hfind
        have hcat := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (n', ci') hmem
        have hsoSome := hcat.2.2.2.2.2.1
        rw [List.getElem?_eq_getElem (by omega)] at hsoSome
        exact (Option.some.inj hsoSome).trans hcat.1.symm
    have hkeyF : (syn.registry[(⟨σ.1.length + ci.sortIdx, haLt⟩ : Fin syn.registry.length)]).key =
        ⟨ci.occ, ci.sortIdx, ls, absDs⟩ := by
      have hget : syn.registry[σ.1.length + ci.sortIdx]'haLt = entries[ci.sortIdx]'hsortLt := by
        have h1 : σ.1.length + ci.sortIdx < (σ.1 ++ entries).length := by
          simp only [List.length_append]; omega
        have h2 : syn.registry[σ.1.length + ci.sortIdx]'haLt = (σ.1 ++ entries)[σ.1.length + ci.sortIdx]'h1 := by
          simp only [← htl, List.getElem_append_left h1]
        rw [h2, List.getElem_append_right (Nat.le_add_right _ _)]
        simp
      have hsp := (hspec ⟨ci.sortIdx, by omega⟩).1
      simpa [hget, hciOcc] using hsp
    exact replaceBody_hit_restore_defeq P b syn bev hlay hhit.1 hhit.2.1 hhit.2.2.2.1 habs hkeyF
      hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
  | leaf _ =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub _ hΓp hctx hsub _ _ _ hrdE hrdP _ htyP
    exact restore_reads_equiv_gen P b syn bev hlay hΓp hctx hsub hrdE hrdP htyP
  | @app cb f a f' a' σ τ υ _ hrf hra ihf iha =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
    obtain ⟨Δ1, h1, _, _⟩ := ReplaceBodyAt.delta_spec hrf
    obtain ⟨Δ2, h2, _, _⟩ := ReplaceBodyAt.delta_spec hra
    have hτPref : τ.1 <+: syn.registry := List.IsPrefix.trans ⟨Δ2, h2.symm⟩ hτ
    cases hrdE with | app hfE haE =>
    cases hrdP with | app hfP haP =>
    simp only [Expr.subst] at htyE htyP ⊢
    obtain ⟨De, Be, hfTyE, haTyE, _⟩ := Defeq.app_inv htyE
    obtain ⟨Dp, Bp, hfTyP, haTyP, _⟩ := Defeq.app_inv htyP
    have hfEq := ihf hσ hτPref hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hfE hfP hfTyE hfTyP
    have haEq := iha hτPref hτ hΓe hΓp hctx hsub hnp_le hparamVar hparamWF haE haP haTyE haTyP
    exact (Defeq.retype hEnvPub hΓp (app_typed_congr hfEq haEq).symm htyP).symm
  | @lam cb A B A' B' σ τ υ hrA hrB ihA ihB =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
    obtain ⟨Δ2, h2, _, _⟩ := ReplaceBodyAt.delta_spec hrB
    have hτPref : τ.1 <+: syn.registry := List.IsPrefix.trans ⟨Δ2, h2.symm⟩ hτ
    cases hrdE with | lam hAE hBE =>
    cases hrdP with | lam hAP hBP =>
    rename_i tE bE tP bP
    have hlf : ∀ {n : Nat}, liftFree (fun _ : Nat => (none : Option (Var n))) = (fun _ => none) := by
      intro n; funext w; simp [liftFree]
    rw [hlf] at hBE hBP
    simp only [Expr.subst] at htyE htyP ⊢
    obtain ⟨Be, hbTyE, hEqE⟩ := Defeq.lam_inv htyE hΓe
    obtain ⟨Bp, hbTyP, hEqP⟩ := Defeq.lam_inv htyP hΓp
    have ⟨_, hPiE⟩ := hEqE.right
    have ⟨⟨uDe, htSortE⟩, _⟩ := Defeq.forallE_inv hPiE
    have ⟨_, hPiP⟩ := hEqP.right
    have ⟨⟨uDp, htSortP⟩, ⟨uBp, hBSortP⟩⟩ := Defeq.forallE_inv hPiP
    have htEq := ihA hσ hτPref hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hAE hAP htSortE htSortP
    have hΓe' : bev.fe.expEnv[(Ξ_exp.snocVar tE).toCtx] ⊢ ok := hΓe.snoc ⟨uDe, htSortE⟩
    have hΓp' : bev.fe.pubEnv[(Ξ_pub.snocVar tP).toCtx] ⊢ ok := hΓp.snoc ⟨uDp, htSortP⟩
    have hctx' : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev (Ξ_exp.snocVar tE).toCtx) (Ξ_pub.snocVar tP).toCtx := by
      change CtxEquiv bev.fe.pubEnv
        ((restoreMapCtx P b syn bev Ξ_exp.toCtx).snoc (restoreMap P b syn bev (tE.subst Ξ_exp.letSubst)))
        (Ξ_pub.toCtx.snoc (tP.subst Ξ_pub.letSubst))
      exact .snoc hctx (TypeEq.ofDefEq (ctxEquiv_toLeft hctx htEq))
    have hsub' : SubstEquiv bev.fe.pubEnv (Ξ_pub.snocVar tP).toCtx
        (fun v => restoreMap P b syn bev ((Ξ_exp.snocVar tE).letSubst v)) (Ξ_pub.snocVar tP).letSubst := by
      intro v
      cases v using Fin.lastCases with
      | last => exact .inl (by simp [LocalTele.letSubst, Subst.lift_last, restoreMap, axMap])
      | cast w =>
        simp only [LocalTele.letSubst, Subst.lift_castSucc]
        have hwk : restoreMap P b syn bev ((Ξ_exp.letSubst w).wk) = (restoreMap P b syn bev (Ξ_exp.letSubst w)).wk :=
          (axMap_rename _ _ _ _).symm
        rw [hwk]
        rcases hsub w with heq | ⟨Tv, hdv⟩
        · exact .inl (congrArg Expr.wk heq)
        · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
    have hparamVar' : ∀ q : Fin bev.fe.np,
        (Ξ_pub.snocVar tP).letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩ := fun q => by
      have h1 : (⟨q.val, by omega⟩ : Var (bev.fe.np + (cb + 1))) = (⟨q.val, by omega⟩ : Var (bev.fe.np + cb)).castSucc :=
        Fin.ext rfl
      rw [h1]
      simp only [LocalTele.letSubst, Subst.lift_castSucc, hparamVar q]
      simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, show q.val < m by omega]
    have hparamWF' : bev.fe.pubEnv[(Ξ_pub.snocVar tP).toCtx] ⊢
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp b.types.length := fun q => by
      have h1 := Defeq.wk (tP.subst Ξ_pub.letSubst) (hparamWF q)
      have hwkV : (Expr.var ⟨q.val, by omega⟩ : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m).wk =
          .var ⟨q.val, by omega⟩ := by simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, show q.val < m by omega]
      have hwkT : (((bev.fe.paramsUp b.types.length).get q).subst
          (fun v : Fin bev.fe.np => (.var ⟨v.val, by omega⟩ : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m))).wk =
          ((bev.fe.paramsUp b.types.length).get q).subst
          (fun v : Fin bev.fe.np => (.var ⟨v.val, by omega⟩ : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length (m + 1))) := by
        simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]
        congr 1; funext v; simp [Subst.rename, Ren.wkFrom, show v.val < m by omega]
      rwa [hwkV, hwkT] at h1
    have hbEq : bev.fe.pubEnv[(Ξ_pub.snocVar tP).toCtx] ⊢
        restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift) ≡ bP.subst Ξ_pub.letSubst.lift : Bp :=
      ihB hτPref hτ hΓe' hΓp' hctx' hsub' (Nat.le_succ_of_le hnp_le) hparamVar' hparamWF' hBE hBP hbTyE hbTyP
    have hlamEq : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        .lam (restoreMap P b syn bev (tE.subst Ξ_exp.letSubst)) (restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift)) ≡
        .lam (tP.subst Ξ_pub.letSubst) (bP.subst Ξ_pub.letSubst.lift) : .forallE (tP.subst Ξ_pub.letSubst) Bp := by
      have h := Defeq.lamDF htEq.symm hBSortP (Defeq.snocConv htEq.symm hBSortP) hbEq.symm (Defeq.snocConv htEq.symm hbEq.symm)
      exact h.symm
    exact hEqP.symm.conv hlamEq
  | @pi cb A B A' B' σ τ υ hrA hrB ihA ihB =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
    obtain ⟨Δ2, h2, _, _⟩ := ReplaceBodyAt.delta_spec hrB
    have hτPref : τ.1 <+: syn.registry := List.IsPrefix.trans ⟨Δ2, h2.symm⟩ hτ
    cases hrdE with | pi hAE hBE =>
    cases hrdP with | pi hAP hBP =>
    rename_i tE bE tP bP
    have hlf : ∀ {n : Nat}, liftFree (fun _ : Nat => (none : Option (Var n))) = (fun _ => none) := by
      intro n; funext w; simp [liftFree]
    rw [hlf] at hBE hBP
    simp only [Expr.subst] at htyE htyP ⊢
    have ⟨⟨uDe, htSortE⟩, ⟨uBe, hbSortE⟩⟩ := Defeq.forallE_inv htyE
    have ⟨⟨uDp, htSortP⟩, ⟨uBp, hbSortP⟩⟩ := Defeq.forallE_inv htyP
    have htEq := ihA hσ hτPref hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hAE hAP htSortE htSortP
    have hΓe' : bev.fe.expEnv[(Ξ_exp.snocVar tE).toCtx] ⊢ ok := hΓe.snoc ⟨uDe, htSortE⟩
    have hΓp' : bev.fe.pubEnv[(Ξ_pub.snocVar tP).toCtx] ⊢ ok := hΓp.snoc ⟨uDp, htSortP⟩
    have hctx' : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev (Ξ_exp.snocVar tE).toCtx) (Ξ_pub.snocVar tP).toCtx := by
      change CtxEquiv bev.fe.pubEnv
        ((restoreMapCtx P b syn bev Ξ_exp.toCtx).snoc (restoreMap P b syn bev (tE.subst Ξ_exp.letSubst)))
        (Ξ_pub.toCtx.snoc (tP.subst Ξ_pub.letSubst))
      exact .snoc hctx (TypeEq.ofDefEq (ctxEquiv_toLeft hctx htEq))
    have hsub' : SubstEquiv bev.fe.pubEnv (Ξ_pub.snocVar tP).toCtx
        (fun v => restoreMap P b syn bev ((Ξ_exp.snocVar tE).letSubst v)) (Ξ_pub.snocVar tP).letSubst := by
      intro v
      cases v using Fin.lastCases with
      | last => exact .inl (by simp [LocalTele.letSubst, Subst.lift_last, restoreMap, axMap])
      | cast w =>
        simp only [LocalTele.letSubst, Subst.lift_castSucc]
        have hwk : restoreMap P b syn bev ((Ξ_exp.letSubst w).wk) = (restoreMap P b syn bev (Ξ_exp.letSubst w)).wk :=
          (axMap_rename _ _ _ _).symm
        rw [hwk]
        rcases hsub w with heq | ⟨Tv, hdv⟩
        · exact .inl (congrArg Expr.wk heq)
        · exact .inr ⟨Tv.wk, Defeq.wk _ hdv⟩
    have hparamVar' : ∀ q : Fin bev.fe.np,
        (Ξ_pub.snocVar tP).letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩ := fun q => by
      have h1 : (⟨q.val, by omega⟩ : Var (bev.fe.np + (cb + 1))) = (⟨q.val, by omega⟩ : Var (bev.fe.np + cb)).castSucc :=
        Fin.ext rfl
      rw [h1]
      simp only [LocalTele.letSubst, Subst.lift_castSucc, hparamVar q]
      simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, show q.val < m by omega]
    have hparamWF' : bev.fe.pubEnv[(Ξ_pub.snocVar tP).toCtx] ⊢
        (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp b.types.length := fun q => by
      have h1 := Defeq.wk (tP.subst Ξ_pub.letSubst) (hparamWF q)
      have hwkV : (Expr.var ⟨q.val, by omega⟩ : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m).wk =
          .var ⟨q.val, by omega⟩ := by simp [Expr.wk, Expr.wkFrom, Ren.wkFrom, show q.val < m by omega]
      have hwkT : (((bev.fe.paramsUp b.types.length).get q).subst
          (fun v : Fin bev.fe.np => (.var ⟨v.val, by omega⟩ : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m))).wk =
          ((bev.fe.paramsUp b.types.length).get q).subst
          (fun v : Fin bev.fe.np => (.var ⟨v.val, by omega⟩ : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length (m + 1))) := by
        simp only [Expr.wk, Expr.wkFrom, Expr.subst_rename]
        congr 1; funext v; simp [Subst.rename, Ren.wkFrom, show v.val < m by omega]
      rwa [hwkV, hwkT] at h1
    have hbEq : bev.fe.pubEnv[(Ξ_pub.snocVar tP).toCtx] ⊢
        restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift) ≡ bP.subst Ξ_pub.letSubst.lift : .sort uBp :=
      ihB hτPref hτ hΓe' hΓp' hctx' hsub' (Nat.le_succ_of_le hnp_le) hparamVar' hparamWF' hBE hBP hbSortE hbSortP
    have hpiEq : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        .forallE (restoreMap P b syn bev (tE.subst Ξ_exp.letSubst)) (restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift)) ≡
        .forallE (tP.subst Ξ_pub.letSubst) (bP.subst Ξ_pub.letSubst.lift) : .sort (uDp.imax uBp) := by
      have h := Defeq.forallEDF htEq.symm hbEq.symm (Defeq.snocConv htEq.symm hbEq.symm)
      exact h.symm
    exact (Defeq.retype hEnvPub hΓp hpiEq.symm htyP).symm
  | @letE cb A v B A' v' B' σ τ υ ω hrA hrv hrB ihA ihv ihB =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
    obtain ⟨Δ2, h2, _, _⟩ := ReplaceBodyAt.delta_spec hrv
    obtain ⟨Δ3, h3, _, _⟩ := ReplaceBodyAt.delta_spec hrB
    have hυPref : υ.1 <+: syn.registry := List.IsPrefix.trans ⟨Δ3, h3.symm⟩ hτ
    have hτPref : τ.1 <+: syn.registry := List.IsPrefix.trans ⟨Δ2, h2.symm⟩ hυPref
    cases hrdE with | letE hAE hvE hBE =>
    cases hrdP with | letE hAP hvP hBP =>
    rename_i tE vE bE tP vP bP
    have hlf : ∀ {n : Nat}, liftFree (fun _ : Nat => (none : Option (Var n))) = (fun _ => none) := by
      intro n; funext w; simp [liftFree]
    rw [hlf] at hBE hBP
    simp only [Expr.subst] at htyE htyP ⊢
    obtain ⟨rE, ⟨uTe, htSortE⟩, hvTyE, hbInstE, _⟩ := Defeq.letE_inv htyE hΓe
    obtain ⟨rP, ⟨uTp, htSortP⟩, hvTyP, hbInstP, hTEqP⟩ := Defeq.letE_inv htyP hΓp
    have htEq := ihA hσ hτPref hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hAE hAP htSortE htSortP
    have hvEq := ihv hτPref hυPref hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hvE hvP hvTyE hvTyP
    have hbSubE : bev.fe.expEnv[(Ξ_exp.snocLet tE vE).toCtx] ⊢ bE.subst (Ξ_exp.snocLet tE vE).letSubst : rE := by
      simpa [LocalTele.toCtx, LocalTele.letSubst, subst_lift_inst] using hbInstE
    have hbSubP : bev.fe.pubEnv[(Ξ_pub.snocLet tP vP).toCtx] ⊢ bP.subst (Ξ_pub.snocLet tP vP).letSubst : rP := by
      simpa [LocalTele.toCtx, LocalTele.letSubst, subst_lift_inst] using hbInstP
    have hsub' : SubstEquiv bev.fe.pubEnv (Ξ_pub.snocLet tP vP).toCtx
        (fun w => restoreMap P b syn bev ((Ξ_exp.snocLet tE vE).letSubst w)) (Ξ_pub.snocLet tP vP).letSubst := by
      intro w
      cases w using Fin.lastCases with
      | last =>
        simp only [LocalTele.toCtx, LocalTele.letSubst, Subst.extend_last]
        exact .inr ⟨tP.subst Ξ_pub.letSubst, hvEq⟩
      | cast u =>
        simp only [LocalTele.toCtx, LocalTele.letSubst, Subst.extend_castSucc]
        exact hsub u
    have hparamVar' : ∀ q : Fin bev.fe.np,
        (Ξ_pub.snocLet tP vP).letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩ := fun q => by
      have h1 : (⟨q.val, by omega⟩ : Var (bev.fe.np + (cb + 1))) = (⟨q.val, by omega⟩ : Var (bev.fe.np + cb)).castSucc :=
        Fin.ext rfl
      rw [h1]
      simp only [LocalTele.letSubst, Subst.extend_castSucc]
      exact hparamVar q
    have hbEq : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        restoreMap P b syn bev (bE.subst (Ξ_exp.letSubst.extend (vE.subst Ξ_exp.letSubst))) ≡
        bP.subst (Ξ_pub.letSubst.extend (vP.subst Ξ_pub.letSubst)) : rP :=
      ihB hυPref hτ hΓe hΓp hctx hsub' hnp_le hparamVar' hparamWF hBE hBP hbSubE hbSubP
    have ⟨ur, hrSort⟩ := hbEq.regular
    have hinstE : restoreMap P b syn bev (bE.subst (Ξ_exp.letSubst.extend (vE.subst Ξ_exp.letSubst))) =
        ((restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift)).inst (restoreMap P b syn bev (vE.subst Ξ_exp.letSubst))) := by
      rw [← subst_lift_inst]
      simp only [restoreMap, axMap_inst]
    rw [hinstE] at hbEq
    have hbInst2 : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        (restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift)).inst (restoreMap P b syn bev (vE.subst Ξ_exp.letSubst)) : rP :=
      hbEq.left
    have hzE : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        .letE (restoreMap P b syn bev (tE.subst Ξ_exp.letSubst))
          (restoreMap P b syn bev (vE.subst Ξ_exp.letSubst))
          (restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift)) ≡
        (restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift)).inst (restoreMap P b syn bev (vE.subst Ξ_exp.letSubst)) : rP :=
      Defeq.zeta htEq.left (Defeq.defeqDF htEq.symm hvEq.left) hrSort hbInst2
    have hzP : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        .letE (tP.subst Ξ_pub.letSubst) (vP.subst Ξ_pub.letSubst) (bP.subst Ξ_pub.letSubst.lift) ≡
        (bP.subst Ξ_pub.letSubst.lift).inst (vP.subst Ξ_pub.letSubst) : rP :=
      Defeq.zeta htSortP hvTyP hrSort hbInstP
    have hbInstEq : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
        (restoreMap P b syn bev (bE.subst Ξ_exp.letSubst.lift)).inst (restoreMap P b syn bev (vE.subst Ξ_exp.letSubst)) ≡
        (bP.subst Ξ_pub.letSubst.lift).inst (vP.subst Ξ_pub.letSubst) : rP := by
      simpa [subst_lift_inst] using hbEq
    exact hTEqP.symm.conv ((hzE.trans hbInstEq).trans hzP.symm)
  | @proj cb nm idx s s' σ τ hrs ihs =>
    intro m Ξ_exp Ξ_pub x' x T_exp T_pub hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
    let p := b.types.length
    let r := syn.registry.length
    let ℓ₀ := syn.universes.length
    let prePub := famAxPrefix P.ζ ℓ₀ p
    let prePubEnv := axEnvPrefix P.E (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)
    have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
    have hheadComp : ∀ {ζ₁ ζ₂ ζ₃ : Sigs} (p₁ : ζ₁ ⟶ ζ₂) (p₂ : ζ₂ ⟶ ζ₃) {sig : Sig} (η : Head ζ₁ sig),
        η.map (p₁ ≫ p₂) = (η.map p₁).map p₂ := by
      intro ζ₁ ζ₂ ζ₃ p₁ p₂ sig η; induction p₂ with | refl => rfl | step _ ih => exact congrArg Head.there ih
    cases hrdE with
    | @proj ιE ηE _ _ _ _ _ _ _ sE sSortE cE hiE lsE vE psE fieldIdxE dE
        hcoE hdecE hcE hltE hfiE hsE hsTyE _ hgpE =>
      cases hrdP with
      | @proj ιP ηP _ _ _ _ _ _ _ sP sSortP cP hiP lsP vP psP fieldIdxP dP
          hcoP hdecP hcP hltP hfiP hsP hsTyP _ hgpP =>
        rcases expAxRoles_coord_of_pub P b syn bev hcoP with
          ⟨rc₀, hrc₀, hrcPub, hcoE'⟩ | ⟨_, _, hrcPub, _⟩
        · cases rc₀ with
          | ind η₀ s₀ =>
            cases hrcPub
            rw [hcoE'] at hcoE; cases hcoE
            obtain ⟨η₁, d₀, hηEq, hd₀, hdecE_eq⟩ := axRoles_indDecor_reflect (p + r) (Nat.le_refl (p + r)) hdecE
            have hpreExpSigs : (axEnvPrefix P.E bev.fe.A (p + r) (Nat.le_refl (p + r))).sigs =
                famAxPrefix P.ζ ℓ₀ (p + r) := axEnvPrefix_sigs P.E bev.fe.A (p + r) (Nat.le_refl (p + r))
            have hη01 : η₀ = η₁ := head_map_famAxPrefix_inj (p + r) (by rwa [hpreExpSigs] at hηEq)
            subst hη01; subst hdecE_eq
            have hextPub := axRoles_extends P.ρ (fun s' : Fin p => bev.fe.A (Fin.castAdd r s'))
              (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
              (fun s' => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s')))
              p (Nat.le_refl p)
            have hdecP_eq0 := hextPub.indDecor_mono η₀ d₀ hd₀
            have hdecP_eq : dP = (congrArg (Head.map · η₀) hprePubSigs ▸ (d₀.map prePubEnv)) := by
              have h1 : (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor (η₀.map prePubEnv.sigs) =
                  some (d₀.map prePubEnv) := hdecP_eq0
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ p) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.pubEnv ηA),
                  (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor ηA = some d →
                  (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh).indDecor ηB = some (he ▸ d) := by
                intro _ _ he _ h; subst he; exact h
              have h2 := htr (congrArg (Head.map · η₀) hprePubSigs) (d₀.map prePubEnv) h1
              rw [hdecP] at h2; exact Option.some.inj h2
            have hcEq : cP = cE := hcE cP
            subst hcEq
            have hhiEq : hiE = hiP := Subsingleton.elim hiE hiP
            subst hhiEq
            have hpermEq : (hηEq ▸ (d₀.map (axEnvPrefix P.E bev.fe.A (p + r) (Nat.le_refl (p + r))))).ctorPerm (.inl sSortE) cP =
                d₀.ctorPerm (.inl sSortE) cP := by
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ (p + r)) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.expEnv ηB), (he ▸ d).ctorPerm (.inl sSortE) cP = d.ctorPerm (.inl sSortE) cP := by
                intro _ _ he _; subst he; rfl
              exact htr hηEq _
            have hpermP : dP.ctorPerm (.inl sSortE) cP = d₀.ctorPerm (.inl sSortE) cP := by
              rw [hdecP_eq]
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ p) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.pubEnv ηA), (he ▸ d).ctorPerm (.inl sSortE) cP = d.ctorPerm (.inl sSortE) cP := by
                intro _ _ he _; subst he; rfl
              simpa only [IndBlockDecor.map] using htr (congrArg (Head.map · η₀) hprePubSigs) (d₀.map prePubEnv)
            have hfiEq : fieldIdxE = fieldIdxP := by rw [hfiE, hfiP, hpermEq, hpermP]
            subst hfiEq
            have hsrcEq : (hηEq ▸ (d₀.map (axEnvPrefix P.E bev.fe.A (p + r) (Nat.le_refl (p + r))))).srcFields (.inl sSortE) cP =
                (d₀.srcFields (.inl sSortE) cP).map (famAxPrefix P.ζ ℓ₀ (p + r)) := by
              have htr : ∀ {ηA ηB : Head (famAxSigs P.ζ ℓ₀ (p + r)) (.inductive ιE)} (he : ηA = ηB)
                  (d : IndBlockDecor bev.fe.expEnv ηB), (he ▸ d).srcFields (.inl sSortE) cP = d.srcFields (.inl sSortE) cP := by
                intro _ _ he _; subst he; rfl
              rw [htr hηEq]; simp only [IndBlockDecor.map, hpreExpSigs]
            have hseedExp : Head.map (axPre P.pre bev.fe.A (p + r) (Nat.le_refl (p + r))).sigs
                (Head.here : Head punitSigs (.inductive PUnit.sig)) =
                (Head.here.map P.pre.sigs).map (famAxPrefix P.ζ ℓ₀ (p + r)) := by
              have h1 : (axPre P.pre bev.fe.A (p + r) (Nat.le_refl (p + r))).sigs =
                  P.pre.sigs ≫ famAxPrefix P.ζ ℓ₀ (p + r) := by
                rw [← hpreExpSigs]; exact sigsPrefix_eq _ _
              rw [h1]; exact hheadComp _ _ _
            have hseedPub : Head.map (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs
                (Head.here : Head punitSigs (.inductive PUnit.sig)) =
                (Head.here.map P.pre.sigs).map prePub := by
              have h1 : (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs =
                  P.pre.sigs ≫ prePub := by
                rw [← hprePubSigs]; exact sigsPrefix_eq _ _
              rw [h1]; exact hheadComp _ _ _
            rw [canonicalProjTerm_subst] at htyE htyP ⊢
            -- Rewrite `restoreMap` of the LHS `canonicalProjTerm`!
            have hcanEq : restoreMap P b syn bev
                (canonicalProjTerm bev.fe.expEnv (η₀.map (famAxPrefix P.ζ ℓ₀ (p + r)))
                  (Head.map (axPre P.pre bev.fe.A (p + r) (Nat.le_refl (p + r))).sigs Head.here)
                  sSortE cP hiE lsE vE (fun q => (psE q).subst Ξ_exp.letSubst) fieldIdxE (sE.subst Ξ_exp.letSubst)) =
                canonicalProjTerm bev.fe.pubEnv (η₀.map prePub)
                  (Head.map (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs Head.here)
                  sSortE cP hiE lsE vE (fun q => restoreMap P b syn bev ((psE q).subst Ξ_exp.letSubst))
                  fieldIdxE (restoreMap P b syn bev (sE.subst Ξ_exp.letSubst)) := by
              rw [hseedExp, hseedPub]
              have h1 := axMap_canonicalProjTerm (E₀ := P.E) (E₁ := bev.fe.pubEnv) (pre := prePubEnv)
                (target := restoreTerm P b syn bev) (A := bev.fe.A)
                η₀ (Head.here.map P.pre.sigs) sSortE cP hiE lsE vE
                (fun q => (psE q).subst Ξ_exp.letSubst) fieldIdxE (sE.subst Ξ_exp.letSubst)
              simpa only [restoreMap, hprePubSigs] using h1
            rw [hcanEq]
            -- Get `hsEq` by IH and compare `lsE = lsP`, `psE ≡ psP` via `Defeq.ind_inj`!
            obtain ⟨hpsP_sub, hsP_sub⟩ := canonicalProjTerm_typing_inv hEnvPub htyP
            have hsEq := ihs hσ hτ hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hsE hsP hsTyE hsP_sub
            have hsRestTy : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ restoreMap P b syn bev (sE.subst Ξ_exp.letSubst) :
                .ind (η₀.map prePub) sSortE lsE (fun q => restoreMap P b syn bev ((psE q).subst Ξ_exp.letSubst)) hiE.elim := by
              have h1 := ctxEquiv_toRight hctx (restoreMap_defeq P b syn bev hlay hsTyE)
              have h2 : restoreMap P b syn bev
                  (.ind (η₀.map (famAxPrefix P.ζ ℓ₀ (p + r))) sSortE lsE (fun q => (psE q).subst Ξ_exp.letSubst) hiE.elim) =
                  .ind (η₀.map prePub) sSortE lsE (fun q => restoreMap P b syn bev ((psE q).subst Ξ_exp.letSubst)) hiE.elim := by
                simp only [restoreMap, axMap, p, r, ℓ₀, prePub, unstepFamAxHead_base]
                congr 1; funext j; exact hiE.elim j
              rwa [h2] at h1
            have hindTEq : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
                .ind (η₀.map prePub) sSortE lsP (fun q => (psP q).subst Ξ_pub.letSubst) hiE.elim ≡
                .ind (η₀.map prePub) sSortE lsE (fun q => restoreMap P b syn bev ((psE q).subst Ξ_exp.letSubst)) hiE.elim typ :=
              Defeq.uniqTy hEnvPub hΓp hsEq.left hsRestTy
            obtain ⟨_, hindDefEq⟩ := hindTEq.sort_uniq hEnvPub hΓp
            have hindSortP : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
                .ind (η₀.map prePub) sSortE lsP (fun q => (psP q).subst Ξ_pub.letSubst) hiE.elim :
                .sort (bev.fe.pubEnv.get (η₀.map prePub)).block.level{lsP} :=
              Defeq.indDF hpsP_sub (fun i => hiE.elim i)
            have hindDefEq' := Defeq.retype hEnvPub hΓp hindDefEq hindSortP
            obtain ⟨hlsEq, hpsRawEq, _⟩ := Defeq.ind_inj hEnvPub hΓp hindDefEq'
            subst hlsEq
            -- Match `vE = vP` via `telescopeProjOK_descend_axEnv` + `GenericProjOK.level_unique`!
            rw [hseedExp, hsrcEq, hpermEq] at hgpE
            have hgp0 : TelescopeProjOK P.E η₀ (Head.here.map P.pre.sigs) sSortE cP hiE lsP vE
                (d₀.ctorPerm (.inl sSortE) cP) (d₀.srcFields (.inl sSortE) cP) ⟨idx, hltE⟩ :=
              telescopeProjOK_descend_axEnv bev.fe (punitHead_block P) hgpE
            have hgpE_pub : GenericProjOK bev.fe.pubEnv (η₀.map prePub)
                (Head.map (axPre P.pre (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)).sigs Head.here)
                sSortE cP hiE lsP vE (splitFields ((dP.ctorPerm (.inl sSortE) cP).toMeta ⟨idx, hltE⟩)) := by
              rw [hseedPub, hpermP]
              simpa only [hprePubSigs] using hgp0.1.map prePubEnv
            have hvEq : vE = vP := (hfiP ▸ hgpE_pub).level_unique hEnvPub (hfiP ▸ hgpP.1)
            subst hvEq
            have hpsCongr : ∀ q, bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
                (psP q).subst Ξ_pub.letSubst ≡ restoreMap P b syn bev ((psE q).subst Ξ_exp.letSubst) :
                (bev.fe.pubEnv.get (η₀.map prePub)).block.paramType lsP (fun q' => (psP q').subst Ξ_pub.letSubst) q := fun q => by
              obtain ⟨_, hpEq⟩ := hpsRawEq q
              exact Defeq.retype hEnvPub hΓp hpEq (hpsP_sub q)
            have hcongr := (hfiP ▸ hgpP.1).congr hEnvPub hpsCongr hsEq.symm
            rw [canonicalProjTerm_subst]
            exact (Defeq.retype hEnvPub hΓp hcongr htyP).symm
          | _ => cases hrcPub
        · cases hrcPub

/-- **S2 in `DefeqNoRec` (`replaceBody_extMap_defeqNoRec`):**
transport `replaceBody_restore_defeq` along `primMap` to relate `extMap` and `primMap` in `DefeqNoRec`! -/
theorem replaceBody_extMap_defeqNoRec {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    {cb m : Nat} {e out : DExpr SessionHead}
    {σ τ : Leap.SessionTheory.RunState SessionHead Name}
    (hrb : ReplaceBodyAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
      sessionLitSupport b.params (syn.universes.map .param) cb e σ out τ)
    (hσ : σ.1 <+: syn.registry) (hτ : τ.1 <+: syn.registry)
    {Ξ_exp : LocalTele (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + cb) m}
    {Ξ_pub : LocalTele (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + cb) m}
    {x' : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length (bev.fe.np + cb)}
    {x : Expr (famAxSigs P.ζ syn.universes.length b.types.length)
      syn.universes.length (bev.fe.np + cb)}
    {T_exp : Expr (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length))
      syn.universes.length m}
    {T_pub : Expr (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length m}
    (hΓe : bev.fe.expEnv[Ξ_exp.toCtx] ⊢ ok)
    (hΓp : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ ok)
    (hctx : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev Ξ_exp.toCtx) Ξ_pub.toCtx)
    (hsub : SubstEquiv bev.fe.pubEnv Ξ_pub.toCtx
      (fun v => restoreMap P b syn bev (Ξ_exp.letSubst v)) Ξ_pub.letSubst)
    (hnp_le : bev.fe.np ≤ m)
    (hparamVar : ∀ q : Fin bev.fe.np, Ξ_pub.letSubst ⟨q.val, by omega⟩ = .var ⟨q.val, by omega⟩)
    (hparamWF : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp b.types.length)
    (hrdE : Reads bev.fe.expEnv .all
      (expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh)
      syn.universes bev.universes_nodup Ξ_exp (fun _ => none) (dexprToTerm bev.priv out) x')
    (hrdP : Reads bev.fe.pubEnv .all (pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh)
      syn.universes bev.universes_nodup Ξ_pub (fun _ => none) (dexprToTerm bev.priv e) x)
    (htyE : bev.fe.expEnv[Ξ_exp.toCtx] ⊢ x'.subst Ξ_exp.letSubst : T_exp)
    (htyP : bev.fe.pubEnv[Ξ_pub.toCtx] ⊢ x.subst Ξ_pub.letSubst : T_pub) :
    (P.E.snoc (.inductive (blockOf P b syn bev)))[primMapCtx P b syn bev Ξ_pub.toCtx] ⊢[.noRec]
      extMap P b syn bev (x'.subst Ξ_exp.letSubst) ≡
      primMap P b syn bev (x.subst Ξ_pub.letSubst) :
      primMap P b syn bev T_pub := by
  have h1 := replaceBody_restore_defeq P b syn bev hlay hrb hσ hτ
    hΓe hΓp hctx hsub hnp_le hparamVar hparamWF hrdE hrdP htyE htyP
  have h2 := primMap_defeq P b syn bev h1
  rwa [primMap_restoreMap_eq_extMap P b syn bev] at h2

end S2

/-! ### 4. **S3**: Whole-body field telescope coherence (`prim_ctxEquivNoRec`, `aux_ctxEquivNoRec`,
and auxiliary field exchange `aux_toPos_substWF` / `aux_toPos_entry_typeEq`) -/

section S3

variable (P : Pred) (b : BlockDecl) (syn : BlockSyn b) (bev : BlockEv P b syn)

/-- Syntactic injectivity of `Ctx.pi` for two contexts of the same arity. -/
theorem ctx_pi_eq_inj {ζ : Sigs} {ℓ a : Nat} :
    ∀ {b : Nat} {Δ₁ Δ₂ : Ctx ζ ℓ a b} {r₁ r₂ : Expr ζ ℓ b},
      Δ₁.pi r₁ = Δ₂.pi r₂ → Δ₁ = Δ₂ ∧ r₁ = r₂ := by
  intro b Δ₁
  induction Δ₁ with
  | nil =>
    intro Δ₂ r₁ r₂ h
    cases Δ₂ with
    | nil => exact ⟨rfl, h⟩
    | snoc Δ₂' _ => exact absurd (tele_le_end_rt Δ₂') (Nat.not_succ_le_self _)
  | snoc Δ₁' A₁ ih =>
    intro Δ₂ r₁ r₂ h
    cases Δ₂ with
    | nil => exact absurd (tele_le_end_rt Δ₁') (Nat.not_succ_le_self _)
    | snoc Δ₂' A₂ =>
      change Ctx.pi (.forallE A₁ r₁) Δ₁' = Ctx.pi (.forallE A₂ r₂) Δ₂' at h
      obtain ⟨hΔ, hF⟩ := ih h
      injection hF with _ hA hr
      subst hΔ; subst hA; subst hr
      exact ⟨rfl, rfl⟩

private theorem ctx_pi_subst {ζ : Sigs} {ℓ m n : Nat} (σ : Subst ζ ℓ m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (B : Expr ζ ℓ (m + k)),
      (Δ.pi B).subst σ = (Ctx.substN σ k Δ).pi (B.subst (σ.liftN k)) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => intro _; rfl
  | snoc k Δ A ih =>
    intro B
    change (Ctx.pi (.forallE A B) Δ).subst σ =
      Ctx.pi (.forallE (A.subst (σ.liftN k)) (B.subst ((σ.liftN k).lift))) (Ctx.substN σ k Δ)
    rw [ih (.forallE A B)]
    rfl

private theorem axMap_subst_liftN {ζ₀ ζ₁ : Sigs} {ℓ₀ k' ℓ m n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (f : Fin k' → ∀ {ℓ'}, (Param ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (σ : Subst (famAxSigs ζ₀ ℓ₀ k') ℓ m n) :
    ∀ (k : Nat) (v : Var (m + k)),
      axMap pre f (σ.liftN k v) = Subst.liftN (fun w => axMap pre f (σ w)) k v
  | 0, _ => rfl
  | k + 1, v => by
    cases v using Fin.lastCases with
    | last =>
      change axMap pre f ((σ.liftN k).lift (Fin.last (m + k))) =
        (Subst.liftN (fun w => axMap pre f (σ w)) k).lift (Fin.last (m + k))
      rw [Subst.lift_last, Subst.lift_last]; rfl
    | cast v =>
      change axMap pre f ((σ.liftN k).lift v.castSucc) =
        (Subst.liftN (fun w => axMap pre f (σ w)) k).lift v.castSucc
      rw [Subst.lift_castSucc, Subst.lift_castSucc, axMap_wk, axMap_subst_liftN pre f σ k v]

private theorem axMapCtx_substN {ζ₀ ζ₁ : Sigs} {ℓ₀ k' ℓ m n : Nat} (pre : ζ₀ ⟶ ζ₁)
    (f : Fin k' → ∀ {ℓ'}, (Param ℓ₀ → Level ℓ') → Expr ζ₁ ℓ' 0)
    (σ : Subst (famAxSigs ζ₀ ℓ₀ k') ℓ m n) :
    ∀ (k : Nat) (Δ : Ctx (famAxSigs ζ₀ ℓ₀ k') ℓ m (m + k)),
      axMapCtx pre f (Ctx.substN σ k Δ) =
        Ctx.substN (fun v => axMap pre f (σ v)) k (axMapCtx pre f Δ) := by
  intro k Δ
  induction Δ using Tele.addInduction with
  | nil => rfl
  | snoc k Δ t ih =>
    change (axMapCtx pre f (Ctx.substN σ k Δ)).snoc (axMap pre f (t.subst (σ.liftN k))) =
      (Ctx.substN (fun v => axMap pre f (σ v)) k (axMapCtx pre f Δ)).snoc
        ((axMap pre f t).subst (Subst.liftN (fun v => axMap pre f (σ v)) k))
    rw [ih, ← axMap_subst]
    congr 1; congr 1
    funext v; exact axMap_subst_liftN pre f σ k v

private theorem ctx_get_substN_right {ζ : Sigs} {ℓ m n : Nat}
    (Γ₂ : Ctx ζ ℓ 0 n) (Γ₁ : Ctx ζ ℓ 0 m) (σ : Subst ζ ℓ m n) :
    ∀ {k : Nat} (Δ : Ctx ζ ℓ m (m + k)) (j : Fin k),
      (Γ₂ ++ Ctx.substN σ k Δ).get ⟨n + j.val, by omega⟩ =
        ((Γ₁ ++ Δ).get ⟨m + j.val, by omega⟩).subst (σ.liftN k)
  | 0, .nil, j => j.elim0
  | k + 1, .snoc Δ A, j => by
    cases j using Fin.lastCases with
    | last =>
      have h1 : (⟨n + (Fin.last k).val, by simp⟩ : Var (n + (k + 1))) = Fin.last (n + k) := Fin.ext (by simp)
      have h2 : (⟨m + (Fin.last k).val, by simp⟩ : Var (m + (k + 1))) = Fin.last (m + k) := Fin.ext (by simp)
      rw [h1, h2]
      change ((Γ₂ ++ Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k))).get (Fin.last (n + k)) =
        (((Γ₁ ++ Δ).snoc A).get (Fin.last (m + k))).subst ((σ.liftN k).lift)
      rw [Ctx.get_last, Ctx.get_last, Expr.wk_subst_lift]
    | cast j =>
      have h1 : (⟨n + j.castSucc.val, by omega⟩ : Var (n + (k + 1))) =
          (⟨n + j.val, by omega⟩ : Var (n + k)).castSucc := Fin.ext (by simp)
      have h2 : (⟨m + j.castSucc.val, by omega⟩ : Var (m + (k + 1))) =
          (⟨m + j.val, by omega⟩ : Var (m + k)).castSucc := Fin.ext (by simp)
      rw [h1, h2]
      change ((Γ₂ ++ Ctx.substN σ k Δ).snoc (A.subst (σ.liftN k))).get (⟨n + j.val, by omega⟩ : Var (n + k)).castSucc =
        (((Γ₁ ++ Δ).snoc A).get (⟨m + j.val, by omega⟩ : Var (m + k)).castSucc).subst ((σ.liftN k).lift)
      rw [Ctx.get_snoc _ _ _ (by simp; omega), Ctx.get_snoc _ _ _ (by simp; omega)]
      simp only [Fin.castLT_castSucc]
      rw [ctx_get_substN_right Γ₂ Γ₁ σ Δ j, Expr.wk_subst_lift]

theorem restoreMap_ctxEquiv {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs) {ℓ : Nat} :
    ∀ {n : Nat}
      {Γ₁ Γ₂ : Ctx (famAxSigs P.ζ syn.universes.length (b.types.length + syn.registry.length)) ℓ 0 n},
      CtxEquiv bev.fe.expEnv Γ₁ Γ₂ →
      CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev Γ₁) (restoreMapCtx P b syn bev Γ₂)
  | 0, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc h ht =>
    .snoc (restoreMap_ctxEquiv hlay h) (restoreMap_typeEq P b syn bev hlay ht)

private theorem ctxEquiv_left_ok_rt {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ₁ Γ₂ : Ctx ζ ℓ 0 n}, CtxEquiv E Γ₁ Γ₂ → E[Γ₁] ⊢ ok
  | 0, .nil, .nil, .nil => .nil
  | _ + 1, .snoc _ _, .snoc _ _, .snoc h hA => (ctxEquiv_left_ok_rt h).snoc hA.left

/-- `CtxEquiv` from entrywise `teleTake`/`teleAt` conversion of two closed contexts of length `k`. -/
theorem cparams_ctxEquiv {ζ : Sigs} {E : Env ζ} {ℓ : Nat}
    {k : Nat} {Γ₁ Γ₀ : Ctx ζ ℓ 0 k} {u : Fin k → Level ℓ}
    (hconv : ∀ q : Fin k, E[teleTake (closedTele Γ₀) q q.isLt.le] ⊢
      teleAt (closedTele Γ₁) q ≡ teleAt (closedTele Γ₀) q : .sort (u q)) :
    CtxEquiv E Γ₁ Γ₀ := by
  have haux : ∀ (m : Nat) (hm : m ≤ k),
      CtxEquiv E (teleTake (closedTele Γ₁) m hm) (teleTake (closedTele Γ₀) m hm) := by
    intro m
    induction m with
    | zero => intro _; rw [teleTake_zero, teleTake_zero]; exact .nil
    | succ m ih =>
      intro hm
      have hprev := ih (Nat.le_of_succ_le hm)
      let q : Fin k := ⟨m, hm⟩
      rw [teleTake_succ (closedTele Γ₁) q, teleTake_succ (closedTele Γ₀) q]
      exact .snoc hprev (TypeEq.ofDefEq (ctxEquiv_toLeft hprev (hconv q)))
  have hcast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G₁ G₂ : Ctx ζ ℓ 0 n₁),
      CtxEquiv E (G₁.castEnd hn) (G₂.castEnd hn) → CtxEquiv E G₁ G₂ := by
    intro _ _ hn _ _ hc; subst hn; exact hc
  exact hcast (Nat.zero_add k).symm Γ₁ Γ₀ (by simpa [closedTele, teleTake_full] using haux k (Nat.le_refl k))

/-- **S3 (primary) in `fe.pubEnv` (`prim_restore_ctxEquiv`):**
for every primary sort `s` and constructor `c`, `restoreMapCtx ev.Φ` is context-equivalent to
`pubEv.W` over `bev.fe.paramsUp p`, and `restoreMap` of `ev`'s return type converts to `pubEv`'s return type! -/
theorem prim_restore_ctxEquiv {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin ((b.types[s]).ctors.length)) :
    let p := b.types.length
    let r := syn.registry.length
    let ev := bev.ctor (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))
    let pubEv := bev.pubCtor s c
    let hnf : ev.nf = pubEv.nf := (bev.nf_eq s c).symm
    let evRet : Expr (famAxSigs P.ζ syn.universes.length (p + r)) syn.universes.length (bev.fe.np + ev.nf) :=
      (Leap.SessionTheory.famAxConst P.ζ syn.universes.length (p + r) (Fin.castAdd r s)).apps
        (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)
    CtxEquiv bev.fe.pubEnv
      (bev.fe.paramsUp p ++ restoreMapCtx P b syn bev ev.Φ)
      (bev.fe.paramsUp p ++ pubEv.W.castEnd (congrArg (bev.fe.np + ·) hnf.symm)) ∧
    (bev.fe.pubEnv[bev.fe.paramsUp p ++ restoreMapCtx P b syn bev ev.Φ] ⊢
      restoreMap P b syn bev evRet ≡
      (((Leap.SessionTheory.famAxConst P.ζ syn.universes.length p s).apps
        (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW)).rename
        (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm))) typ) := by
  intro p r ev pubEv hnf evRet
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  let ℓ₀ := syn.universes.length
  let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
  let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
  let prePub := famAxPrefix P.ζ ℓ₀ p
  let prePubEnv := axEnvPrefix P.E (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)
  have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
  have hΓpParams : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := by
    have htele := bev.fe.params_wf.map prePubEnv
    simpa [FormerEv.paramsUp, hprePubSigs] using htele.appendCtxWF .nil
  have hPubCparams : CtxEquiv bev.fe.pubEnv pubEv.cparams (bev.fe.paramsUp p) :=
    cparams_ctxEquiv pubEv.cparams_conv
  have hΓpC : bev.fe.pubEnv[pubEv.cparams] ⊢ ok := ctxEquiv_left_ok_rt hPubCparams
  have hparamsRest : restoreMapCtx P b syn bev (bev.fe.paramsUp (p + r)) = bev.fe.paramsUp p := by
    simp only [restoreMapCtx, FormerEv.paramsUp]
    have h := axMapCtx_of_prefix (famAxPrefix P.ζ ℓ₀ p) (restoreTerm P b syn bev) bev.fe.params
    simpa [p, r, ℓ₀] using h
  -- Obtain the whole-body type equality `restoreMap (ev.Φ.pi evRet) ≡ pubEv.W.pi pubRet` in `fe.pubEnv[bev.fe.paramsUp p]`!
  let pubRet : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ (bev.fe.np + pubEv.nf) :=
    (Leap.SessionTheory.famAxConst P.ζ ℓ₀ p s).apps
      (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) pubEv.isW)
  have hBodyEq : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      restoreMap P b syn bev (ev.Φ.pi evRet) ≡ pubEv.W.pi pubRet typ := by
    by_cases hreg : syn.registry = []
    · -- Flat block (`syn.registry = []`): `syn.expandedRoot = (syn.pubRoot s c).toOpen`!
      have hexpRoot := (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
        (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).1 hreg
      have hpubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
      have hrootEq : OpenTerm.close bev.priv (syn.expandedRoot (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))) =
          syn.pubRoot s c := by
        have hs' : (b.types[(Fin.castAdd r s).val]?).bind (·.ctors[(c.cast (bev.dims_prim_ctors s)).val]?) =
            some ((b.types[s]).ctors[c]) := by
          simp [Fin.castAdd]
        rw [hs'] at hexpRoot
        have h1 : syn.expandedRoot (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s)) =
            ((b.types[s]).ctors[c]).sig.type.toOpen := (Option.some.inj hexpRoot).symm
        rw [h1, ← hpubRoot]
        exact OpenTerm.close_toOpen bev.priv (syn.pubRoot s c)
      have hrdE0 := (bev.reads.1.2.2.2 (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).1
      rw [hrootEq] at hrdE0
      have hrdP0 := (bev.reads.1.2.2.1 s c).1
      have h0 : bev.fe.pubEnv[.nil] ⊢ restoreMap P b syn bev ev.ty ≡ pubEv.ty : .sort pubEv.uTy := by
        have hfe : (Fin.elim0 : Subst (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 0) = Subst.id := funext fun v => v.elim0
        have hfeE : (Fin.elim0 : Subst (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ 0 0) = Subst.id := funext fun v => v.elim0
        have h := restore_reads_equiv_gen P b syn bev hlay (Ξ_exp := .nil) (Ξ_pub := .nil)
          .nil .nil (fun v => v.elim0) hrdE0 hrdP0 (by simpa [LocalTele.toCtx, LocalTele.letSubst, hfe, Expr.subst_id] using pubEv.ty_typed)
        simpa [LocalTele.toCtx, LocalTele.letSubst, hfe, hfeE, Expr.subst_id] using h
      have hevConvRest : bev.fe.pubEnv[.nil] ⊢
          (bev.fe.paramsUp p).pi (restoreMap P b syn bev (ev.Φ.pi evRet)) ≡ restoreMap P b syn bev ev.ty typ := by
        have h1 := restoreMap_typeEq P b syn bev hlay (TypeEq.ofDefEq ev.ty_conv.symm)
        have h2 : restoreMap P b syn bev ((bev.fe.paramsUp (p + r) ++ ev.Φ).pi evRet) =
            (bev.fe.paramsUp p).pi (restoreMap P b syn bev (ev.Φ.pi evRet)) := by
          rw [tele_append_pi, restoreMap, axMap_pi, ← restoreMapCtx, hparamsRest]; rfl
        rwa [h2] at h1
      have hEqPi : bev.fe.pubEnv[.nil] ⊢
          (bev.fe.paramsUp p).pi (restoreMap P b syn bev (ev.Φ.pi evRet)) ≡
          pubEv.cparams.pi (pubEv.W.pi pubRet) typ := by
        have h2 : pubEv.ty = pubEv.cparams.pi (pubEv.W.pi pubRet) := by
          rw [pubEv.ty_shape, tele_append_pi]
        exact hevConvRest.trans (by rw [← h2]; exact TypeEq.ofDefEq h0)
      have ⟨_, hcod⟩ := pi_typeEq_inj hEnvPub .nil .nil hEqPi
      simpa [Tele.nil_append] using hcod
    · -- Nested block (`syn.registry ≠ []`): use `ReplaceQueueAt.full_spec` + `reads_peelPis` + `replaceBody_restore_defeq`!
      have hqueue := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hseeds := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      have hqSpec := (ReplaceQueueAt.full_spec hqueue).2.2.1
      have hsSeeds : s.val < syn.seeds.length := by rw [← hseeds.length_eq]; exact s.isLt
      obtain ⟨hoOut, σc, τc, hσc, hτc, hct⟩ := hqSpec s.val hsSeeds
      have hseedsRel := List.forall₂_iff_get.mp hseeds |>.2 s.val s.isLt hsSeeds
      simp only [List.get_eq_getElem] at hseedsRel
      have hcSeeds : c.val < (syn.seeds[s.val]'hsSeeds).length := by
        rw [← hseedsRel.length_eq]; exact c.isLt
      have hcOut : c.val < (syn.outss[s.val]'hoOut).length := by
        rw [(ReplaceCtorsAt.delta_spec hct).1]; exact hcSeeds
      obtain ⟨σb, τb, _, _, h3b, hrb⟩ := ReplaceCtorsAt.getElem hct hcSeeds hcOut
      have hτb : τb.1 <+: syn.registry := List.IsPrefix.trans h3b hτc
      have hσb' : σb.1 <+: syn.registry := by
        obtain ⟨Δb, hΔb, _, _⟩ := ReplaceBodyAt.delta_spec hrb
        exact List.IsPrefix.trans ⟨Δb, hΔb.symm⟩ hτb
      -- Extract `peelPis` for `ev.ty` (expanded root) and `pubEv.ty` (public root)!
      have ⟨rExp, bodyExp, hcloseExp, hpeelExp, houtSome⟩ :=
        (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
          (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).2 hreg
      have hbodyExpEq : bodyExp = (syn.outss[s.val]'hoOut)[c.val]'hcOut := by
        simp only [Fin.castAdd, Fin.cast, Fin.val_castLE] at houtSome
        rw [List.getElem?_eq_getElem hoOut, Option.bind_some, List.getElem?_eq_getElem hcOut] at houtSome
        exact (Option.some.inj houtSome).symm
      subst hbodyExpEq
      have hrdE0 := (bev.reads.1.2.2.2 (Fin.castAdd r s) (c.cast (bev.dims_prim_ctors s))).1
      have hcloseE := toClosedDExpr_close_eq bev.priv hcloseExp
      rw [hcloseE] at hrdE0
      obtain ⟨ΔE, bodyE, htyE_eq, hrdE_body⟩ := reads_peelPis (Γ := .nil) bev.priv b.params hpeelExp hrdE0
      have hnpEq : 0 + b.params = bev.fe.np := by simp [bev.np_eq]
      let ΔE₀ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ 0 bev.fe.np := ΔE.castEnd hnpEq
      let bodyE₀ : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ bev.fe.np := bodyE.rename (Fin.cast hnpEq)
      have htyE₀ : ΔE₀.pi bodyE₀ = ev.ty := by
        have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ 0 n₁) (B : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ n₁),
            Ctx.pi (B.rename (Fin.cast hn)) (G.castEnd hn) = G.pi B := by
          intro n₁ n₂ hn G B; subst hn; rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
        exact (hcastPi hnpEq ΔE bodyE).trans htyE_eq.symm
      have hevPiConv : bev.fe.expEnv[.nil] ⊢ ΔE₀.pi bodyE₀ ≡ (bev.fe.paramsUp (p + r)).pi (ev.Φ.pi evRet) typ := by
        rw [htyE₀, ← tele_append_pi]; exact TypeEq.ofDefEq ev.ty_conv
      have ⟨hΔE_equiv0, hbodyE_conv0⟩ := pi_typeEq_inj hEnvExp .nil .nil hevPiConv
      have hΔE_equiv : CtxEquiv bev.fe.expEnv ΔE₀ (bev.fe.paramsUp (p + r)) := by
        simpa [Tele.nil_append] using hΔE_equiv0
      have hbodyE_conv : bev.fe.expEnv[ΔE₀] ⊢ bodyE₀ ≡ ev.Φ.pi evRet typ := by
        simpa [Tele.nil_append] using hbodyE_conv0
      have hΓeC : bev.fe.expEnv[ΔE₀] ⊢ ok := ctxEquiv_left_ok_rt hΔE_equiv
      have hEvRestParams : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev ΔE₀) (bev.fe.paramsUp p) := by
        have h1 := restoreMap_ctxEquiv P b syn bev hlay hΔE_equiv
        rwa [hparamsRest] at h1
      have hEvRestC : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev ΔE₀) pubEv.cparams :=
        ctxEquiv_trans hEvRestParams (ctxEquiv_symm hPubCparams)
      have hpubSeedRel := List.forall₂_iff_get.mp hseedsRel |>.2 c.val c.isLt hcSeeds
      simp only [List.get_eq_getElem, Option.bind_eq_some_iff] at hpubSeedRel
      obtain ⟨rPub, hclosePub, hpeelPub⟩ := hpubSeedRel
      have hpubRoot := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s c
      have hrdP0 := (bev.reads.1.2.2.1 s c).1
      rw [hpubRoot] at hrdP0
      have hcloseP : ((b.types[s]).ctors[c]).sig.type = dexprToTerm bev.priv rPub := by
        have h1 := toClosedDExpr_close_eq bev.priv hclosePub
        rw [OpenTerm.close_toOpen] at h1
        exact h1
      rw [hcloseP] at hrdP0
      obtain ⟨ΔP, bodyP, htyP_eq, hrdP_body⟩ := reads_peelPis (Γ := .nil) bev.priv b.params hpeelPub hrdP0
      have hnpEq' : bev.fe.np = 0 + b.params := hnpEq.symm
      have hΔP_cast : Ctx.pi ((pubEv.W.pi pubRet).rename (Fin.cast hnpEq'))
          (pubEv.cparams.castEnd hnpEq') = ΔP.pi bodyP := by
        have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
            (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁) (B : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ n₁),
            Ctx.pi (B.rename (Fin.cast hn)) (G.castEnd hn) = G.pi B := by
          intro n₁ n₂ hn G B; subst hn; rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
        rw [hcastPi, ← tele_append_pi, ← pubEv.ty_shape, htyP_eq]
      obtain ⟨hΔP_eq, hbodyP_eq⟩ := ctx_pi_eq_inj hΔP_cast
      -- Transport `hrdE_body` and `hrdP_body` to `ΔE₀` and `pubEv.cparams`!
      have hrdE_clean : Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
          (LocalTele.ofCtx ΔE₀) (fun _ => none)
          (dexprToTerm bev.priv ((syn.outss[s.val]'hoOut)[c.val]'hcOut)) bodyE₀ := by
        have htr : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ 0 n₁)
            (B : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ n₁) (t : Term),
            Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
              (LocalTele.ofCtx G) (fun _ => none) t B →
            Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
              (LocalTele.ofCtx (G.castEnd hn)) (fun _ => none) t (B.rename (Fin.cast hn)) := by
          intro n₁ n₂ hn G B t h; subst hn
          have hfid : Fin.cast (rfl : n₁ = n₁) = Ren.id := rfl
          rw [hfid, Expr.rename_id]; exact h
        exact htr hnpEq ΔE bodyE _ (by simpa [Tele.nil_append] using hrdE_body)
      have hrdP_clean : Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
          (LocalTele.ofCtx pubEv.cparams) (fun _ => none)
          (dexprToTerm bev.priv ((syn.seeds[s.val]'hsSeeds)[c.val]'hcSeeds)) (pubEv.W.pi pubRet) := by
        have htr : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ 0 n₁)
            (B : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ n₁) (t : Term),
            Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
              (LocalTele.ofCtx (G.castEnd hn)) (fun _ => none) t (B.rename (Fin.cast hn)) →
            Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
              (LocalTele.ofCtx G) (fun _ => none) t B := by
          intro n₁ n₂ hn G B t h; subst hn
          have hfid : Fin.cast (rfl : n₁ = n₁) = Ren.id := rfl
          rw [hfid, Expr.rename_id] at h; exact h
        rw [← hΔP_eq, ← hbodyP_eq] at hrdP_body
        exact htr hnpEq' pubEv.cparams (pubEv.W.pi pubRet) _ (by simpa [Tele.nil_append] using hrdP_body)
      -- Type `bodyE₀` in `ΔE₀` and `pubEv.W.pi pubRet` in `pubEv.cparams`!
      obtain ⟨uE, htyE_b⟩ : bev.fe.expEnv[ΔE₀] ⊢ bodyE₀ typ := by
        have h1 : bev.fe.expEnv[.nil] ⊢ ΔE₀.pi bodyE₀ : .sort ev.uTy := htyE₀ ▸ ev.ty_typed
        simpa [Tele.nil_append] using (Ctx.pi_isType_inv ΔE₀ .nil h1).2
      obtain ⟨uP, htyP_b⟩ : bev.fe.pubEnv[pubEv.cparams] ⊢ pubEv.W.pi pubRet typ := by
        have h1 : bev.fe.pubEnv[.nil] ⊢ pubEv.cparams.pi (pubEv.W.pi pubRet) : .sort pubEv.uTy := by
          rw [← tele_append_pi, ← pubEv.ty_shape]; exact pubEv.ty_typed
        simpa [Tele.nil_append] using (Ctx.pi_isType_inv pubEv.cparams .nil h1).2
      have hparamWF_pub : bev.fe.pubEnv[pubEv.cparams] ⊢
          (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp p :=
        ctxEquiv_substWF_left hPubCparams (SubstWF.id hΓpC)
      have hS2 := replaceBody_restore_defeq P b syn bev hlay hrb hσb' hτb
        (Ξ_exp := LocalTele.ofCtx ΔE₀) (Ξ_pub := LocalTele.ofCtx pubEv.cparams)
        (by rw [localTele_ofCtx_toCtx]; exact hΓeC)
        (by rw [localTele_ofCtx_toCtx]; exact hΓpC)
        (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hEvRestC)
        (fun v => .inl (by simp [localTele_ofCtx_letSubst, Subst.id, restoreMap, axMap]))
        (Nat.le_refl _)
        (fun q => by simp [localTele_ofCtx_letSubst, Subst.id])
        (by rw [localTele_ofCtx_toCtx]; exact hparamWF_pub)
        hrdE_clean hrdP_clean
        (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact htyE_b)
        (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact htyP_b)
      simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hS2
      have hS2_pub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
          restoreMap P b syn bev bodyE₀ ≡ pubEv.W.pi pubRet typ :=
        typeEq_map_ctx (ctxEquiv_toRight hPubCparams) (TypeEq.ofDefEq hS2)
      have hconv_pub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
          restoreMap P b syn bev bodyE₀ ≡ restoreMap P b syn bev (ev.Φ.pi evRet) typ :=
        typeEq_map_ctx (ctxEquiv_toRight hEvRestParams) (restoreMap_typeEq P b syn bev hlay hbodyE_conv)
      exact hconv_pub.symm.trans hS2_pub
  -- Split `hBodyEq` by `pi_typeEq_inj`!
  have hpiCast : pubEv.W.pi pubRet =
      Ctx.pi (pubRet.rename (Fin.cast (congrArg (bev.fe.np + ·) hnf.symm)))
        (pubEv.W.castEnd (congrArg (bev.fe.np + ·) hnf.symm)) := by
    have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ bev.fe.np n₁) (B : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ n₁),
        Ctx.pi (B.rename (Fin.cast hn)) (G.castEnd hn) = G.pi B := by
      intro n₁ n₂ hn G B; subst hn; rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    exact (hcastPi _ _ _).symm
  rw [restoreMap, axMap_pi, hpiCast] at hBodyEq
  exact pi_typeEq_inj hEnvPub (ctxEquiv_refl hΓpParams) hΓpParams hBodyEq

/-- **S3 (primary) in `DefeqNoRec` (`prim_ctxEquivNoRec`):**
transport `prim_restore_ctxEquiv` along `primMap`! -/
theorem prim_ctxEquivNoRec {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (s : Fin b.types.length) (c : Fin ((b.types[s]).ctors.length)) :
    let I := blockOf P b syn bev
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let ev := bev.ctor (Fin.castAdd syn.registry.length s) (c.cast (bev.dims_prim_ctors s))
    let hlen : bev.fe.np + (blockSig P b syn bev).allCtorArity (.inl s) c = bev.fe.np + ev.nf := by
      dsimp [blockSig, IndSig.allCtorArity]; rw [ev.ordFields_add_recFields]
    CtxEquivNoRec P.E I
      (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (I.params.map stepSig ++ ((blockDecor P b syn bev).srcFields (.inl s) c).castEnd hlen) := by
  intro I stepSig ev hlen
  obtain ⟨hctx, _⟩ := prim_restore_ctxEquiv P b syn bev hlay s c
  have h1 := primMap_ctxEquiv P b syn bev hctx
  have hL : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ) =
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
    rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx, primMapCtx_restoreMapCtx_eq_extMapCtx]
    congr 1
    simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
    exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
  have hR : primMapCtx P b syn bev
      (bev.fe.paramsUp b.types.length ++ (bev.pubCtor s c).W.castEnd (congrArg (bev.fe.np + ·) (bev.nf_eq s c))) =
      I.params.map stepSig ++ ((blockDecor P b syn bev).srcFields (.inl s) c).castEnd hlen := by
    rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx]
    congr 1
    · simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
    · dsimp only [blockDecor]
      have hcastMap : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np n₁),
          primMapCtx P b syn bev (G.castEnd hn) = (primMapCtx P b syn bev G).castEnd hn := by
        intro n₁ n₂ hn G; subst hn; rfl
      have hcastTrans : ∀ {n₁ n₂ n₃ : Nat} (h1 : n₁ = n₂) (h2 : n₂ = n₃)
          (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
          (G.castEnd h1).castEnd h2 = G.castEnd (h1.trans h2) := by
        intro _ _ _ h1 h2 _; subst h1; subst h2; rfl
      rw [hcastMap, hcastTrans]
  rwa [hL, hR] at h1

/-- Extract the predecessor container's constructor row, `RowFieldExchange`, `Reads`, and specialization
steps for an auxiliary member `a` and constructor `c`. -/
theorem aux_container_ctor_spec {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let e := bev.entry a
    let d₀ := bev.entryDecor a
    RowFieldExchange P.E e.η d₀ (.inl e.sort) c ∧
    ∃ (ci : ContainerAt SessionHead Name) (ctorTree peeled copied : DExpr SessionHead)
      (rc : Row) (_hrc : rc ∈ P.rows) (hnd : rc.params.Nodup)
      (ty₀ : Expr P.ζ rc.params.length 0) (u : Level rc.params.length)
      (hcSpec : c.val < (syn.registry[a]).specializedCtorBodies.length),
      rc.params = ci.levelParams ∧
      ci.nparams = e.J.nparams ∧
      ci.levelParams.length = e.J.nlevels ∧
      (syn.registry[a]).key.rawLevels.length = e.J.nlevels ∧
      (syn.registry[a]).key.abstractedParams.length = e.J.nparams ∧
      OpenTerm.toClosedDExpr rc.type.toOpen = some ctorTree ∧
      DExpr.peelPis e.J.nparams ctorTree = some peeled ∧
      DExpr.copyLevels rc.params (syn.registry[a]).key.rawLevels peeled = some copied ∧
      (syn.registry[a]).specializedCtorBodies[c.val]'hcSpec =
        DExpr.instTerms (syn.registry[a]).key.abstractedParams 0 copied ∧
      Reads P.E .all P.ρ rc.params hnd .nil (fun _ => none) rc.type ty₀ ∧
      (P.E[.nil] ⊢ ty₀ : .sort u) ∧
      ∃ (hEqL : e.J.nlevels = rc.params.length),
        P.E[.nil] ⊢ (hEqL ▸ ty₀) ≡
          (ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
            ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).type typ := by
  intro e d₀
  have hqueue := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hregSpec := (ReplaceQueueAt.full_spec hqueue).2.2.2 a.val (Nat.zero_le _) a.isLt
  obtain ⟨hd, ci, hcont, hso, hsc, j, hoccEq, hsortEq, hfaSpec⟩ := hregSpec.1
  -- Unpack `ContainerCatalogueT` for `ci`:
  have hciCat : ci.occ = ci.occ ∧ ci.siblingOccs.length = ci.nsorts ∧ ci.siblingCtors.length = ci.nsorts ∧
      ci.levelParams.length = ci.nlevels ∧ ci.sortIdx < ci.nsorts ∧
      ci.siblingOccs[ci.sortIdx]? = some ci.occ ∧
      (∃ r ∈ P.rows, r.name = ci.occ ∧ r.params = ci.levelParams ∧
        r.unsafeFlag = false ∧ r.partialFlag = false ∧
        ∃ ni cs rec refl nst res idx,
          r.kind = .former ci.nparams ni cs rec refl nst ci.siblingOccs res idx) ∧
      ∀ jj : Fin ci.nsorts,
        ∃ (hsib' : jj.val < ci.siblingOccs.length) (hct' : jj.val < ci.siblingCtors.length),
        let sibName := ci.siblingOccs[jj.val]'hsib'
        let ctTrees := ci.siblingCtors[jj.val]'hct'
        ∃ rsib ∈ P.rows, rsib.name = sibName ∧ rsib.params = ci.levelParams ∧
          rsib.unsafeFlag = false ∧ rsib.partialFlag = false ∧
          ∃ ni cs rec refl nst res idx,
            rsib.kind = .former ci.nparams ni cs rec refl nst ci.siblingOccs res idx ∧
            ∃ hcsLen : cs.length = ctTrees.length,
            ∀ k : Fin cs.length,
              ∃ rc ∈ P.rows, rc.name = cs[k.val] ∧ rc.params = ci.levelParams ∧
                rc.unsafeFlag = false ∧ rc.partialFlag = false ∧
                ∃ nf, rc.kind = .ctor sibName ci.nparams nf ∧
                  OpenTerm.toClosedDExpr rc.type.toOpen = some (ctTrees[k.val]'(hcsLen ▸ k.isLt)) := by
    cases hd with
    | priv _ => simp [BlockSyn.containerFn] at hcont
    | name nm =>
      simp only [BlockSyn.containerFn, Option.map_eq_some_iff] at hcont
      obtain ⟨⟨n', ci'⟩, hfind, rfl⟩ := hcont
      have hmem := List.mem_of_find?_eq_some hfind
      have hcat := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.1.2.2.1 (n', ci') hmem
      have hocc : ci'.occ = n' := hcat.1
      simpa [hocc] using hcat
  -- Extract the sibling former row `rsib ∈ P.rows` at index `j`:
  obtain ⟨hsibJ, hctJ, rsib, hrsibMem, hrsibName, hrsibParams, _, _, ni, cs, rec, refl, nst, res, idx,
    hrsibKind, hcsLen, hctRows⟩ := hciCat.2.2.2.2.2.2.2 j
  -- Match `rsib` with `bev.entry a` via `EntryReadsT` (`P.ρ.coord (syn.registry[a]).key.containerOcc = some (.ind e.η e.sort)`)!
  have hentRd := bev.reads.2.2.2.2.2.1 a
  obtain ⟨hcoordEnt, ⟨husLen, _⟩, ⟨hargsLen, _⟩⟩ := hentRd
  have hsibEq : (syn.registry[a]).key.containerOcc = rsib.name := by
    simp only [Fin.getElem_fin]; rw [hoccEq, hrsibName]
  -- Apply `P.denotes.reads` to `rsib`:
  obtain ⟨rcSib, hndSib, tySib, uSib, hcoSib, _, _, _, _, _, hformSib, _, _⟩ := P.denotes.reads rsib hrsibMem
  obtain ⟨ιSib, ηSib, sSib, decSib, hrcSibEq, hdecSib, hnpSib, _, _, ⟨hcsCtors, hctorCoords⟩, _, hrfe, _, ⟨hEqLSib, _⟩⟩ :=
    hformSib ci.nparams ni cs rec refl nst ci.siblingOccs res idx hrsibKind
  subst hrcSibEq
  have hcoSib' : P.ρ.coord rsib.name = some (.ind e.η e.sort) := by
    rw [← hsibEq]; exact hcoordEnt
  rw [hcoSib'] at hcoSib
  have hcoEq : RoleCoord.ind ηSib sSib = RoleCoord.ind e.η e.sort := Option.some.inj hcoSib.symm
  clear hsibEq hcoSib' hcoSib
  cases hcoEq
  have hdecEq : decSib = d₀ := by
    have h1 := bev.entryDecor_eq a
    rw [hdecSib] at h1; exact Option.some.inj h1
  subst hdecEq
  refine ⟨hrfe c, ?_⟩
  -- Now extract constructor `c` from `hctRows` and `hfaSpec`!
  have hcCs : c.val < cs.length := by rw [hcsCtors]; exact c.isLt
  obtain ⟨rc, hrcMem, hrcName, hrcParams, _, _, nf, hrcKind, hrcTree⟩ := hctRows ⟨c.val, hcCs⟩
  have hcSpec : c.val < (syn.registry[a]).specializedCtorBodies.length := by
    simp only [Fin.getElem_fin]; rw [← hfaSpec.length_eq, ← hcsLen]; exact hcCs
  have hspRel := List.forall₂_iff_get.mp hfaSpec |>.2 c.val (by rw [← hcsLen]; exact hcCs) hcSpec
  simp only [List.get_eq_getElem] at hspRel
  obtain ⟨peeled, copied, hpeel, hcopy, hspecEq⟩ := hspRel
  -- Apply `P.denotes.reads` to `rc`:
  obtain ⟨rcCtor, hndC, ty₀, uC, hcoC, hrdC, _, hty₀, hdenC, _, _, hctorC, _⟩ := P.denotes.reads rc hrcMem
  have hcoC_eq : P.ρ.coord rc.name = some (.ctor e.η e.sort c) := by
    rw [hrcName]
    simpa using hctorCoords c.val hcCs
  rw [hcoC_eq] at hcoC; cases hcoC
  -- Get `hEqL : e.J.nlevels = rc.params.length`:
  have hEqL : e.J.nlevels = rc.params.length := by rw [hrcParams, ← hrsibParams]; exact hEqLSib
  -- Show `(hEqL ▸ ty₀) ≡ (ctorHeadSpec ...).type` via `hdenC` + `ctorHeadSpec_wf_of_subst` + `Defeq.uniqTy`!
  have hty₀Conv : P.E[.nil] ⊢ (hEqL ▸ ty₀) ≡
      (ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
        ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).type typ := by
    let ls_param : List (Level e.J.nlevels) := (List.finRange e.J.nlevels).map Level.param
    have hlsLen : ls_param.length = rc.params.length := by simp [ls_param, hEqL]
    obtain ⟨tCtor, hdenEq, htCtorTy⟩ := hdenC ls_param hlsLen
    have hltf : listToFinFun ls_param e.J.nlevels = some Level.param := by
      simp only [ls_param, listToFinFun_finRange_param]
    have htCtorEq : tCtor = (ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
        ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).term := by
      have hdecA : P.ρ.indDecor e.η = some d₀ := bev.entryDecor_eq a
      simp only [Roles.denote, Bind.bind, hdecA, Option.bind_some, hltf, pure, Option.some.injEq] at hdenEq
      exact hdenEq.symm
    subst htCtorEq
    -- Type `ctorHeadSpec.term` via `ctorHeadSpec_wf_of_subst` using `hrfe c`!
    have hRfe := hrfe c
    have hPubWF : P.E[(P.E.get e.η).block.params{Level.param (ℓ := e.J.nlevels)} ++ (d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)}] ⊢ ok := by
      simpa [Ctx.instL_param] using hRfe.1
    have hToPub : P.E[(P.E.get e.η).block.params{Level.param (ℓ := e.J.nlevels)} ++ (d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)}] ⊢
        (d₀.ctorPerm (.inl e.sort) c).toSubst ⊣
        (P.E.get e.η).block.params{Level.param (ℓ := e.J.nlevels)} ++
          ((((P.E.get e.η).block.ctors e.sort c).fieldTele (P.E.get e.η).block e.η (Level.param (ℓ := e.J.nlevels)) .var).castEnd (Nat.add_assoc ..)) := by
      have hsubEq : (fun v : Var (e.J.nparams + e.J.allCtorArity (.inl e.sort) c) =>
          (if h : v.val < e.J.nparams then Expr.var v
           else Expr.var ⟨e.J.nparams + ((d₀.ctorPerm (.inl e.sort) c).toLean ⟨v.val - e.J.nparams, by have := v.isLt; dsimp only [e] at *; omega⟩).val,
             by have hlt := ((d₀.ctorPerm (.inl e.sort) c).toLean ⟨v.val - e.J.nparams, by have := v.isLt; dsimp only [e] at *; omega⟩).isLt; dsimp only [e] at hlt ⊢; omega⟩ :
            Expr P.ζ e.J.nlevels (e.J.nparams + e.J.allCtorArity (.inl e.sort) c))) =
          (d₀.ctorPerm (.inl e.sort) c).toSubst := by
        funext v; simp only [Perm.toSubst, Perm.toRen]; split <;> rfl
      have h1 := hRfe.2.2.1
      rw [hsubEq] at h1
      simpa [Ctx.instL_param, posFields, Leap.SessionTheory.posFields] using h1
    have ⟨hHtele, hHbody⟩ := ctorHeadSpec_wf_of_subst P.wf hPubWF hToPub
    have hTermTy := (ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
      ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).term_hasType (Γ := .nil) hHtele hHbody
    -- Match `ty₀{lsFun} = (hEqL ▸ ty₀)`!
    have htyEq : ty₀{fun i : Param rc.params.length => ls_param[i.val]'(by omega)} = (hEqL ▸ ty₀) := by
      have hgen : ∀ {ℓ₁ ℓ₂ : Nat} (h : ℓ₁ = ℓ₂) (e₀ : Expr P.ζ ℓ₂ 0),
          e₀{fun i : Param ℓ₂ => ((List.finRange ℓ₁).map Level.param)[i.val]'(by simp [h])} = (h ▸ e₀) := by
        intro ℓ₁ ℓ₂ h e₀; subst h
        have hfn : (fun i : Param ℓ₁ => ((List.finRange ℓ₁).map Level.param)[i.val]'(by simp)) = Level.param := by
          funext i; simp
        rw [hfn, Expr.instL_param]
      exact hgen hEqL ty₀
    rw [htyEq] at htCtorTy
    exact (Defeq.uniqTy P.wf .nil htCtorTy hTermTy)
  refine ⟨ci, (ci.siblingCtors[j.val]'hctJ)[c.val]'(hcsLen ▸ hcCs), peeled, copied,
    rc, hrcMem, hndC, ty₀, uC, hcSpec, hrcParams, hnpSib, ?_, ?_, ?_, hrcTree, ?_, ?_, ?_, hrdC, hty₀, hEqL, hty₀Conv⟩
  · rw [← hrcParams, ← hEqL]
  · simp only [List.length_map] at husLen; exact husLen
  · simp only [List.length_map] at hargsLen; exact hargsLen
  · rw [← hnpSib]; exact hpeel
  · rw [hrcParams]; exact hcopy
  · exact hspecEq

/-- **S3 (auxiliary) in `fe.pubEnv` (`aux_restore_ctxEquiv`):**
for every auxiliary sort `a` and constructor `c`, `restoreMapCtx ev.Φ` is context-equivalent to
`Ctx.substN e.d _ (((d₀.srcFields (.inl e.sort) c).map prePub){e.us})` over `bev.fe.paramsUp p`,
and `restoreMap ev.ret` converts to the specialized container `.ind` return type! -/
theorem aux_restore_ctxEquiv {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let p := b.types.length
    let r := syn.registry.length
    let ℓ₀ := syn.universes.length
    let e := bev.entry a
    let d₀ := bev.entryDecor a
    let ev := bev.ctor (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a))
    let prePub := famAxPrefix P.ζ ℓ₀ p
    let hnf : e.J.allCtorArity (.inl e.sort) c = ev.nf := (bev.dims_aux_nf a c).symm
    let evRet : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ (bev.fe.np + ev.nf) :=
      (Leap.SessionTheory.famAxConst P.ζ ℓ₀ (p + r) (Fin.natAdd p a)).apps
        (Fin.append (Leap.SessionTheory.paramVars bev.fe.np (Nat.le_add_right _ _)) ev.is)
    let specFields : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ bev.fe.np (bev.fe.np + ev.nf) :=
      (Ctx.substN e.d (e.J.allCtorArity (.inl e.sort) c)
        (((d₀.srcFields (.inl e.sort) c).map prePub){e.us})).castEnd (congrArg (bev.fe.np + ·) hnf)
    let specRet : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ (bev.fe.np + ev.nf) :=
      (((ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
        ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})).ret.map prePub){e.us}.subst
        (Subst.liftN e.d (e.J.allCtorArity (.inl e.sort) c))).rename (Fin.cast (congrArg (bev.fe.np + ·) hnf))
    CtxEquiv bev.fe.pubEnv
      (bev.fe.paramsUp p ++ restoreMapCtx P b syn bev ev.Φ)
      (bev.fe.paramsUp p ++ specFields) ∧
    (bev.fe.pubEnv[bev.fe.paramsUp p ++ restoreMapCtx P b syn bev ev.Φ] ⊢
      restoreMap P b syn bev evRet ≡ specRet typ) := by
  intro p r ℓ₀ e d₀ ev prePub hnf evRet specFields specRet
  have hEnvPub : EnvWF bev.fe.pubEnv := bev.fe.pubEnv_envWF P.wf
  have hEnvExp : EnvWF bev.fe.expEnv := bev.fe.expEnv_envWF P.wf
  have hregNe : syn.registry ≠ [] := by intro h; rw [h] at a; exact Fin.elim0 a
  let ρpub := pubAxRoles P bev.fe bev.primNames_nodup bev.names_fresh
  let ρexp := expAxRoles P bev.fe bev.primNames_nodup bev.priv bev.priv_inj bev.priv_fresh bev.names_fresh
  let prePubEnv := axEnvPrefix P.E (fun s' : Fin p => bev.fe.A (Fin.castAdd r s')) p (Nat.le_refl p)
  have hprePubSigs : prePubEnv.sigs = prePub := axEnvPrefix_sigs P.E _ p (Nat.le_refl p)
  have hextPub : Roles.Extends P.ρ ρpub prePubEnv :=
    axRoles_extends P.ρ (fun s' : Fin p => bev.fe.A (Fin.castAdd r s'))
      (primNamesFn b) (primNamesFn_inj bev.primNames_nodup)
      (fun s' => coord_none_of_not_mem_rows P (bev.names_fresh _ (primNamesFn_mem_blockRowNames b syn s')))
      p (Nat.le_refl p)
  have hΓpParams : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ ok := by
    have htele := bev.fe.params_wf.map prePubEnv
    simpa [FormerEv.paramsUp, hprePubSigs] using htele.appendCtxWF .nil
  have hparamsRest : restoreMapCtx P b syn bev (bev.fe.paramsUp (p + r)) = bev.fe.paramsUp p := by
    simp only [restoreMapCtx, FormerEv.paramsUp]
    have h := axMapCtx_of_prefix (famAxPrefix P.ζ ℓ₀ p) (restoreTerm P b syn bev) bev.fe.params
    simpa [p, r, ℓ₀] using h
  -- 1. Extract `ReplaceBodyAt` for `(syn.registry[a]).specializedCtorBodies[c] → syn.outss[p + a][c]`!
  have hqueue := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseeds := hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hseedsLen : syn.seeds.length = p := hseeds.length_eq.symm
  obtain ⟨_, hoOut, σc, τc, hσc, hτc, hct⟩ := (ReplaceQueueAt.full_spec hqueue).2.2.2 a.val (Nat.zero_le _) a.isLt
  have hoOut' : p + a.val < syn.outss.length := by simpa [hseedsLen] using hoOut
  obtain ⟨hrfe, ci, ctorTree, peeled, copied, rc, _, hndC, ty₀, uC, hcSpec,
    hrcParams, hciNp, hciNl, hrawLen, habsLen, hrcTree, hpeel, hcopy, hspecEq,
    hrdC, hty₀, hEqL, hty₀Conv⟩ := aux_container_ctor_spec P b syn bev hlay a c
  have hcOut : c.val < (syn.outss[p + a.val]'hoOut').length := by
    have h1 := (ReplaceCtorsAt.delta_spec hct).1
    simp only [hseedsLen, List.length_nil, Nat.sub_zero] at h1
    rw [h1]; exact hcSpec
  have hct' : ReplaceCtorsAt syn.containerFn ((b.types.map (·.sig.name)).map .name) SessionHead.priv
      sessionLitSupport b.params (syn.universes.map .param)
      (syn.registry[a]).specializedCtorBodies σc (syn.outss[p + a.val]'hoOut') τc := by
    simpa [hseedsLen] using hct
  obtain ⟨σb, τb, _, _, h3b, hrb⟩ := ReplaceCtorsAt.getElem hct' hcSpec hcOut
  have hτb : τb.1 <+: syn.registry := List.IsPrefix.trans h3b hτc
  have hσb : σb.1 <+: syn.registry := by
    obtain ⟨Δb, hΔb, _, _⟩ := ReplaceBodyAt.delta_spec hrb
    exact List.IsPrefix.trans ⟨Δb, hΔb.symm⟩ hτb
  -- 2. Peel `e.J.nparams` Pis from `hrdC` (in `P.E`) and apply **S1** (`reads_specialize_dexpr`)!
  have hrcClose : rc.type = dexprToTerm bev.priv ctorTree := by
    have h1 := toClosedDExpr_close_eq bev.priv hrcTree
    rw [OpenTerm.close_toOpen] at h1; exact h1
  rw [hrcClose] at hrdC
  obtain ⟨Δ_rc', body_rc', hty₀Eq', hrd_rc⟩ := reads_peelPis (Γ := .nil) bev.priv e.J.nparams hpeel hrdC
  let Δ_rc : Ctx P.ζ rc.params.length 0 e.J.nparams := Δ_rc'.castEnd (Nat.zero_add _)
  let body_rc : Expr P.ζ rc.params.length e.J.nparams := body_rc'.rename (Fin.cast (Nat.zero_add _))
  have hty₀Eq : ty₀ = Δ_rc.pi body_rc := by
    have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx P.ζ rc.params.length 0 n₁) (B : Expr P.ζ rc.params.length n₁),
        Ctx.pi (B.rename (Fin.cast hn)) (G.castEnd hn) = G.pi B := by
      intro n₁ n₂ hn G B; subst hn; rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    exact hty₀Eq'.trans (hcastPi (Nat.zero_add _) Δ_rc' body_rc').symm
  have hΔ_rcWF : P.E[Δ_rc] ⊢ ok := by
    have h1 : P.E[.nil] ⊢ Δ_rc.pi body_rc : .sort uC := hty₀Eq ▸ hty₀
    simpa [Tele.nil_append] using (Ctx.pi_isType_inv Δ_rc .nil h1).1
  obtain ⟨uBody_rc, hbody_rcTy⟩ : P.E[Δ_rc] ⊢ body_rc typ := by
    have h1 : P.E[.nil] ⊢ Δ_rc.pi body_rc : .sort uC := hty₀Eq ▸ hty₀
    simpa [Tele.nil_append] using (Ctx.pi_isType_inv Δ_rc .nil h1).2
  -- Relate `Δ_rc` and `body_rc` to `B₀.params` and `(d₀.srcFields (.inl e.sort) c).pi H.ret` via `hty₀Conv` + `pi_typeEq_inj`!
  let H := ctorHeadSpec P.E e.η e.sort c (Level.param (ℓ := e.J.nlevels)) (d₀.ctorPerm (.inl e.sort) c)
    ((d₀.srcFields (.inl e.sort) c){Level.param (ℓ := e.J.nlevels)})
  have hHtype : H.type = (P.E.get e.η).block.params.pi ((d₀.srcFields (.inl e.sort) c).pi H.ret) := by
    dsimp only [HeadSpec.type, H, ctorHeadSpec]
    rw [Ctx.instL_param, Ctx.instL_param, tele_append_pi]
  have hrcPiConv : P.E[.nil] ⊢ (hEqL ▸ Δ_rc : Ctx P.ζ e.J.nlevels 0 e.J.nparams).pi
      (hEqL ▸ body_rc : Expr P.ζ e.J.nlevels e.J.nparams) ≡
      (P.E.get e.η).block.params.pi ((d₀.srcFields (.inl e.sort) c).pi H.ret) typ := by
    have htr : ∀ {ℓ₁ ℓ₂ : Nat} (h : ℓ₁ = ℓ₂) (D : Ctx P.ζ ℓ₂ 0 e.J.nparams) (B : Expr P.ζ ℓ₂ e.J.nparams),
        h ▸ (D.pi B) = (h ▸ D : Ctx P.ζ ℓ₁ 0 e.J.nparams).pi (h ▸ B : Expr P.ζ ℓ₁ e.J.nparams) := by
      intro _ _ h _ _; subst h; rfl
    rw [← htr hEqL Δ_rc body_rc, ← hty₀Eq, ← hHtype]
    exact hty₀Conv
  have ⟨hΔrcEq0, hbodyRcEq0⟩ := pi_typeEq_inj P.wf .nil .nil hrcPiConv
  have hΔrcEq : CtxEquiv P.E (hEqL ▸ Δ_rc : Ctx P.ζ e.J.nlevels 0 e.J.nparams) (P.E.get e.η).block.params := by
    simpa [Tele.nil_append] using hΔrcEq0
  have hbodyRcEq : P.E[(hEqL ▸ Δ_rc : Ctx P.ζ e.J.nlevels 0 e.J.nparams)] ⊢
      (hEqL ▸ body_rc : Expr P.ζ e.J.nlevels e.J.nparams) ≡ (d₀.srcFields (.inl e.sort) c).pi H.ret typ := by
    simpa [Tele.nil_append] using hbodyRcEq0
  -- Prepare `us_rc` and `hδ_wf` for `reads_specialize_dexpr`!
  let us_rc : Fin rc.params.length → Level ℓ₀ := fun i => e.us (i.cast hEqL.symm)
  have hus_rc : ∀ i : Fin rc.params.length,
      ULevel.Denotes syn.universes (ULevel.ofRaw ((syn.registry[a]).key.rawLevels[i.val]'(by omega))) (us_rc i) := by
    intro i
    have h1 := (bev.reads.2.2.2.2.2.1 a).2.1.2 (i.cast hEqL.symm)
    simpa [List.getElem_map, us_rc] using h1
  have hdsRd : ∀ q : Fin e.J.nparams,
      Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
        (LocalTele.ofCtx (bev.fe.paramsUp p)) (fun _ => none)
        (dexprToTerm bev.priv ((syn.registry[a]).key.abstractedParams[q.val]'(by rw [habsLen]; exact q.isLt))) (e.d q) := by
    intro q
    have h1 := ((bev.reads.2.2.2.2.2.1 a).2.2.2 q).1
    simpa [dexprToTerm, List.getElem_map] using h1
  have hδ_wf_B : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ e.d ⊣
      (((P.E.get e.η).block.params).map prePubEnv.sigs){e.us} := by
    have h1 := entryEv_d_substWF P b syn bev a
    simpa [hprePubSigs, Inductive.map, Entry.block_map, axEnvAux_get_base] using h1
  have hΔrcEq_pub : CtxEquiv bev.fe.pubEnv
      ((Δ_rc.map prePubEnv.sigs){us_rc})
      ((((P.E.get e.η).block.params).map prePubEnv.sigs){e.us}) := by
    have h2 := ctxEquiv_instL e.us (ctxEquiv_map prePubEnv hΔrcEq)
    have htr : ∀ {ℓ₁ ℓ₂ : Nat} (h : ℓ₁ = ℓ₂) (D : Ctx P.ζ ℓ₂ 0 e.J.nparams)
        (us : Fin ℓ₁ → Level ℓ₀),
        ((h ▸ D : Ctx P.ζ ℓ₁ 0 e.J.nparams).map prePubEnv.sigs){us} =
          (D.map prePubEnv.sigs){fun i : Fin ℓ₂ => us (i.cast h.symm)} := by
      intro _ _ h _ _; subst h; rfl
    rwa [htr hEqL Δ_rc e.us] at h2
  have hδ_wf : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢ e.d ⊣ (Δ_rc.map prePubEnv.sigs){us_rc} :=
    ctxEquiv_substWF_left (ctxEquiv_symm hΔrcEq_pub) hδ_wf_B
  have hrd_spec : Reads bev.fe.pubEnv .all ρpub syn.universes bev.universes_nodup
      (LocalTele.ofCtx (bev.fe.paramsUp p)) (fun _ => none)
      (dexprToTerm bev.priv ((syn.registry[a]).specializedCtorBodies[c.val]'hcSpec))
      (((body_rc.map prePubEnv.sigs){us_rc}).subst e.d) := by
    rw [hspecEq]
    exact reads_specialize_dexpr hEnvPub hextPub hndC bev.universes_nodup bev.priv
      (by omega) hus_rc habsLen hΓpParams hdsRd hpeel hcopy
      (by simpa [hty₀Eq] using hrdC) hΔ_rcWF hbody_rcTy hδ_wf
  -- 3. Peel `b.params` Pis from `ev.ty` (expanded root) and apply **S2** (`replaceBody_restore_defeq`)!
  have ⟨rExp, bodyExp, hcloseExp, hpeelExp, houtSome⟩ :=
    (hlay.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
      (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a))).2 hregNe
  have hbodyExpEq : bodyExp = (syn.outss[p + a.val]'hoOut')[c.val]'hcOut := by
    simp only [Fin.natAdd, Fin.cast, List.getElem?_eq_getElem hoOut', Option.bind_some,
      List.getElem?_eq_getElem hcOut, Option.some.injEq] at houtSome
    exact houtSome.symm
  subst hbodyExpEq
  have hrdE0 := (bev.reads.1.2.2.2 (Fin.natAdd p a) (c.cast (bev.dims_aux_ctors a))).1
  rw [toClosedDExpr_close_eq bev.priv hcloseExp] at hrdE0
  obtain ⟨ΔE, bodyE, htyE_eq, hrdE_body⟩ := reads_peelPis (Γ := .nil) bev.priv b.params hpeelExp hrdE0
  have hnpEq : 0 + b.params = bev.fe.np := by simp [bev.np_eq]
  let ΔE₀ : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ 0 bev.fe.np := ΔE.castEnd hnpEq
  let bodyE₀ : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ bev.fe.np := bodyE.rename (Fin.cast hnpEq)
  have htyE₀ : ΔE₀.pi bodyE₀ = ev.ty := by
    have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ 0 n₁) (B : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ n₁),
        Ctx.pi (B.rename (Fin.cast hn)) (G.castEnd hn) = G.pi B := by
      intro n₁ n₂ hn G B; subst hn; rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    exact (hcastPi hnpEq ΔE bodyE).trans htyE_eq.symm
  have hevPiConv : bev.fe.expEnv[.nil] ⊢ ΔE₀.pi bodyE₀ ≡ (bev.fe.paramsUp (p + r)).pi (ev.Φ.pi evRet) typ := by
    rw [htyE₀, ← tele_append_pi]; exact TypeEq.ofDefEq ev.ty_conv
  have ⟨hΔE_equiv0, hbodyE_conv0⟩ := pi_typeEq_inj hEnvExp .nil .nil hevPiConv
  have hΔE_equiv : CtxEquiv bev.fe.expEnv ΔE₀ (bev.fe.paramsUp (p + r)) := by
    simpa [Tele.nil_append] using hΔE_equiv0
  have hbodyE_conv : bev.fe.expEnv[ΔE₀] ⊢ bodyE₀ ≡ ev.Φ.pi evRet typ := by
    simpa [Tele.nil_append] using hbodyE_conv0
  have hΓeC : bev.fe.expEnv[ΔE₀] ⊢ ok := ctxEquiv_left_ok_rt hΔE_equiv
  have hEvRestC : CtxEquiv bev.fe.pubEnv (restoreMapCtx P b syn bev ΔE₀) (bev.fe.paramsUp p) := by
    have h1 := restoreMap_ctxEquiv P b syn bev hlay hΔE_equiv
    rwa [hparamsRest] at h1
  have hrdE_clean : Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
      (LocalTele.ofCtx ΔE₀) (fun _ => none)
      (dexprToTerm bev.priv ((syn.outss[p + a.val]'hoOut')[c.val]'hcOut)) bodyE₀ := by
    have htr : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ 0 n₁)
        (B : Expr (famAxSigs P.ζ ℓ₀ (p + r)) ℓ₀ n₁) (t : Term),
        Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
          (LocalTele.ofCtx G) (fun _ => none) t B →
        Reads bev.fe.expEnv .all ρexp syn.universes bev.universes_nodup
          (LocalTele.ofCtx (G.castEnd hn)) (fun _ => none) t (B.rename (Fin.cast hn)) := by
      intro n₁ n₂ hn G B t h; subst hn
      have hfid : Fin.cast (rfl : n₁ = n₁) = Ren.id := rfl
      rw [hfid, Expr.rename_id]; exact h
    exact htr hnpEq ΔE bodyE _ (by simpa [Tele.nil_append] using hrdE_body)
  obtain ⟨uE, htyE_b⟩ : bev.fe.expEnv[ΔE₀] ⊢ bodyE₀ typ := by
    have h1 : bev.fe.expEnv[.nil] ⊢ ΔE₀.pi bodyE₀ : .sort ev.uTy := htyE₀ ▸ ev.ty_typed
    simpa [Tele.nil_append] using (Ctx.pi_isType_inv ΔE₀ .nil h1).2
  have htyP_b : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      ((body_rc.map prePubEnv.sigs){us_rc}).subst e.d : .sort (uBody_rc{us_rc}) := by
    have h1 := (Defeq.map prePubEnv hbody_rcTy).instLevel us_rc
    exact h1.substitution hδ_wf
  have hparamWF_id : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      (fun q : Fin bev.fe.np => .var ⟨q.val, by omega⟩) ⊣ bev.fe.paramsUp p :=
    SubstWF.id hΓpParams
  have hS2 := replaceBody_restore_defeq P b syn bev hlay hrb hσb hτb
    (Ξ_exp := LocalTele.ofCtx ΔE₀) (Ξ_pub := LocalTele.ofCtx (bev.fe.paramsUp p))
    (by rw [localTele_ofCtx_toCtx]; exact hΓeC)
    (by rw [localTele_ofCtx_toCtx]; exact hΓpParams)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_toCtx]; exact hEvRestC)
    (fun v => .inl (by simp [localTele_ofCtx_letSubst, Subst.id, restoreMap, axMap]))
    (Nat.le_refl _)
    (fun q => by simp [localTele_ofCtx_letSubst, Subst.id])
    (by rw [localTele_ofCtx_toCtx]; exact hparamWF_id)
    hrdE_clean hrd_spec
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact htyE_b)
    (by rw [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id]; exact htyP_b)
  simp only [localTele_ofCtx_toCtx, localTele_ofCtx_letSubst, Expr.subst_id] at hS2
  have hconv_pub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      restoreMap P b syn bev bodyE₀ ≡ restoreMap P b syn bev (ev.Φ.pi evRet) typ :=
    typeEq_map_ctx (ctxEquiv_toRight hEvRestC) (restoreMap_typeEq P b syn bev hlay hbodyE_conv)
  -- 4. Compose `hconv_pub.symm`, `hS2`, and `hbodyRcEq` transported via `prePubEnv`, `e.us`, and `e.d`!
  have hbodyRc_pub : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      ((body_rc.map prePubEnv.sigs){us_rc}).subst e.d ≡
      ((((d₀.srcFields (.inl e.sort) c).pi H.ret).map prePub){e.us}).subst e.d typ := by
    have h2 := (TypeEqR.map prePubEnv (HeadRuleSet.MapsTo.all_right _ _) hbodyRcEq).instLevel e.us
    have htrC : ∀ {ℓ₁ ℓ₂ : Nat} (h : ℓ₁ = ℓ₂) (D : Ctx P.ζ ℓ₂ 0 e.J.nparams)
        (B : Expr P.ζ ℓ₂ e.J.nparams) (us : Fin ℓ₁ → Level ℓ₀),
        ((h ▸ D : Ctx P.ζ ℓ₁ 0 e.J.nparams).map prePubEnv.sigs){us} =
          (D.map prePubEnv.sigs){fun i : Fin ℓ₂ => us (i.cast h.symm)} ∧
        ((h ▸ B : Expr P.ζ ℓ₁ e.J.nparams).map prePubEnv.sigs){us} =
          (B.map prePubEnv.sigs){fun i : Fin ℓ₂ => us (i.cast h.symm)} := by
      intro _ _ h _ _ _; subst h; exact ⟨rfl, rfl⟩
    rw [(htrC hEqL Δ_rc body_rc e.us).1, (htrC hEqL Δ_rc body_rc e.us).2] at h2
    have h3 := h2.substitution hδ_wf
    rw [hprePubSigs] at h3 ⊢
    exact h3
  have hFullEq : bev.fe.pubEnv[bev.fe.paramsUp p] ⊢
      restoreMap P b syn bev (ev.Φ.pi evRet) ≡
      ((((d₀.srcFields (.inl e.sort) c).pi H.ret).map prePub){e.us}).subst e.d typ :=
    (hconv_pub.symm.trans (TypeEq.ofDefEq hS2)).trans hbodyRc_pub
  have hRhsPi : ((((d₀.srcFields (.inl e.sort) c).pi H.ret).map prePub){e.us}).subst e.d =
      specFields.pi specRet := by
    let Δs : Ctx P.ζ e.J.nlevels e.J.nparams (e.J.nparams + e.J.allCtorArity (.inl e.sort) c) :=
      d₀.srcFields (.inl e.sort) c
    let rs : Expr P.ζ e.J.nlevels (e.J.nparams + e.J.allCtorArity (.inl e.sort) c) := H.ret
    change (((Δs.pi rs).map prePub){e.us}).subst e.d = specFields.pi specRet
    rw [Ctx.map_pi prePub rs Δs, Ctx.pi_instL, ctx_pi_subst]
    have hcastPi : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (famAxSigs P.ζ ℓ₀ p) ℓ₀ bev.fe.np n₁) (B : Expr (famAxSigs P.ζ ℓ₀ p) ℓ₀ n₁),
        Ctx.pi (B.rename (Fin.cast hn)) (G.castEnd hn) = G.pi B := by
      intro n₁ n₂ hn G B; subst hn; rw [show Fin.cast rfl = Ren.id from rfl, Expr.rename_id]; rfl
    exact (hcastPi _ _ _).symm
  rw [restoreMap, axMap_pi, hRhsPi] at hFullEq
  exact pi_typeEq_inj hEnvPub (ctxEquiv_refl hΓpParams) hΓpParams hFullEq

/-- **S3 (auxiliary) in `DefeqNoRec` (`aux_ctxEquivNoRec`):**
transport `aux_restore_ctxEquiv` along `primMap`! -/
theorem aux_ctxEquivNoRec {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    let ev := bev.ctor (Fin.natAdd b.types.length a) (c.cast (bev.dims_aux_ctors a))
    let hnf : e.J.allCtorArity (.inl e.sort) c = ev.nf := (bev.dims_aux_nf a c).symm
    CtxEquivNoRec P.E I
      (I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ)
      (I.params.map stepSig ++
        ((blockDecor P b syn bev).srcFields (.inr a) c).castEnd (congrArg (bev.fe.np + ·) hnf)) := by
  intro I stepSig e ev hnf
  obtain ⟨hctx, _⟩ := aux_restore_ctxEquiv P b syn bev hlay a c
  have h1 := primMap_ctxEquiv P b syn bev hctx
  have hL : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length ++ restoreMapCtx P b syn bev ev.Φ) =
      I.params.map stepSig ++ extMapCtx P b syn bev ev.Φ := by
    rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx, primMapCtx_restoreMapCtx_eq_extMapCtx]
    congr 1
    simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
    exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
  have hR : primMapCtx P b syn bev
      (bev.fe.paramsUp b.types.length ++
        (Ctx.substN e.d (e.J.allCtorArity (.inl e.sort) c)
          ((((bev.entryDecor a).srcFields (.inl e.sort) c).map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us})).castEnd
          (congrArg (bev.fe.np + ·) hnf)) =
      I.params.map stepSig ++
        ((blockDecor P b syn bev).srcFields (.inr a) c).castEnd (congrArg (bev.fe.np + ·) hnf) := by
    rw [primMapCtx, axMapCtx_append, ← primMapCtx, ← primMapCtx]
    congr 1
    · simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix stepSig (primTerm P b syn bev) bev.fe.params
    · have hcastMap : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
          (G : Ctx (famAxSigs P.ζ syn.universes.length b.types.length) syn.universes.length bev.fe.np n₁),
          primMapCtx P b syn bev (G.castEnd hn) = (primMapCtx P b syn bev G).castEnd hn := by
        intro n₁ n₂ hn G; subst hn; rfl
      rw [hcastMap, blockDecor_srcFields_inr_eq]
      congr 1
      rw [primMapCtx, axMapCtx_substN]
      have hsrc : axMapCtx stepSig (primTerm P b syn bev)
          ((((bev.entryDecor a).srcFields (.inl e.sort) c).map (famAxPrefix P.ζ syn.universes.length b.types.length)){e.us}) =
          ((((bev.entryDecor a).srcFields (.inl e.sort) c){e.us}).map stepSig) := by
        rw [← Ctx.map_instL, axMapCtx_of_prefix]
      rw [hsrc]
      rfl
  rwa [hL, hR] at h1

private theorem teleWF_of_ctxWF {ζ : Sigs} {E : Env ζ} {ℓ : Nat} :
    ∀ {n : Nat} {Γ : Ctx ζ ℓ 0 n}, (E[Γ] ⊢ ok) → TeleWF E (fun _ => True) .nil Γ
  | 0, .nil, _ => .nil
  | _ + 1, .snoc _ _, .snoc hΓ ⟨u, ht⟩ =>
    .snoc (teleWF_of_ctxWF hΓ) ⟨u, trivial, by simpa [Tele.nil_append] using ht⟩

private theorem ctx_substN₂_eq_substN {ζ : Sigs} {ℓ a b k m : Nat}
    (σ : Subst ζ ℓ a b) (Δ : Ctx ζ ℓ a (a + k + m)) :
    Ctx.substN₂ σ k m Δ =
      (Ctx.substN σ (k + m) (Δ.castEnd (Nat.add_assoc a k m))).castEnd (Nat.add_assoc b k m).symm := by
  obtain ⟨Δ₁, Δ₂, rfl⟩ := ctx_split_add (k := k) (m := m) Δ
  rw [Ctx.substN₂_append, ctx_substN_append_cast]
  have hcastInv : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx ζ ℓ b n₁),
      (G.castEnd hn).castEnd hn.symm = G := by intro _ _ hn _; subst hn; rfl
  rw [hcastInv]

/-- `allFieldTele` of an auxiliary sort equals `Ctx.substN (auxParams a)` of the container's `posFields`! -/
theorem aux_allFieldTele_eq_substN_posFields
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    let e := bev.entry a
    E'.allFieldTele .here Level.param .var (.inr a) c =
      (Ctx.substN (auxParams P b syn bev a) (e.J.allCtorArity (.inl e.sort) c)
        (((posFields P.E e.η (.inl e.sort) c){e.us}).map (.step .refl))).castEnd (Nat.add_assoc _ _ _).symm := by
  intro I E' e
  have hauxP : (E'.get .here).block.auxParams .here a Level.param .var = auxParams P b syn bev a := by
    funext q
    have h1 := Layered.Check.auxParams_here_var P.E I a Level.param .var q
    rw [Expr.instL_param] at h1
    exact h1.trans (Expr.subst_id _)
  have hauxL : (E'.get .here).block.auxLevels a Level.param = e.us := by
    funext k
    simp only [Inductive.auxLevels]
    exact Level.inst_id _
  have hblkA : (E'.get (e.η.map (.step .refl))).block = (P.E.get e.η).block.map (.step .refl) :=
    Entry.block_map (P.E.get e.η) (.step .refl)
  simp only [Env.allFieldTele, posFields, Leap.SessionTheory.posFields, hauxP, hauxL]
  change ((((E'.get (e.η.map (.step .refl))).block.ctors e.sort c).fieldTele
      (E'.get (e.η.map (.step .refl))).block (e.η.map (.step .refl)) e.us (auxParams P b syn bev a)).castEnd rfl) =
    (Ctx.substN (auxParams P b syn bev a) ((e.J.ctors e.sort c).nfields + (e.J.ctors e.sort c).nrecFields)
      ((((((P.E.get e.η).block.ctors e.sort c).fieldTele (P.E.get e.η).block e.η Level.param .var).castEnd
        (Nat.add_assoc _ _ _)){e.us}).map (.step .refl))).castEnd (Nat.add_assoc _ _ _).symm
  rw [hblkA]
  have hcastInst : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ e.J.nlevels e.J.nparams n₁),
      (G.castEnd hn){e.us} = (G{e.us}).castEnd hn := by intro _ _ hn _; subst hn; rfl
  let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
  have hcastMap : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂) (G : Ctx P.ζ syn.universes.length e.J.nparams n₁),
      Ctx.map stepSig (G.castEnd hn) = (Ctx.map stepSig G).castEnd hn := by intro _ _ hn _; subst hn; rfl
  rw [hcastInst, hcastMap, ← ctx_substN₂_eq_substN]
  have h1 := ((P.E.get e.η).block.ctors e.sort c).fieldTele_instL (P.E.get e.η).block e.η Level.param .var e.us
  have hlp : InstLevel.inst e.us (Level.param (ℓ := e.J.nlevels)) = e.us := funext fun _ => rfl
  have hvp : InstLevel.inst e.us (Expr.var : Var e.J.nparams → Expr P.ζ e.J.nlevels e.J.nparams) = Expr.var :=
    funext fun _ => rfl
  rw [hlp, hvp] at h1
  have h2 := ((P.E.get e.η).block.ctors e.sort c).fieldTele_map (P.E.get e.η).block stepSig e.η e.us .var
  have h3 := (((P.E.get e.η).block.map stepSig).ctors e.sort c).fieldTele_subst
    ((P.E.get e.η).block.map stepSig) (e.η.map stepSig) e.us .var (auxParams P b syn bev a)
  rw [h1, h2]
  simpa [Inductive.map] using h3.symm

/-- **Auxiliary field exchange in `DefeqNoRec` (`aux_toPos_substWF` & `aux_toPos_entry_typeEq`):**
transports the container's `RowFieldExchange` into `DefeqNoRec` over `E' := P.E.snoc (.inductive I)`,
instantiated at `e.us` and substituted by `auxParams a`! -/
theorem aux_field_exchange_noRec {rs : List Row} (hlay : BlockLayoutPos P.rows b syn rs)
    (a : Fin syn.registry.length) (c : Fin ((bev.entry a).J.nctors (bev.entry a).sort)) :
    let I := blockOf P b syn bev
    let E' := P.E.snoc (.inductive I)
    let stepSig : P.ζ ⟶ P.ζ.snoc (.inductive (blockSig P b syn bev)) := .step .refl
    let e := bev.entry a
    let perm := (bev.entryDecor a).ctorPerm (.inl e.sort) c
    let arity := e.J.allCtorArity (.inl e.sort) c
    let Γ_F := I.params.map stepSig ++ E'.allFieldTele .here Level.param .var (.inr a) c
    let Γ_src := I.params.map stepSig ++ (blockDecor P b syn bev).srcFields (.inr a) c
    let ρ : Ren (bev.fe.np + arity) (bev.fe.np + (blockSig P b syn bev).allCtorNfields (.inr a) c +
        (blockSig P b syn bev).allCtorNrecFields (.inr a) c) :=
      auxToPosRen (Nat.le_refl arity) (Nat.add_assoc _ _ _).symm perm
    E'[Γ_F] ⊢[.noRec] Leap.SessionTheory.Ren.toSubst ρ ⊣ Γ_src ∧
    ∀ f : Fin arity,
      TypeEqNoRec P.E I Γ_F
        (Γ_F.get ⟨bev.fe.np + f.val, by dsimp [blockSig, IndSig.allCtorNfields, IndSig.allCtorNrecFields, arity, IndSig.allCtorArity, e] at *; omega⟩)
        ((Γ_src.get ⟨bev.fe.np + (perm.toLean f).val, by
          have hlt := (perm.toLean f).isLt
          dsimp [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, arity, e] at hlt ⊢; omega⟩).rename ρ) := by
  intro I E' stepSig e perm arity Γ_F Γ_src ρ
  have hrfe := (aux_container_ctor_spec P b syn bev hlay a c).1
  let preStep : P.E.as ⟶ E'.as := Env.Prefix.step .refl
  have hMaps : HeadRuleSet.MapsTo preStep.sigs .all (HeadRuleSet.noRec (ζ₀ := P.ζ) (ι := blockSig P b syn bev)) := by
    intro sig η k _
    trivial
  have hauxP : E'[I.params.map (.step .refl)] ⊢[.noRec] auxParams P b syn bev a ⊣
      ((P.E.get e.η).block.params.map (.step .refl)){e.us} := by
    have hdPub := entryEv_d_substWF P b syn bev a
    intro q
    have hq := primMap_defeq P b syn bev (hdPub q)
    have hG : primMapCtx P b syn bev (bev.fe.paramsUp b.types.length) = I.params.map (.step .refl) := by
      simp only [primMapCtx, FormerEv.paramsUp, I, blockOf]
      exact axMapCtx_of_prefix (.step .refl) (primTerm P b syn bev) bev.fe.params
    have hT : primMap P b syn bev
        (((((bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block.params){e.us}).get q).subst e.d) =
        ((((P.E.get e.η).block.params.map (.step .refl)){e.us}).get q).subst (auxParams P b syn bev a) := by
      have hblkP : (bev.fe.pubEnv.get (e.η.map (famAxPrefix P.ζ syn.universes.length b.types.length))).block =
          (P.E.get e.η).block.map (famAxPrefix P.ζ syn.universes.length b.types.length) := by
        rw [axEnvAux_get_base]; exact Entry.block_map _ _
      rw [hblkP, primMap, ← axMap_subst]
      congr 1
      change axMap stepSig (primTerm P b syn bev)
          (Ctx.get q ((Ctx.map (famAxPrefix P.ζ syn.universes.length b.types.length) (P.E.get e.η).block.params){e.us})) =
        Ctx.get q ((Ctx.map stepSig (P.E.get e.η).block.params){e.us})
      rw [← Ctx.get_instL, ← Ctx.get_instL, Ctx.get_map, Ctx.get_map,
        ← Expr.map_instL, axMap_of_prefix, Expr.map_instL]
    rw [hG, hT] at hq
    exact hq
  -- Map `hrfe` (`toPosSubst` and per-field `TypeEq`) into `E'` at `.noRec`, instantiate `e.us`, substitute `auxParams a`!
  have hPosTele : TeleWFR E' .noRec (fun _ => True)
      (((P.E.get e.η).block.params.map (.step .refl)){e.us})
      (((posFields P.E e.η (.inl e.sort) c).map (.step .refl)){e.us}) := by
    have h1 : TeleWF P.E (fun _ => True) (P.E.get e.η).block.params (posFields P.E e.η (.inl e.sort) c) := by
      simpa [Tele.nil_append] using (teleWF_append_inv (teleWF_of_ctxWF hrfe.2.1)).2
    have h2 := (TeleWFR.map (K₂ := .noRec) preStep hMaps h1).instLevel (Q := fun _ => True) e.us fun _ => trivial
    simpa [preStep, Env.Prefix.sigs] using h2
  have hSubPos := SubstWFR.liftN hPosTele hauxP
  have hToPos_mapped : E'[((P.E.get e.η).block.params.map stepSig){e.us} ++
        ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}] ⊢[.noRec]
      (fun v : Var (e.J.nparams + arity) => if h : v.val < e.J.nparams then .var v else
        .var ⟨e.J.nparams + (perm.toMeta ⟨v.val - e.J.nparams, by have := v.isLt; dsimp [arity, e] at *; omega⟩).val,
          by have hlt := (perm.toMeta ⟨v.val - e.J.nparams, by have := v.isLt; dsimp [arity, e] at *; omega⟩).isLt; dsimp [arity, e] at hlt ⊢; omega⟩) ⊣
      (((P.E.get e.η).block.params.map stepSig){e.us} ++
        (((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
    intro v
    have h1 := (DefeqR.map preStep hMaps (hrfe.2.2.2.1 v)).instLevel e.us
    have hps : preStep.sigs = stepSig := rfl
    rw [hps, Ctx.map_append, Ctx.instL_append, Expr.map_subst, Expr.instL_subst] at h1
    have hfn : InstLevel.inst e.us (Subst.map stepSig (fun w : Var (e.J.nparams + arity) =>
        if h : w.val < e.J.nparams then (Expr.var w : Expr P.ζ e.J.nlevels (e.J.nparams + arity)) else
          Expr.var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).val,
            by have hlt := (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).isLt; dsimp [arity, e] at hlt ⊢; omega⟩)) =
        (fun w : Var (e.J.nparams + arity) => if h : w.val < e.J.nparams then Expr.var w else
          Expr.var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).val,
            by have hlt := (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).isLt; dsimp [arity, e] at hlt ⊢; omega⟩) := by
      funext w; dsimp only [InstLevel.inst, Subst.map]; split <;> rfl
    have hfn1 : InstLevel.inst e.us
        (Expr.map stepSig (if h : v.val < e.J.nparams then (Expr.var v : Expr P.ζ e.J.nlevels (e.J.nparams + arity)) else
          Expr.var ⟨e.J.nparams + (perm.toMeta ⟨v.val - e.J.nparams, by have := v.isLt; dsimp [arity, e] at *; omega⟩).val,
            by have hlt := (perm.toMeta ⟨v.val - e.J.nparams, by have := v.isLt; dsimp [arity, e] at *; omega⟩).isLt; dsimp [arity, e] at hlt ⊢; omega⟩)) =
        (if h : v.val < e.J.nparams then Expr.var v else
          Expr.var ⟨e.J.nparams + (perm.toMeta ⟨v.val - e.J.nparams, by have := v.isLt; dsimp [arity, e] at *; omega⟩).val,
            by have hlt := (perm.toMeta ⟨v.val - e.J.nparams, by have := v.isLt; dsimp [arity, e] at *; omega⟩).isLt; dsimp [arity, e] at hlt ⊢; omega⟩) := by
      split <;> rfl
    have hget : InstLevel.inst e.us (Expr.map stepSig
        (Ctx.get v ((P.E.get e.η).block.params ++ (bev.entryDecor a).srcFields (.inl e.sort) c))) =
        Ctx.get v (((P.E.get e.η).block.params.map stepSig){e.us} ++
          (((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
      rw [← Ctx.get_map, Ctx.get_instL, Ctx.map_append, Ctx.instL_append]
    change DefeqR E' .noRec _ _ _ _ at h1 ⊢
    rw [hfn1, hfn, hget] at h1
    exact h1
  -- Compose `hToPos_mapped` with `hSubPos`, then cast end by `(Nat.add_assoc _ _ _).symm`!
  have hComp : E'[I.params.map stepSig ++
        Ctx.substN (auxParams P b syn bev a) arity
          (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})] ⊢[.noRec]
      (fun v : Var (bev.fe.np + arity) => .var (perm.invRen (a := bev.fe.np) v)) ⊣
      (I.params.map stepSig ++ (blockDecor P b syn bev).srcFields (.inr a) c) := by
    have hIparamsWF : E'[I.params.map stepSig] ⊢[.noRec] ok := by
      have h1 := (TeleWFR.map (K₂ := .noRec) preStep hMaps bev.fe.params_wf).appendCtxWF .nil
      have hps : preStep.sigs = stepSig := rfl
      simpa [hps, Tele.nil_append, I, blockOf] using h1
    intro v
    dsimp only
    by_cases hv : v.val < bev.fe.np
    · -- Parameter variable `v < bev.fe.np`: `perm.invRen v = v`!
      have hinv : perm.invRen (a := bev.fe.np) v = v := by
        simp [Perm.invRen, hv]
      rw [hinv]
      have hΓposWF : E'[I.params.map stepSig ++
          Ctx.substN (auxParams P b syn bev a) arity
            (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})] ⊢[.noRec] ok :=
        (hPosTele.substitution hauxP).appendCtxWF hIparamsWF
      have hvar : E'[I.params.map stepSig ++
          Ctx.substN (auxParams P b syn bev a) arity
            (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})] ⊢[.noRec]
          .var v : (I.params.map stepSig ++
            Ctx.substN (auxParams P b syn bev a) arity
              (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})).get v := by
        have h1 := SubstWFR.id hΓposWF v
        change DefeqR E' .noRec _ (.var v) (.var v) (Expr.subst Subst.id _) at h1
        rwa [Expr.subst_id] at h1
      have hgetL : (I.params.map stepSig ++
          Ctx.substN (auxParams P b syn bev a) arity
            (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})).get v =
          ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        exact Ctx.get_append_wkLE (Γ := I.params.map stepSig) (Nat.le_add_right bev.fe.np arity)
          (Ctx.substN (auxParams P b syn bev a) arity
            (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})) ⟨v.val, hv⟩
      have hgetR : (I.params.map stepSig ++ (blockDecor P b syn bev).srcFields (.inr a) c).get v =
          ((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _)) := by
        exact Ctx.get_append_wkLE (Γ := I.params.map stepSig) (Nat.le_add_right bev.fe.np arity)
          ((blockDecor P b syn bev).srcFields (.inr a) c) ⟨v.val, hv⟩
      rw [hgetL] at hvar; rw [hgetR, Expr.rename_subst]
      have hfn : Subst.precomp (fun w : Var (bev.fe.np + arity) =>
            (Expr.var (perm.invRen (a := bev.fe.np) w) : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + arity)))
          (Fin.castLE (Nat.le_add_right bev.fe.np arity)) = fun w => .var (Fin.castLE (Nat.le_add_right bev.fe.np arity) w) := by
        funext w; simp only [Subst.precomp, Perm.invRen, Fin.val_castLE, w.isLt, ↓reduceDIte]
        exact congrArg Expr.var (Fin.ext rfl)
      rw [hfn]
      rw [← Expr.subst_id (((I.params.map stepSig).get ⟨v.val, hv⟩).rename (Fin.castLE (Nat.le_add_right _ _))),
        Expr.rename_subst] at hvar
      exact hvar
    · -- Field variable `bev.fe.np ≤ v.val`: comes from `hToPos_mapped` at `⟨e.J.nparams + (v.val - bev.fe.np), _⟩` substituted by `hSubPos`!
      have hv_ge : bev.fe.np ≤ v.val := Nat.le_of_not_lt hv
      have hpubLt : v.val - bev.fe.np < arity := by
        have := v.isLt; dsimp only [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, arity, e] at *; omega
      let v₀ : Var (e.J.nparams + arity) := ⟨e.J.nparams + (v.val - bev.fe.np), by omega⟩
      have h1 := (hToPos_mapped v₀).substitution hSubPos
      have hnotLt : ¬ (v₀.val < e.J.nparams) := by simp [v₀]
      simp only [hnotLt, ↓reduceDIte] at h1
      -- Match LHS of `h1` with `.var (perm.invRen v)` and RHS with `(Γ_src.get v).subst (fun w => .var (perm.invRen w))`!
      have hsubVar : (Expr.var ⟨e.J.nparams + (perm.toMeta ⟨v₀.val - e.J.nparams, by dsimp only [v₀, arity, e] at hpubLt ⊢; omega⟩).val, by
          have hlt := (perm.toMeta ⟨v₀.val - e.J.nparams, by dsimp only [v₀, arity, e] at hpubLt ⊢; omega⟩).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩).subst
          (Subst.liftN (auxParams P b syn bev a) arity) = .var (perm.invRen (a := bev.fe.np) v) := by
        have hna : ∀ (k : Nat) (j : Fin k),
            Subst.liftN (auxParams P b syn bev a) k (Fin.natAdd e.J.nparams j) = .var (Fin.natAdd bev.fe.np j) := by
          intro k; induction k with
          | zero => intro j; exact j.elim0
          | succ k ihk =>
            intro j; cases j using Fin.lastCases with
            | last =>
              change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams (Fin.last k)) = _
              rw [show Fin.natAdd e.J.nparams (Fin.last k) = Fin.last (e.J.nparams + k) from Fin.ext (by simp),
                Subst.lift_last]; exact congrArg Expr.var (Fin.ext (by simp))
            | cast j =>
              change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams j.castSucc) = _
              rw [show Fin.natAdd e.J.nparams j.castSucc = (Fin.natAdd e.J.nparams j).castSucc from Fin.ext (by simp),
                Subst.lift_castSucc, ihk j]
              simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd bev.fe.np j).isLt, ↓reduceDIte]
              exact congrArg Expr.var (Fin.ext (by simp))
        have h1' := hna arity (perm.toMeta ⟨v.val - bev.fe.np, hpubLt⟩)
        simpa [v₀, Perm.invRen, hv, Fin.natAdd] using h1'
      have hgetSubst : ((((P.E.get e.η).block.params.map stepSig){e.us} ++
          (((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}).get v₀).subst
          (Subst.comp (fun w : Var (e.J.nparams + arity) => if h : w.val < e.J.nparams then .var w else
            .var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp only [arity, e] at *; omega⟩).val,
              by have hlt := (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp only [arity, e] at *; omega⟩).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩)
            (Subst.liftN (auxParams P b syn bev a) arity)) =
          ((I.params.map stepSig ++ (blockDecor P b syn bev).srcFields (.inr a) c).get v).subst
            (fun w => .var (perm.invRen (a := bev.fe.np) w)) := by
        have hvEq : v = ⟨bev.fe.np + (v.val - bev.fe.np), by have := v.isLt; dsimp only [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, arity, e] at *; omega⟩ :=
          Fin.ext (by dsimp only; omega)
        conv_rhs => rw [hvEq, blockDecor_srcFields_inr_eq, Ctx.map_instL]
        have hgetS := ctx_get_substN_right (I.params.map stepSig)
          ((((P.E.get e.η).block.params.map stepSig){e.us}))
          (auxParams P b syn bev a)
          ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us})
          ⟨v.val - bev.fe.np, hpubLt⟩
        rw [hgetS, Expr.subst_subst]
        congr 1
        funext w
        by_cases hw : w.val < e.J.nparams
        · simp only [Subst.comp, hw, ↓reduceDIte, Expr.subst]
          have hca : ∀ (k : Nat) (q : Fin e.J.nparams),
              Subst.liftN (auxParams P b syn bev a) k (q.castAdd k) =
                (auxParams P b syn bev a q).rename (Fin.castAdd k) := by
            intro k; induction k with
            | zero => intro q; change auxParams P b syn bev a q = (auxParams P b syn bev a q).rename Ren.id; exact (Expr.rename_id _).symm
            | succ k ihk =>
              intro q; change (Subst.liftN (auxParams P b syn bev a) k).lift (q.castAdd k).castSucc = _
              rw [Subst.lift_castSucc, ihk q]
              simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
              congr 1; funext u; ext; simp [Ren.comp, Ren.wkFrom, show u.val < bev.fe.np + k by omega]
          have hw1 : w = (⟨w.val, hw⟩ : Fin e.J.nparams).castAdd arity := Fin.ext rfl
          rw [hw1, hca arity ⟨w.val, hw⟩, Expr.rename_subst]
          rw [← Expr.subst_id ((auxParams P b syn bev a ⟨w.val, hw⟩).rename (Fin.castAdd arity)), Expr.rename_subst]
          congr 1; funext u; simp only [Subst.precomp, Perm.invRen, Subst.id, Fin.val_castAdd, u.isLt, ↓reduceDIte]
          exact congrArg Expr.var (Fin.ext rfl)
        · simp only [Subst.comp, hw, ↓reduceDIte, Expr.subst]
          have hna : ∀ (k : Nat) (j : Fin k),
              Subst.liftN (auxParams P b syn bev a) k (Fin.natAdd e.J.nparams j) = .var (Fin.natAdd bev.fe.np j) := by
            intro k; induction k with
            | zero => intro j; exact j.elim0
            | succ k ihk =>
              intro j; cases j using Fin.lastCases with
              | last =>
                change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams (Fin.last k)) = _
                rw [show Fin.natAdd e.J.nparams (Fin.last k) = Fin.last (e.J.nparams + k) from Fin.ext (by simp),
                  Subst.lift_last]; exact congrArg Expr.var (Fin.ext (by simp))
              | cast j =>
                change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams j.castSucc) = _
                rw [show Fin.natAdd e.J.nparams j.castSucc = (Fin.natAdd e.J.nparams j).castSucc from Fin.ext (by simp),
                  Subst.lift_castSucc, ihk j]
                simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd bev.fe.np j).isLt, ↓reduceDIte]
                exact congrArg Expr.var (Fin.ext (by simp))
          have hwLt : w.val - e.J.nparams < arity := by have := w.isLt; dsimp only [arity, e] at *; omega
          have h1' := hna arity ⟨w.val - e.J.nparams, hwLt⟩
          have h2' := hna arity (perm.toMeta ⟨w.val - e.J.nparams, hwLt⟩)
          have hw1 : w = Fin.natAdd e.J.nparams ⟨w.val - e.J.nparams, hwLt⟩ := Fin.ext (by simp; omega)
          conv_rhs => rw [hw1]
          change Subst.liftN (auxParams P b syn bev a) arity (Fin.natAdd e.J.nparams (perm.toMeta ⟨w.val - e.J.nparams, hwLt⟩)) =
            Expr.subst (fun w => Expr.var (perm.invRen (a := bev.fe.np) w))
              (Subst.liftN (auxParams P b syn bev a) arity (Fin.natAdd e.J.nparams ⟨w.val - e.J.nparams, hwLt⟩))
          rw [h1', h2']
          simp only [Expr.subst, Perm.invRen, Fin.natAdd, show ¬ (bev.fe.np + (w.val - e.J.nparams) < bev.fe.np) by omega,
            ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [Expr.subst_subst] at h1
      rwa [hsubVar, hgetSubst] at h1
  -- Transport `hComp` and per-field `TypeEq` along `aux_allFieldTele_eq_substN_posFields` (pure `castEnd`)!
  have hΓF_eq : Γ_F = (I.params.map stepSig ++
      Ctx.substN (auxParams P b syn bev a) arity
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})).castEnd (Nat.add_assoc _ _ _).symm := by
    dsimp only [Γ_F]
    rw [aux_allFieldTele_eq_substN_posFields, Ctx.map_instL]
    have hcastApp : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G₁ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 bev.fe.np)
        (G₂ : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length bev.fe.np n₁),
        G₁ ++ G₂.castEnd hn = (G₁ ++ G₂).castEnd hn := by intro _ _ hn _ _; subst hn; rfl
    exact hcastApp _ _ _
  refine ⟨?_, ?_⟩
  · rw [hΓF_eq]
    have hcastSub : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
        (σ : Subst (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + arity) n₁),
        (E'[G] ⊢[.noRec] σ ⊣ Γ_src) →
        E'[G.castEnd hn] ⊢[.noRec] (fun w => (σ w).rename (Fin.cast hn)) ⊣ Γ_src := by
      intro n₁ _ hn _ _ h; subst hn
      have hfid : ∀ x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁,
          x.rename (Fin.cast (rfl : n₁ = n₁)) = x := fun x => Expr.rename_id x
      simpa only [Tele.castEnd, cast_eq, hfid] using h
    have h1 := hcastSub (Nat.add_assoc _ _ _).symm _ _ hComp
    have hfn : (fun w : Var (bev.fe.np + arity) =>
        ((Expr.var (perm.invRen (a := bev.fe.np) w) :
          Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length (bev.fe.np + arity))).rename
          (Fin.cast (Nat.add_assoc _ _ _).symm)) =
        Leap.SessionTheory.Ren.toSubst ρ := by
      funext w; rfl
    rwa [hfn] at h1
  · intro f
    have hEq0 := (hrfe.2.2.2.2.2.2.1 f).2
    have hEq0_m : E'[((P.E.get e.η).block.params.map stepSig){e.us} ++
          ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}] ⊢[.noRec]
        (Ctx.get ⟨e.J.nparams + f.val, by have := f.isLt; dsimp only [arity, e] at *; omega⟩
          (((P.E.get e.η).block.params.map stepSig){e.us} ++
            ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})) ≡
        ((Ctx.get ⟨e.J.nparams + (perm.toLean f).val, by have hlt := (perm.toLean f).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩
          (((P.E.get e.η).block.params.map stepSig){e.us} ++
            (((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us})).subst
          (fun w : Var (e.J.nparams + arity) => if h : w.val < e.J.nparams then .var w else
            .var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp only [arity, e] at *; omega⟩).val,
              by have hlt := (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp only [arity, e] at *; omega⟩).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩)) typ := by
      have h1 := (hEq0.map (K₂ := .noRec) preStep hMaps).instLevel e.us
      have hps : preStep.sigs = stepSig := rfl
      rw [hps, Ctx.map_append, Ctx.instL_append, Expr.map_subst, Expr.instL_subst] at h1
      have hfn : InstLevel.inst e.us (Subst.map stepSig (fun w : Var (e.J.nparams + arity) =>
          if h : w.val < e.J.nparams then (Expr.var w : Expr P.ζ e.J.nlevels (e.J.nparams + arity)) else
            Expr.var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).val,
              by have hlt := (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).isLt; dsimp [arity, e] at hlt ⊢; omega⟩)) =
          (fun w : Var (e.J.nparams + arity) => if h : w.val < e.J.nparams then Expr.var w else
            Expr.var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).val,
              by have hlt := (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp [arity, e] at *; omega⟩).isLt; dsimp [arity, e] at hlt ⊢; omega⟩) := by
        funext w; dsimp only [InstLevel.inst, Subst.map]; split <;> rfl
      have hgetL : InstLevel.inst e.us (Expr.map stepSig
          (Ctx.get ⟨e.J.nparams + f.val, by have := f.isLt; dsimp only [arity, e] at *; omega⟩
            ((P.E.get e.η).block.params ++ posFields P.E e.η (.inl e.sort) c))) =
          Ctx.get ⟨e.J.nparams + f.val, by have := f.isLt; dsimp only [arity, e] at *; omega⟩
            (((P.E.get e.η).block.params.map stepSig){e.us} ++
              ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) := by
        rw [← Ctx.get_map, Ctx.get_instL, Ctx.map_append, Ctx.instL_append]
      have hgetR : InstLevel.inst e.us (Expr.map stepSig
          (Ctx.get ⟨e.J.nparams + (perm.toLean f).val, by have hlt := (perm.toLean f).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩
            ((P.E.get e.η).block.params ++ (bev.entryDecor a).srcFields (.inl e.sort) c))) =
          Ctx.get ⟨e.J.nparams + (perm.toLean f).val, by have hlt := (perm.toLean f).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩
            (((P.E.get e.η).block.params.map stepSig){e.us} ++
              (((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}) := by
        rw [← Ctx.get_map, Ctx.get_instL, Ctx.map_append, Ctx.instL_append]
      change TypeEqR E' .noRec _ _ _ at h1 ⊢
      rw [hfn, hgetL, hgetR] at h1
      exact h1
    have hEq1 := hEq0_m.substitution hSubPos
    rw [hΓF_eq]
    have hcastTEq : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
        (A B : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁),
        TypeEqNoRec P.E I G A B →
        TypeEqNoRec P.E I (G.castEnd hn) (A.rename (Fin.cast hn)) (B.rename (Fin.cast hn)) := by
      intro n₁ _ hn _ _ _ h; subst hn
      have hfid : ∀ x : Expr (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length n₁,
          x.rename (Fin.cast (rfl : n₁ = n₁)) = x := fun x => Expr.rename_id x
      simpa only [Tele.castEnd, cast_eq, hfid] using h
    -- Match LHS and RHS of `hEq1` with `(Γ_pos.get (bev.fe.np + f))` and `(Γ_src.get (bev.fe.np + perm.toLean f)).rename perm.invRen`!
    have hL : ((((P.E.get e.η).block.params.map stepSig){e.us} ++
          ((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}).get
          ⟨e.J.nparams + f.val, by have := f.isLt; omega⟩).subst
          (Subst.liftN (auxParams P b syn bev a) arity) =
        (I.params.map stepSig ++
          Ctx.substN (auxParams P b syn bev a) arity
            (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})).get
          ⟨bev.fe.np + f.val, by have := f.isLt; omega⟩ := by
      exact (ctx_get_substN_right (I.params.map stepSig)
        (((P.E.get e.η).block.params.map stepSig){e.us})
        (auxParams P b syn bev a)
        (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}) f).symm
    have hR : ((((((P.E.get e.η).block.params.map stepSig){e.us} ++
          (((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us}).get
          ⟨e.J.nparams + (perm.toLean f).val, by have hlt := (perm.toLean f).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩).subst
          (fun w : Var (e.J.nparams + arity) => if h : w.val < e.J.nparams then .var w else
            .var ⟨e.J.nparams + (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp only [arity, e] at *; omega⟩).val,
              by have hlt := (perm.toMeta ⟨w.val - e.J.nparams, by have := w.isLt; dsimp only [arity, e] at *; omega⟩).isLt; dsimp only [arity, e] at hlt ⊢; omega⟩)).subst
          (Subst.liftN (auxParams P b syn bev a) arity)) =
        (Γ_src.get ⟨bev.fe.np + (perm.toLean f).val, by have hlt := (perm.toLean f).isLt; dsimp only [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, arity, e] at hlt ⊢; omega⟩).rename
          (perm.invRen (a := bev.fe.np)) := by
      rw [Expr.subst_subst]
      dsimp only [Γ_src]
      conv_rhs => rw [blockDecor_srcFields_inr_eq, Ctx.map_instL]
      have hgetS := ctx_get_substN_right (I.params.map stepSig)
        (((P.E.get e.η).block.params.map stepSig){e.us})
        (auxParams P b syn bev a)
        ((((bev.entryDecor a).srcFields (.inl e.sort) c).map stepSig){e.us})
        (perm.toLean f)
      rw [hgetS, Expr.subst_rename]
      congr 1; funext w
      by_cases hw : w.val < e.J.nparams
      · simp only [Subst.comp, hw, ↓reduceDIte, Expr.subst]
        have hca : ∀ (k : Nat) (q : Fin e.J.nparams),
            Subst.liftN (auxParams P b syn bev a) k (q.castAdd k) =
              (auxParams P b syn bev a q).rename (Fin.castAdd k) := by
          intro k; induction k with
          | zero => intro q; change auxParams P b syn bev a q = (auxParams P b syn bev a q).rename Ren.id; exact (Expr.rename_id _).symm
          | succ k ihk =>
            intro q; change (Subst.liftN (auxParams P b syn bev a) k).lift (q.castAdd k).castSucc = _
            rw [Subst.lift_castSucc, ihk q]
            simp only [Expr.wk, Expr.wkFrom, Expr.rename_rename]
            congr 1; funext u; ext; simp [Ren.comp, Ren.wkFrom, show u.val < bev.fe.np + k by omega]
        have hw1 : w = (⟨w.val, hw⟩ : Fin e.J.nparams).castAdd arity := Fin.ext rfl
        conv_lhs => rw [hw1]
        conv_rhs => rw [hw1]
        change Subst.liftN (auxParams P b syn bev a) arity ((⟨w.val, hw⟩ : Fin e.J.nparams).castAdd arity) =
          (Subst.liftN (auxParams P b syn bev a) arity ((⟨w.val, hw⟩ : Fin e.J.nparams).castAdd arity)).rename (perm.invRen (a := bev.fe.np))
        rw [hca arity ⟨w.val, hw⟩, Expr.rename_rename]
        congr 1; funext u; ext; simp [Ren.comp, Perm.invRen, u.isLt]
      · simp only [Subst.comp, hw, ↓reduceDIte, Expr.subst]
        have hna : ∀ (k : Nat) (j : Fin k),
            Subst.liftN (auxParams P b syn bev a) k (Fin.natAdd e.J.nparams j) = .var (Fin.natAdd bev.fe.np j) := by
          intro k; induction k with
          | zero => intro j; exact j.elim0
          | succ k ihk =>
            intro j; cases j using Fin.lastCases with
            | last =>
              change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams (Fin.last k)) = _
              rw [show Fin.natAdd e.J.nparams (Fin.last k) = Fin.last (e.J.nparams + k) from Fin.ext (by simp),
                Subst.lift_last]; exact congrArg Expr.var (Fin.ext (by simp))
            | cast j =>
              change (Subst.liftN (auxParams P b syn bev a) k).lift (Fin.natAdd e.J.nparams j.castSucc) = _
              rw [show Fin.natAdd e.J.nparams j.castSucc = (Fin.natAdd e.J.nparams j).castSucc from Fin.ext (by simp),
                Subst.lift_castSucc, ihk j]
              simp only [Expr.wk, Expr.wkFrom, Expr.rename, Ren.wkFrom, (Fin.natAdd bev.fe.np j).isLt, ↓reduceDIte]
              exact congrArg Expr.var (Fin.ext (by simp))
        have hwLt : w.val - e.J.nparams < arity := by have := w.isLt; dsimp only [arity, e] at *; omega
        have hw1 : w = Fin.natAdd e.J.nparams ⟨w.val - e.J.nparams, hwLt⟩ := Fin.ext (by simp; omega)
        conv_rhs => rw [hw1]
        change Subst.liftN (auxParams P b syn bev a) arity (Fin.natAdd e.J.nparams (perm.toMeta ⟨w.val - e.J.nparams, hwLt⟩)) =
          (Subst.liftN (auxParams P b syn bev a) arity (Fin.natAdd e.J.nparams ⟨w.val - e.J.nparams, hwLt⟩)).rename
            (perm.invRen (a := bev.fe.np))
        rw [hna arity, hna arity]
        simp [Expr.rename, Perm.invRen, Fin.natAdd]
    have hEq2 : TypeEqNoRec P.E I
        (I.params.map stepSig ++
          Ctx.substN (auxParams P b syn bev a) arity
            (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us}))
        ((I.params.map stepSig ++
          Ctx.substN (auxParams P b syn bev a) arity
            (((posFields P.E e.η (.inl e.sort) c).map stepSig){e.us})).get ⟨bev.fe.np + f.val, by have := f.isLt; omega⟩)
        ((Γ_src.get ⟨bev.fe.np + (perm.toLean f).val, by have hlt := (perm.toLean f).isLt; dsimp only [blockSig, IndSig.allCtorArity, IndSig.allCtorNfields, IndSig.allCtorNrecFields, arity, e] at hlt ⊢; omega⟩).rename
          (perm.invRen (a := bev.fe.np))) := by
      rw [hL, hR] at hEq1; exact hEq1
    have hEq3 := hcastTEq (Nat.add_assoc _ _ _).symm _ _ _ hEq2
    have hgetCast : ∀ {n₁ n₂ : Nat} (hn : n₁ = n₂)
        (G : Ctx (P.ζ.snoc (.inductive (blockSig P b syn bev))) syn.universes.length 0 n₁)
        (v : Var n₁),
        (G.get v).rename (Fin.cast hn) = Ctx.get (v.cast hn) (G.castEnd hn) := by
      intro n₁ _ hn _ _; subst hn
      have hfid : Fin.cast (rfl : n₁ = n₁) = Ren.id := rfl
      rw [hfid, Expr.rename_id]; rfl
    rw [hgetCast, Expr.rename_rename] at hEq3
    exact hEq3

end S3

end Model

