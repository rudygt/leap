import Layered.Check.ModuleReplayEq

/-!
# Evidence plans, `OriginGraphOK`, `originEmbedding_at_address`, and `RootPremises`

Completes the prefix-wide M4 import structures of `ideas/kernel-soundness/module-interface.md`:
1. Finite evidence trees `SectionPlan`, `leaves`, constructive `buildPlan` selecting the least
   eligible earlier publication (terminating by strong induction on `a.event.val`),
   `buildPlan_least_writer`, and `allWriter_no_leaves`.
2. `originEmbeddingFn`, `OriginGraphOK`, and `originEmbedding_at_address`
   (`module-interface.md:705–709`), proving that the unique origin-matched receiver placement in
   prefix `j` agrees with `recv.placement.place` at the row's qualified address (both for local
   members and for dependency members in the direct closure).
3. `LeafPrefixesOK`, `CatalogueAndLedgerAtRoot`, `RootAssignment`, `SharedDependenciesAgree`,
   and `RootPremises` (`module-interface.md:618–625, 782–792, 808–814`), with
   `sourceChainAlignment_of_originGraph` and `import_section_replayEq_of_plan` feeding directly
   into `ModuleReplayEq.import_section_replayEq`.
-/

set_option autoImplicit false

open CategoryTheory Aeneas Aeneas.Std Kernel Metalean Metalean.Checker.Value
open Leap.EndStatement ModuleWire Leap.SessionTheory Leap.ModuleTheory
open Leap.Refinement.Models Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Session Layered.Terms Layered.Check

namespace Layered.Check.ModuleCodec

/-! ### 1. Finite evidence plans (`SectionPlan`, `leaves`, `buildPlan`) -/

/-- A finite evidence plan for acquisition `a` (`ideas/kernel-soundness/module-interface.md:601–605`):
either an external root (when no earlier publication in `p` is eligible for `a`), or an eligible
earlier writer publication `w` together with subplans for every acquisition `a' ∈ NeedsAt w`
supporting `w`'s producing slice. -/
inductive SectionPlan {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) : Acq p → Type where
  | external (a : Acq p) (hNoWriter : ∀ w : Product p, ¬ Eligible w a) :
      SectionPlan NeedsAt a
  | writer (a : Acq p) (w : Product p) (hElig : Eligible w a)
      (children : ∀ a' ∈ NeedsAt w, SectionPlan NeedsAt a') :
      SectionPlan NeedsAt a

/-- The external-root acquisitions (leaves) of a finite evidence plan (`module-interface.md:722–724`). -/
def SectionPlan.leaves {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} :
    {a : Acq p} → SectionPlan NeedsAt a → List (Acq p)
  | _, .external a _ => [a]
  | _, .writer _ w _ children =>
    (NeedsAt w).attach.flatMap fun ⟨a', h⟩ => (children a' h).leaves

/-- Every leaf in a `SectionPlan` has no eligible earlier writer in `p`. -/
theorem SectionPlan.leaf_no_writer {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} :
    ∀ {a : Acq p} (plan : SectionPlan NeedsAt a) {l : Acq p},
      l ∈ plan.leaves → ∀ w : Product p, ¬ Eligible w l
  | _, .external a hNo, l, hl => by
    simp only [SectionPlan.leaves, List.mem_singleton] at hl
    subst hl
    exact hNo
  | _, .writer _ w _ children, l, hl => by
    simp only [SectionPlan.leaves, List.mem_flatMap] at hl
    obtain ⟨⟨a', ha'⟩, _, hMem⟩ := hl
    exact leaf_no_writer (children a' ha') hMem

/-- A plan is all-writer when every node in it uses `.writer` (no `.external` leaf). -/
def SectionPlan.AllWriter {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} :
    {a : Acq p} → SectionPlan NeedsAt a → Prop
  | _, .external _ _ => False
  | _, .writer _ w _ children => ∀ a' (h : a' ∈ NeedsAt w), (children a' h).AllWriter

/-- An all-writer plan has zero external root obligations (`module-interface.md:629`). -/
theorem SectionPlan.allWriter_leaves_empty {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} :
    ∀ {a : Acq p} (plan : SectionPlan NeedsAt a), plan.AllWriter → plan.leaves = []
  | _, .external _ _, h => h.elim
  | _, .writer _ w _ children, h => by
    simp only [SectionPlan.leaves, List.flatMap_eq_nil_iff]
    intro ⟨a', ha'⟩ _
    exact allWriter_leaves_empty (children a' ha') (h a' ha')

/-- Well-foundedness condition on `NeedsAt`: every acquisition supporting a writer `w`'s producing
slice occurred strictly before `w`'s commit event. -/
def NeedsEarlier {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) : Prop :=
  ∀ (w : Product p) (a' : Acq p), a' ∈ NeedsAt w → a'.event.val < w.event.val

/-- Pick the minimum-event-index eligible writer for `a`, when at least one eligible writer exists. -/
noncomputable def leastEligibleWriter {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (a : Acq p) (hEx : ∃ w : Product p, Eligible w a) :
    { w : Product p // Eligible w a ∧ ∀ w' : Product p, Eligible w' a → w.event.val ≤ w'.event.val } := by
  classical
  let P : Nat → Prop := fun n => ∃ w : Product p, Eligible w a ∧ w.event.val = n
  have hP : ∃ n, P n := by
    obtain ⟨w, hw⟩ := hEx
    exact ⟨w.event.val, w, hw, rfl⟩
  let nMin := Nat.find hP
  have hSpec : P nMin := Nat.find_spec hP
  let w := Classical.choose hSpec
  have hw : Eligible w a ∧ w.event.val = nMin := Classical.choose_spec hSpec
  refine ⟨w, hw.1, fun w' hw' => ?_⟩
  rw [hw.2]
  exact Nat.find_min' hP ⟨w', hw', rfl⟩

/-- Constructive evidence-plan builder (`ideas/kernel-soundness/module-interface.md:627`):
recursing by strong induction on `a.event.val`, inspects whether any earlier publication is
eligible for `a`; if so, selects the least such publication and recurses on its strictly earlier
`NeedsAt w` acquisitions; otherwise returns `.external a`. -/
noncomputable def buildPlan {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) (hLt : NeedsEarlier NeedsAt) (a : Acq p) :
    SectionPlan NeedsAt a :=
  WellFounded.fix
    (InvImage.wf (fun x : Acq p => x.event.val) Nat.lt_wfRel.wf)
    (fun a ih =>
      @dite _ (∃ w : Product p, Eligible w a) (Classical.propDecidable _)
        (fun hEx =>
          let ⟨w, hwElig, _⟩ := leastEligibleWriter a hEx
          SectionPlan.writer a w hwElig fun a' ha' =>
            ih a' (Nat.lt_trans (hLt w a' ha') hwElig.1))
        (fun hNo => SectionPlan.external a (fun w hw => hNo ⟨w, hw⟩)))
    a

/-- Whenever an eligible earlier publication exists for `a`, `buildPlan` selects a `.writer` node
whose event index is minimal among all eligible writers for `a`. -/
theorem buildPlan_least_writer {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) (hLt : NeedsEarlier NeedsAt)
    (a : Acq p) (hEx : ∃ w : Product p, Eligible w a) :
    ∃ (w : Product p) (hw : Eligible w a)
      (ch : ∀ a' ∈ NeedsAt w, SectionPlan NeedsAt a'),
      buildPlan NeedsAt hLt a = SectionPlan.writer a w hw ch ∧
      ∀ w' : Product p, Eligible w' a → w.event.val ≤ w'.event.val := by
  have hEq : buildPlan NeedsAt hLt a =
      let ⟨w, hwElig, _⟩ := leastEligibleWriter a hEx
      SectionPlan.writer a w hwElig fun a' ha' =>
        buildPlan NeedsAt hLt a' := by
    conv_lhs => unfold buildPlan
    rw [WellFounded.fix_eq]
    dsimp only
    rw [dite_eq_left hEx]
    rfl
  exact ⟨(leastEligibleWriter a hEx).val, (leastEligibleWriter a hEx).property.1,
    fun a' _ => buildPlan NeedsAt hLt a', hEq, (leastEligibleWriter a hEx).property.2⟩

/-- Whenever no earlier publication is eligible for `a`, `buildPlan` produces `.external a`. -/
theorem buildPlan_external {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (NeedsAt : Product p → List (Acq p)) (hLt : NeedsEarlier NeedsAt)
    (a : Acq p) (hNo : ∀ w : Product p, ¬ Eligible w a) :
    buildPlan NeedsAt hLt a = SectionPlan.external a hNo := by
  conv_lhs => unfold buildPlan
  rw [WellFounded.fix_eq]
  dsimp only
  have hNotEx : ¬ ∃ w : Product p, Eligible w a := fun ⟨w, hw⟩ => hNo w hw
  rw [dite_eq_right hNotEx]

/-- Convert a `SectionPlan` node for `a` into a `SelectedNode a` (from `ModuleReplayEq.lean`),
given the root source on leaves and writer source projection on eligible writers. -/
def SectionPlan.toSelectedNode {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    {NeedsAt : Product p → List (Acq p)} {a : Acq p}
    (plan : SectionPlan NeedsAt a)
    (leafSource : ∀ (l : Acq p), (∀ w, ¬ Eligible w l) →
      { S : SectionSource // ExternalBytesEq l S })
    (writerSource : ∀ (w : Product p), Eligible w a →
      { S : SectionSource // ExternalBytesEq a S }) :
    SelectedNode a :=
  match plan with
  | .external a hNo =>
    let ⟨S, hExt⟩ := leafSource a hNo
    SelectedNode.external S hExt
  | .writer _ w hElig _ =>
    let ⟨S, hExt⟩ := writerSource w hElig
    SelectedNode.writer w hElig S hExt

/-! ### 2. `OriginGraphOK` and `originEmbedding_at_address` (`module-interface.md:702–711, 868–875`) -/

/-- Partial origin-embedding map `originEmbeddingFn O t o` (`module-interface.md:702–709`):
returns the unique row placement in `t` whose origin equals `O.org o`, if one exists. -/
noncomputable def originEmbeddingFn (O : Origins Nat) (t : ModuleCut Nat) (o : Placement) :
    Option Placement :=
  ((t.rows id).find? fun r => decide (O.org r.occ = O.org o)).map PlacedRow.occ

/-- Under within-cut origin injectivity (`OrgInj id O t`), if `t` contains a row at placement `o'`
with `O.org o' = O.org o`, then `originEmbeddingFn O t o = some o'`. -/
theorem originEmbeddingFn_eq_some {O : Origins Nat} {t : ModuleCut Nat}
    (hInj : OrgInj id O t) {o o' : Placement}
    (hIn : o' ∈ (t.rows id).map PlacedRow.occ) (hOrg : O.org o' = O.org o) :
    originEmbeddingFn O t o = some o' := by
  unfold originEmbeddingFn
  cases hFind : (t.rows id).find? (fun r => decide (O.org r.occ = O.org o)) with
  | none =>
    exfalso
    obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hIn
    have hNe := List.find?_eq_none.mp hFind r hr
    simp only [hOrg, decide_true] at hNe
    exact hNe trivial
  | some r =>
    have hrIn : r ∈ t.rows id := List.mem_of_find?_eq_some hFind
    have hrSat : O.org r.occ = O.org o :=
      of_decide_eq_true (List.find?_some (p := fun r : PlacedRow Nat => decide (O.org r.occ = O.org o)) hFind)
    have hSame : r.occ = o' :=
      hInj (List.mem_map_of_mem hrIn) hIn (hrSat.trans hOrg.symm)
    simp only [Option.map_some, hSame]

/-- Whenever `originEmbeddingFn O t o = some o'`, `o'` lies in `t`'s rows and shares `o`'s origin. -/
theorem originEmbeddingFn_mem {O : Origins Nat} {t : ModuleCut Nat} {o o' : Placement}
    (h : originEmbeddingFn O t o = some o') :
    o' ∈ (t.rows id).map PlacedRow.occ ∧ O.org o' = O.org o := by
  unfold originEmbeddingFn at h
  obtain ⟨r, hFind, rfl⟩ := Option.map_eq_some_iff.mp h
  exact ⟨List.mem_map_of_mem (List.mem_of_find?_eq_some hFind),
    of_decide_eq_true (List.find?_some (p := fun r : PlacedRow Nat => decide (O.org r.occ = O.org o)) hFind)⟩

/-- `OriginGraphOK O D` (`ideas/kernel-soundness/module-interface.md:868–875`):
within-cut origin injectivity across the diagram, home-item origin bijection, and well-foundedness
of the origin dependency order. -/
structure OriginGraphOK (O : Origins Nat) (D : TDiagramM) : Prop where
  cutInj : ∀ t, D.inDom t → OrgInj id O t
  homeBijection : ∀ (x : ModuleItem Nat) (r : PlacedRow Nat),
    r ∈ x.rows id →
    ∃ r' ∈ (O.homeItem (O.orgRec x)).rows id, O.org r'.occ = O.org r.occ
  homeUnique : ∀ (x : ModuleItem Nat) κ,
    ∀ r ∈ x.rows id, ∀ r' ∈ (O.homeItem κ).rows id, O.org r.occ = O.org r'.occ → O.orgRec x = κ
  wf : WellFounded fun (κ μ : O.OrgRec) =>
    ∃ r ∈ (O.homeItem κ).rows id, ∃ r' ∈ (O.home₀ μ).rows id, O.org r'.occ = O.org r.occ

private theorem prefix_rows_subset {t₁ t₂ : ModuleCut Nat} (h : t₁.IsPrefix t₂) :
    ∀ r ∈ t₁.rows id, r ∈ t₂.rows id := by
  induction h with
  | refl => intro _ hr; exact hr
  | push x _ ih => intro r hr; exact List.mem_append_left _ (ih r hr)

private theorem isPrefix_trans_ep {a b c : ModuleCut Nat} (h1 : a.IsPrefix b) (h2 : b.IsPrefix c) :
    a.IsPrefix c := by
  induction h2 with
  | refl => exact h1
  | push x _ ih => exact .push x ih

private theorem imported_isPrefix_ep (u : ModuleCut Nat) (rs : List (ReplayBlock Nat)) :
    u.IsPrefix (u.imported rs) := by
  induction rs generalizing u with
  | nil => exact .refl u
  | cons b rs ih => exact isPrefix_trans_ep (.push (.replay b) (.refl u)) (ih (u.push (.replay b)))

private theorem imported_take_rows_mem {t₀ : ModuleCut Nat} {bs : List (ReplayBlock Nat)}
    {j : Nat} {i : Nat} (hi : i < j) (hbl : i < bs.length)
    {rr : ReplayRow Nat} (hrr : rr ∈ (bs[i]'hbl).rows)
    (hDec : (decodeName id rr.cells rr.key).isSome) :
    rr.atReceiver ∈ ((t₀.imported (bs.take j)).rows id).map PlacedRow.occ := by
  have hTakeSplit : bs.take j = bs.take i ++ bs[i]'hbl :: (bs.drop (i + 1)).take (j - (i + 1)) := by
    have h1 : bs.take j = bs.take (i + 1) ++ (bs.drop (i + 1)).take (j - (i + 1)) := by
      have hmin : i + 1 ≤ j := hi
      rw [← List.take_append_drop (i + 1) (bs.take j), List.take_take, Nat.min_eq_left hmin,
        List.drop_take]
    rw [h1, List.take_succ_eq_append_getElem hbl, List.append_assoc, List.singleton_append]
  have hInStep : rr.atReceiver ∈
      (((t₀.imported (bs.take i)).push (.replay (bs[i]'hbl))).rows id).map PlacedRow.occ := by
    obtain ⟨nm, hNm⟩ := Option.isSome_iff_exists.mp hDec
    refine List.mem_map.mpr ⟨⟨nm, rr.atReceiver, rr.installed, rr.cells, decide rr.installed.Safe⟩, ?_, rfl⟩
    simp only [ModuleCut.rows, List.mem_append]
    right
    simp only [ModuleItem.rows, List.mem_filterMap, ReplayRow.placed]
    exact ⟨rr, hrr, by rw [hNm]; rfl⟩
  have hCutEq : t₀.imported (bs.take j) =
      ((t₀.imported (bs.take i)).push (.replay (bs[i]'hbl))).imported
        ((bs.drop (i + 1)).take (j - (i + 1))) := by
    rw [hTakeSplit]
    suffices ∀ (u : ModuleCut Nat) (xs ys : List (ReplayBlock Nat)),
        u.imported (xs ++ ys) = (u.imported xs).imported ys from
      (this t₀ _ _).trans rfl
    intro u xs ys
    induction xs generalizing u with
    | nil => rfl
    | cons b rs ih => exact ih (u.push (.replay b))
  rw [hCutEq]
  have hPre := imported_isPrefix_ep ((t₀.imported (bs.take i)).push (.replay (bs[i]'hbl)))
    ((bs.drop (i + 1)).take (j - (i + 1)))
  obtain ⟨r, hr, hOcc⟩ := List.mem_map.mp hInStep
  exact List.mem_map.mpr ⟨r, prefix_rows_subset hPre r hr, hOcc⟩

/-- **`originEmbedding_at_address`** (`ideas/kernel-soundness/module-interface.md:705–709`):
at prefix `j` of a returning acquisition `recv : ReceiverAt I a`, for any source row placement `o`
with qualified address `addr` whose origin matches the receiver placement `recv.placement.place addr`
(either a local member in one of the first `j` blocks of `recv.localReturn.blocks`, or a
previously installed dependency member in `t₀`), the unique origin embedding `originEmbeddingFn`
into `t₀.imported (recv.localReturn.blocks.take j.val)` equals `recv.placement.place addr`. -/
theorem originEmbedding_at_address {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (recv : ReceiverAt I a) {O : Origins Nat} {t₀ : ModuleCut Nat}
    (j : Fin (recv.localReturn.blocks.length + 1))
    (hOrgInj : OrgInj id O (t₀.imported (recv.localReturn.blocks.take j.val)))
    (o : Placement) (addr : RowAddress)
    (hCase :
      -- Case 1: local member in one of the first `j` blocks
      (∃ (i : Nat) (_hi : i < j.val) (hbl : i < recv.localReturn.blocks.length)
         (rr : ReplayRow Nat),
         rr ∈ (recv.localReturn.blocks[i]'hbl).rows ∧
         recv.placement.place addr = some rr.atReceiver ∧
         O.org rr.atReceiver = O.org o ∧
         (decodeName id rr.cells rr.key).isSome) ∨
      -- Case 2: previously installed dependency member present in `t₀`
      (∃ (key : U32) (o_dep : Placement),
         DependencyDeclAt recv.localReturn.before recv.localReturn.bind.imports.direct.val addr key ∧
         recv.placement.place addr = some o_dep ∧
         o_dep ∈ (t₀.rows id).map PlacedRow.occ ∧
         O.org o_dep = O.org o)) :
    originEmbeddingFn O (t₀.imported (recv.localReturn.blocks.take j.val)) o =
      recv.placement.place addr := by
  rcases hCase with ⟨i, hi, hbl, rr, hrr, hPlace, hOrg, hDec⟩ | ⟨_, o_dep, _, hPlace, hInPre, hOrg⟩
  · rw [hPlace]
    exact originEmbeddingFn_eq_some hOrgInj (imported_take_rows_mem hi hbl hrr hDec) hOrg
  · rw [hPlace]
    have hPre := imported_isPrefix_ep t₀ (recv.localReturn.blocks.take j.val)
    obtain ⟨r, hr, hOcc⟩ := List.mem_map.mp hInPre
    exact originEmbeddingFn_eq_some hOrgInj
      (List.mem_map.mpr ⟨r, prefix_rows_subset hPre r hr, hOcc⟩) hOrg

/-- Lifting pointwise `originEmbedding_at_address` equations across all rows of `src j` produces
`OriginEmbedding id O (src j) (t₀.imported (recv.localReturn.blocks.take j.val)) φ`. -/
theorem originEmbedding_of_address_map {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    (recv : ReceiverAt I a) {O : Origins Nat} {t₀ : ModuleCut Nat}
    {src : Fin (recv.localReturn.blocks.length + 1) → ModuleCut Nat}
    {φ : Placement → Placement}
    (hAt : ∀ (j : Fin (recv.localReturn.blocks.length + 1)) (o : Placement),
      o ∈ ((src j).rows id).map PlacedRow.occ →
      ∃ addr,
        originEmbeddingFn O (t₀.imported (recv.localReturn.blocks.take j.val)) o =
          recv.placement.place addr ∧
        recv.placement.place addr = some (φ o)) :
    ∀ j : Fin (recv.localReturn.blocks.length + 1),
      OriginEmbedding id O (src j) (t₀.imported (recv.localReturn.blocks.take j.val)) φ := by
  intro j o ho
  obtain ⟨addr, hEmb, hPlace⟩ := hAt j o ho
  exact originEmbeddingFn_mem (hEmb.trans hPlace)

/-! ### 3. `LeafPrefixesOK`, `CatalogueAndLedgerAtRoot`, `RootPremises` (`module-interface.md:618–625, 782–814`) -/

/-- `LeafPrefixesOK C S src` (`ideas/kernel-soundness/module-interface.md:808–814`):
every prefix of the external source `S` along its virtual chain `src` satisfies `QuotUniqueAt`,
`EnvWF`, `CatOKM`, `CutSemM`, and every local block step satisfies `BindingsExtendT` at
`S.prefixes.extension j` and `S.prefixes.addedRoles j`. -/
structure LeafPrefixesOK (C : CaptureData Nat) (S : SectionSource)
    (src : Fin (S.localBlocks.length + 1) → ModuleCut Nat) : Prop where
  quotUnique : ∀ j, QuotUniqueAt id C (src j)
  envWF : ∀ j, EnvWF (S.prefixes.atPrefix j).E
  catOK : ∀ j, CatOKM (src j) (S.prefixes.atPrefix j)
  cutSem : ∀ j, CutSemM id C (src j) (S.prefixes.atPrefix j)
  steps : ∀ j : Fin S.localBlocks.length,
    BindingsExtendT (S.prefixes.atPrefix j.castSucc) (S.prefixes.atPrefix j.succ)
      (S.prefixes.extension j) (S.prefixes.addedRoles j)

/-- `CatalogueAndLedgerAtRoot S cut` (`ideas/kernel-soundness/module-interface.md:782–785`):
the root world's catalogue covers `cut` (`CatOKM cut S.world`), every safe source address has its
role and unsafe addresses have none, and every axiom head of `S.world` is accounted for in `S.ledger`. -/
structure CatalogueAndLedgerAtRoot (S : SectionSource) (cut : ModuleCut Nat) : Prop where
  catOK : CatOKM cut S.world
  addrRole : ∀ addr sr, (S.localDomain addr ∨ S.depDomain addr) →
    S.atRow addr = some sr → S.sourcePlacement addr = some sr.occ →
    (sr.safeRecord = true → (S.role addr).isSome) ∧
    (sr.safeRecord = false → S.role addr = none)
  ledgerComplete : ∀ (nl : Nat) (η : Head S.world.ζ (.const .axiom nl)),
    ∃ ax ∈ S.ledger, ax.row.params.length = nl ∧
      S.world.coord ax.occ = some (.const .axiom nl η)

/-- A root assignment supplies a `SectionSource` for every external leaf acquisition in `L`. -/
def RootAssignment {LaterOp : Type → Type} {p : EndPrefix LaterOp} (L : List (Acq p)) :=
  (a : { x : Acq p // x ∈ L }) → SectionSource

/-- Overlap agreement across fixed external roots (`ideas/kernel-soundness/module-interface.md:787–791`):
any two selected leaf sources agreeing on a forced dependency address share the same origin. -/
def SharedDependenciesAgree {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (O : Origins Nat) (L : List (Acq p)) (R : RootAssignment L) : Prop :=
  ∀ (a₁ a₂ : { x : Acq p // x ∈ L }) (addr : RowAddress) (o₁ o₂ : Placement),
    (R a₁).depDomain addr → (R a₂).depDomain addr →
    (R a₁).sourcePlacement addr = some o₁ →
    (R a₂).sourcePlacement addr = some o₂ →
    O.org o₁ = O.org o₂

/-- `RootPremises` (`ideas/kernel-soundness/module-interface.md:620–625`):
every leaf in `L` satisfies `ExternalBytesEq`, `EnvWF`, `CatalogueAndLedgerAtRoot`, and
`LeafPrefixesOK`, and all forced overlaps satisfy `SharedDependenciesAgree`. -/
structure RootPremises {LaterOp : Type → Type} {p : EndPrefix LaterOp}
    (C : CaptureData Nat) (O : Origins Nat) (L : List (Acq p)) (R : RootAssignment L)
    (leafCuts : ∀ a : { x : Acq p // x ∈ L },
      Fin ((R a).localBlocks.length + 1) → ModuleCut Nat) : Prop where
  externalBytes : ∀ a : { x : Acq p // x ∈ L }, ExternalBytesEq a.val (R a)
  envWF : ∀ a : { x : Acq p // x ∈ L }, EnvWF (R a).world.E
  catLedger : ∀ a : { x : Acq p // x ∈ L },
    CatalogueAndLedgerAtRoot (R a) (leafCuts a (Fin.last _))
  leafPrefixes : ∀ a : { x : Acq p // x ∈ L }, LeafPrefixesOK C (R a) (leafCuts a)
  sharedAgree : SharedDependenciesAgree O L R

/-! ### 4. Composing `OriginGraphOK`, `LeafPrefixesOK`, and `buildPlan` into `ReplayEq` -/

/-- Build a `SourceChainAlignment` directly from `LeafPrefixesOK` and `originEmbedding_at_address`
(no manual `OriginEmbedding` or `BindingsExtendT` step hypothesis needed). -/
def sourceChainAlignment_of_originGraph {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {C : CaptureData Nat} {O : Origins Nat} {D₀ : TDiagramM} {t₀ : ModuleCut Nat}
    (recv : ReceiverAt I a) (S : SectionSource)
    (hShape : recv.localReturn.blocks.length = S.localBlocks.length)
    (src : Fin (recv.localReturn.blocks.length + 1) → ModuleCut Nat)
    (srcItem : Fin recv.localReturn.blocks.length → ModuleItem Nat)
    (srcIn₀ : ∀ j, D₀.inDom (src j))
    (srcPush : ∀ j : Fin recv.localReturn.blocks.length, src j.succ = (src j.castSucc).push (srcItem j))
    (eSrc : Nat)
    (hSrcRoot : (src (Fin.last recv.localReturn.blocks.length)).root = .fresh eSrc)
    (hSameRec : ∀ j : Fin recv.localReturn.blocks.length,
      O.orgRec (.replay (recv.localReturn.blocks[j])) = O.orgRec (srcItem j))
    (hLeaf : LeafPrefixesOK C S (fun j => src (j.cast (congrArg (· + 1) hShape.symm))))
    (hPrefixWorld : ∀ j : Fin (S.localBlocks.length + 1),
      S.prefixes.atPrefix j = D₀.world _ (srcIn₀ (j.cast (congrArg (· + 1) hShape.symm))))
    (φ : Placement → Placement)
    (hAt : ∀ (j : Fin (recv.localReturn.blocks.length + 1)) (o : Placement),
      o ∈ ((src j).rows id).map PlacedRow.occ →
      ∃ addr,
        originEmbeddingFn O (t₀.imported (recv.localReturn.blocks.take j.val)) o =
          recv.placement.place addr ∧
        recv.placement.place addr = some (φ o))
    (hPlaceAgrees : ∀ addr o_s o_r,
      S.sourcePlacement addr = some o_s → recv.placement.place addr = some o_r → φ o_s = o_r)
    (hLocalDom : ∀ addr, S.localDomain addr ↔
      (localDirectoryMember recv.localReturn.sectionId recv.localReturn.layout addr).isSome)
    (hDepDom : ∀ addr, S.depDomain addr ↔
      ∃ key, DependencyDeclAt recv.localReturn.before recv.localReturn.bind.imports.direct.val addr key)
    (hInstalled : ∀ row ∈ recv.localReturn.blocks.flatMap (·.rows),
      ∃ addr, S.localDomain addr ∧ recv.placement.place addr = some row.atReceiver)
    (hSafeMatches : ∀ addr o_r, recv.placement.place addr = some o_r → S.role addr = none →
      o_r ∉ (t₀.imported recv.localReturn.blocks).safeOccs id) :
    SourceChainAlignment recv S O D₀ t₀ where
  src := src
  srcItem := srcItem
  srcIn₀ := srcIn₀
  srcPush := srcPush
  eSrc := eSrc
  hSrcRoot := hSrcRoot
  hSameRec := hSameRec
  φ := φ
  hEmbed := originEmbedding_of_address_map recv hAt
  hShape := hShape
  hPrefixWorld := hPrefixWorld
  hSrcSteps := hLeaf.steps
  hPlaceAgrees := hPlaceAgrees
  hLocalDom := hLocalDom
  hDepDom := hDepDom
  hInstalled := hInstalled
  hSafeMatches := hSafeMatches

/-- **Plan-Driven `ReplayEq` Theorem:**
given a constructive evidence plan `plan := buildPlan NeedsAt hLt a` (or any `SectionPlan NeedsAt a`),
root premises `RootPremises` on its external leaves (and writer projections on eligible writers),
`OriginGraphOK`, and `ModuleTheory.module_arms`, produces a monotone diagram extension `D₀.Le D'`
realizing `t₀.imported recv.localReturn.blocks` with `Inv`, `CutOKM`, and `ReplayEq` on the
plan's selected node. -/
theorem import_section_replayEq_of_plan {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p}
    {NeedsAt : Product p → List (Acq p)}
    {fullInd : Bool} {C : CaptureData Nat} {O : Origins Nat} {Base : BasePred}
    (recv : ReceiverAt I a)
    (plan : SectionPlan NeedsAt a)
    (leafSource : ∀ (l : Acq p), (∀ w, ¬ Eligible w l) →
      { S : SectionSource // ExternalBytesEq l S })
    (writerSource : ∀ (w : Product p), Eligible w a →
      { S : SectionSource // ExternalBytesEq a S })
    (arc : ArcGetMutLaw) (mapErr : MapErrOkLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (preInput : ModuleInputAt recv.localReturn.before a.event.val)
    (unmasked : recv.localReturn.before.views.partial_definitions.val = [])
    {D₀ : TDiagramM} {t₀ : ModuleCut Nat} (ht₀ : D₀.inDom t₀)
    (inv₀ : Inv fullInd C O Base D₀)
    (hMono : ∀ D, D₀.Le D → BaseMono Base D)
    {eTgt : Nat} (hTgtRoot : t₀.root = .fresh eTgt)
    (hGraph : OriginGraphOK O D₀)
    (align : SourceChainAlignment recv (plan.toSelectedNode leafSource writerSource).source O D₀ t₀)
    (hReloc : ∀ srcN srcD srcL srcT,
      WireSourceAt (plan.toSelectedNode leafSource writerSource).source recv.localReturn.records
        srcN srcD srcL srcT →
      Nonempty (SourceReloc recv (plan.toSelectedNode leafSource writerSource).source
        srcN srcD srcL srcT))
    (hBlockStep : ∀ (D : TDiagramM) (pre : List (ReplayBlock Nat)) (blk : ReplayBlock Nat)
      (suf : List (ReplayBlock Nat)),
      recv.localReturn.blocks = pre ++ blk :: suf →
      D₀.Le D →
      (ht : D.inDom (t₀.imported pre)) →
      Inv fullInd C O Base D →
      ∃ φ : Placement → Placement,
        let srcItem := O.homeItem (O.orgRec (.replay blk))
        ¬ D.inDom ((t₀.imported pre).push (.replay blk)) ∧
        C.qualifiedReplay blk = false ∧
        OrgInj id O ((t₀.imported pre).push (.replay blk)) ∧
        Set.InjOn φ {o | o ∈ (srcItem.rows id).map (·.occ)} ∧
        ((srcItem.rows id).map (·.occ)).Nodup ∧
        List.Forall₂ (fun (sr : PlacedRow Nat) (rr : ReplayRow Nat) =>
          (plan.toSelectedNode leafSource writerSource).source.localDomain rr.address ∧
          (plan.toSelectedNode leafSource writerSource).source.atRow rr.address = some sr ∧
          recv.placement.place rr.address = some rr.atReceiver ∧
          rr.atReceiver = φ sr.occ ∧
          O.org rr.atReceiver = O.org sr.occ ∧
          (decodeName id rr.cells rr.key).isSome)
          (srcItem.rows id) blk.rows ∧
        (∀ ρ : Reloc,
          ItemPlaced O φ srcItem (.replay blk) →
          (∀ sr ∈ srcItem.rows id, ∀ rr ∈ ((ModuleItem.replay blk).rows id),
            rr.occ = φ sr.occ → RowPlaced sr.cells rr.cells ρ sr.row rr.row) →
          Nonempty (TransportReady D C O (t₀.imported pre) (.replay blk) ht))) :
    ∃ (D' : TDiagramM) (hLe : D₀.Le D')
      (hd' : D'.inDom (t₀.imported recv.localReturn.blocks)),
      Inv fullInd C O Base D' ∧
      CutOKM fullInd C O Base D' (t₀.imported recv.localReturn.blocks) hd' ∧
      ReplayEq [plan.toSelectedNode leafSource writerSource] recv
        (D'.world t₀ (hLe.inDom ht₀)) (D'.world _ hd') := by
  let node := plan.toSelectedNode leafSource writerSource
  refine import_section_replayEq recv ([node]) (List.cons_ne_nil node List.nil)
    arc mapErr mapErrOk preInput unmasked ht₀ inv₀ hMono hTgtRoot hGraph.homeUnique
    (fun n hn => by
      simp only [List.mem_singleton] at hn
      subst hn
      exact align)
    (fun n hn srcN srcD srcL srcT hWire => by
      simp only [List.mem_singleton] at hn
      subst hn
      exact hReloc srcN srcD srcL srcT hWire)
    (fun D pre blk suf hSplit hLe ht hInv => by
      obtain ⟨φ, hRest⟩ := hBlockStep D pre blk suf hSplit hLe ht hInv
      exact ⟨node, List.mem_singleton_self _, φ, hRest⟩)

end Layered.Check.ModuleCodec
