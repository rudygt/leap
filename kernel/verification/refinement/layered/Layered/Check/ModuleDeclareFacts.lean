import Layered.Check.ModuleImportBridge
import Layered.Check.ModuleOwnerTrace
import Layered.Check.CallDecls
import Layered.Check.MutualDecls
import Layered.Check.CallFacts
import LeapRefinement.EndStatement.ModulePlans

/-!
# Module Declaration Facts & Exact A2 Manifest Dependency Corollaries

1. **Exact A2 `ModulePlans` corollaries (`Product.depAddresses`, `Acq.depAddresses`):**
   - `ArtifactToolchainOK`: inductive invariant (`of_empty`, `of_frame`, `after_enter_module`,
     `after_writer`, `after_import`) tracking toolchain uniformity across installed module
     imports and the active module's direct imports.
   - `WriterAt.depAddresses_of_input` and `WriterAt.depAddresses_at_return`: tie
     `Product.depAddresses prod` directly to the writer's resolved direct imports and
     sparse dependencies (`InstalledSectionIdAt`), unconditionally under `RegistryOwnership`
     and `ArtifactToolchainOK`.
   - `ReceiverLocalAt.depAddresses_of_input`: ties `Acq.depAddresses a` unconditionally on any
     reachable input (`RegistryOwnership l.before`) to the receiver's resolved direct imports
     and sparse registry entries (`SparseRefAt` + `InstalledSectionIdAt`).
2. **`register_installed` preservation of `M1InputFacts` fields under an active module view:**
   - `display_name_step_and_flat`, `views_register_visible_mono`, and `register_installed_facts`:
     `parse.views.Input.register_installed` performs only `NameStep` updates on `env` (preserving
     `name_map.flat`, `decls`, `DeclsClosed`, `LiteralAdmission`, `base_verdicts`, `JobsReady`)
     and monotone owner registration on `views` (preserving `DepClosed` whenever the active
     module's closure includes itself).
3. **`quotient.declare` on an import-root input (`inp.root = true`) and full `declare`:**
   - `quotient_nameMapFlat_anyRoot` and `quotient_declsClosed_anyRoot`: lift `quotient_nameMapFlat`
     and `quotient_declsClosed` to arbitrary `inp.root : Bool`.
   - `declare_nameMapFlat_full`: removes both `(hroot : inp.root = false)` and
     `(hidle : inp.views.current = none)` from `declare`'s name-map preservation.
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel
open Leap.EndStatement ModuleWire Leap.Refinement.Fixpoint
open Leap.Refinement.Terms Leap.Refinement.Levels
open Layered.Terms Layered.Session Layered.Nbe Layered.Nbe.Physical

namespace Layered.Check.ModuleCodec

/-! ### 1. Exact A2 `ModulePlans` corollaries (`Product.depAddresses` and `Acq.depAddresses`) -/

/-- Toolchain closure invariant for native artifact registries and active native modules:
1. Every transitive artifact dependency of an installed artifact shares its toolchain.
2. Every proper ancestor in a registered native active module's closure comes through
   `views.direct_imports`.
3. Every installed artifact was registered at an ordinal strictly earlier than any active view. -/
structure ArtifactToolchainOK (input : parse.Input) : Prop where
  installed : ∀ m d em ed,
    parse.views.Input.artifact_imports input m d = .ok true →
    moduleMapGet input.views.artifacts m = .ok (some em) →
    moduleMapGet input.views.artifacts d = .ok (some ed) →
    (alloc.sync.Arc.deref ed).toolchain = (alloc.sync.Arc.deref em).toolchain
  active : ∀ m cur od,
    input.views.current = some cur →
    moduleMapGet input.views.modules m = .ok (some cur) →
    (∃ nm, parse.views.Input.native_module_name input m = .ok (some nm)) →
    cur ≠ od →
    parse.views.ModuleViews.includes input.views cur od = .ok true →
    ∃ p ∈ input.views.direct_imports.val, ∃ op,
      moduleMapGet input.views.modules p = .ok (some op) ∧
      parse.views.ModuleViews.includes input.views op od = .ok true
  installedBeforeActive : ∀ m em om cur,
    moduleMapGet input.views.artifacts m = .ok (some em) →
    input.views.current = some cur →
    moduleMapGet input.views.modules m = .ok (some om) →
    om.val < cur.val
  installedRegistered : ∀ m em,
    moduleMapGet input.views.artifacts m = .ok (some em) →
    ∃ om, moduleMapGet input.views.modules m = .ok (some om)

theorem ArtifactToolchainOK.of_empty {input : parse.Input}
    (hCur : input.views.current = none)
    (hArt : ∀ m, moduleMapGet input.views.artifacts m = Result.ok none) :
    ArtifactToolchainOK input where
  installed m _ em _ _ hm _ := by rw [hArt] at hm; cases Result.ok_injective hm
  active _ _ _ hc := by rw [hCur] at hc; cases hc
  installedBeforeActive _ _ _ _ _ hc := by rw [hCur] at hc; cases hc
  installedRegistered m em hm := by rw [hArt] at hm; cases Result.ok_injective hm

theorem ArtifactToolchainOK.of_frame {before after : parse.Input}
    (prior : ArtifactToolchainOK before)
    (hArt : ∀ m, moduleMapGet after.views.artifacts m = moduleMapGet before.views.artifacts m)
    (hMod : ∀ m, moduleMapGet after.views.modules m = moduleMapGet before.views.modules m)
    (hClos : after.views.closures = before.views.closures)
    (hCur : after.views.current = before.views.current)
    (hDir : after.views.direct_imports = before.views.direct_imports)
    (hNat : after.views.native_modules = before.views.native_modules) :
    ArtifactToolchainOK after where
  installed m d em ed hImp hm hd := by
    have hImp' : parse.views.Input.artifact_imports before m d = Result.ok true := by
      unfold parse.views.Input.artifact_imports parse.views.ModuleViews.includes at hImp ⊢
      change Aeneas.Std.bind (moduleMapGet after.views.modules m) _ = _ at hImp
      rw [hMod m] at hImp
      obtain ⟨om, hom, hImp⟩ := bind_eq_ok hImp
      cases om with
      | none => cases Result.ok_injective hImp
      | some om =>
        change Aeneas.Std.bind (moduleMapGet after.views.modules d) _ = _ at hImp
        rw [hMod d] at hImp
        obtain ⟨od, hod, hImp⟩ := bind_eq_ok hImp
        cases od with
        | none => cases Result.ok_injective hImp
        | some od =>
          change Aeneas.Std.bind (moduleMapGet before.views.modules m) _ = _
          rw [hom, bind_ok]
          change Aeneas.Std.bind (moduleMapGet before.views.modules d) _ = _
          rw [hod, bind_ok]
          simpa only [hClos] using hImp
    exact prior.installed m d em ed hImp' ((hArt m).symm.trans hm) ((hArt d).symm.trans hd)
  active m cur od hc hm hnat hne hinc := by
    have hIncB : parse.views.ModuleViews.includes before.views cur od = Result.ok true := by
      unfold parse.views.ModuleViews.includes at hinc ⊢; rwa [← hClos]
    have hNatB : ∃ nm, parse.views.Input.native_module_name before m = Result.ok (some nm) := by
      obtain ⟨nm, hnm⟩ := hnat
      refine ⟨nm, ?_⟩
      unfold parse.views.Input.native_module_name at hnm ⊢
      simpa only [hNat] using hnm
    obtain ⟨p, hp, op, hop, hincp⟩ :=
      prior.active m cur od (hCur.symm.trans hc) ((hMod m).symm.trans hm) hNatB hne hIncB
    refine ⟨p, hDir.symm ▸ hp, op, (hMod p).trans hop, ?_⟩
    unfold parse.views.ModuleViews.includes; rwa [hClos]
  installedBeforeActive m em om cur hm hc hmod :=
    prior.installedBeforeActive m em om cur ((hArt m).symm.trans hm)
      (hCur.symm.trans hc) ((hMod m).symm.trans hmod)
  installedRegistered m em hm := by
    obtain ⟨om, hom⟩ := prior.installedRegistered m em ((hArt m).symm.trans hm)
    exact ⟨om, (hMod m).trans hom⟩

private theorem vec_u32_ne_false_eq {a b : alloc.vec.Vec U32}
    (h : alloc.vec.partial_eq.PartialEqVec.ne core.cmp.PartialEqU32 a b = Result.ok false) :
    a.val = b.val := by
  unfold alloc.vec.partial_eq.PartialEqVec.ne at h
  split at h
  · rename_i hlen
    have hu : ∀ x y : U32, core.cmp.PartialEqU32.ne x y = Result.ok (!decide (x = y)) := fun _ _ => rfl
    have key : ∀ (xs ys : List U32), xs.length = ys.length →
        List.anyM (fun x => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1) (xs.zip ys) = Result.ok false →
        xs = ys := by
      intro xs
      induction xs with
      | nil => intro ys hl _; cases ys with | nil => rfl | cons _ _ => simp at hl
      | cons x xs ih =>
        intro ys hl ha
        cases ys with
        | nil => simp at hl
        | cons y ys =>
          rw [List.zip_cons_cons, List.anyM_cons] at ha
          change (core.cmp.PartialEqU32.ne x y >>= fun b => if b = true then pure true else
            List.anyM (fun x : U32 × U32 => match x with | (x0, x1) => core.cmp.PartialEqU32.ne x0 x1)
              (xs.zip ys)) = Result.ok false at ha
          rw [hu x y, bind_tc_ok] at ha
          by_cases hxy : x = y
          · subst hxy
            simp only [decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at ha
            exact congrArg (x :: ·) (ih ys (by simpa using hl) ha)
          · simp only [decide_eq_false hxy, Bool.not_false, ↓reduceIte] at ha
            cases Result.ok_injective ha
    exact key a.val b.val hlen h
  · cases Result.ok_injective h

theorem WriterBinds.direct_imports_eq {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section} (call : WriterBinds inst hasher before after cp arg tag product) :
    call.imports.direct.val = before.views.direct_imports.val := by
  have observed := call.resolve
  unfold parse.artifact.Input.artifact_commit_imports at observed
  obtain ⟨_, _, observed⟩ := bind_eq_ok observed
  split at observed
  · iterate 2 obtain ⟨_, _, observed⟩ := bind_eq_ok observed
    split at observed
    · obtain ⟨_, _, observed⟩ := bind_eq_ok observed
      cases Result.ok_injective observed
    · obtain ⟨selected, _, observed⟩ := bind_eq_ok observed
      cases selected with
      | Err _ => cases Result.ok_injective observed
      | Ok imports =>
        obtain ⟨bNe, hbNe, observed⟩ := bind_eq_ok observed
        cases bNe with
        | true =>
          simp only [↓reduceIte] at observed
          obtain ⟨_, _, observed⟩ := bind_eq_ok observed
          cases Result.ok_injective observed
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at observed
          cases core.result.Result.Ok.inj (Result.ok_injective observed)
          exact vec_u32_ne_false_eq hbNe
  · obtain ⟨_, _, observed⟩ := bind_eq_ok observed
    cases Result.ok_injective observed

/-- At every returning commit (`WriterAt`) on a reachable input (`RegistryOwnership w.before`,
`ArtifactToolchainOK w.before`), `Product.depAddresses prod` equals `some (directSids, sparseSids)`
unconditionally: `directSids` matches `w.bind.imports.modules` entry by entry (`InstalledSectionIdAt`)
and `sparseSids` matches the encoded sparse dependency slice entry by entry (`InstalledSectionIdAt`). -/
theorem WriterAt.depAddresses_of_input {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {prod : Product p}
    (w : WriterAt I prod)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (own : RegistryOwnership w.before) (tc : ArtifactToolchainOK w.before) :
    ∃ directSids sparseSids,
      Product.depAddresses prod = some (directSids, sparseSids) ∧
      w.records.manifest.toolchain = Product.checkingIdentity prod ∧
      List.Forall₂ InstalledSectionIdAt w.bind.imports.modules.val directSids ∧
      ∃ sparse : Slice (alloc.sync.Arc parse.artifact.Installed),
        List.Forall₂ InstalledSectionIdAt sparse.val sparseSids := by
  obtain ⟨hToolEq, hDirect, sparse, _, hSpClos, hSpSid⟩ := w.manifest_dependencies_at_return
  obtain ⟨hDirMap, hDirForall⟩ := w.bind.direct_imports_at
  have hDirEq := w.bind.direct_imports_eq
  obtain ⟨cur, hCur, hModCur, hNatCur⟩ := w.bind.entry_module
  obtain ⟨hClosEq, _, _, _, hModsEq, _⟩ := artifact_commit_owner_registry w.bind.closeModule mapErrOk
  have hDirectByMod : ∀ pMod ∈ w.before.views.direct_imports.val,
      ∃ ep, moduleMapGet w.before.views.artifacts pMod = Result.ok (some ep) ∧
        (alloc.sync.Arc.deref ep).toolchain = w.module.toolchain := by
    intro pMod hp
    rw [← hDirEq, hDirMap] at hp
    obtain ⟨req, hReqMem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, hi, hReqAt⟩ := List.mem_iff_getElem.mp hReqMem
    have hLen := hDirForall.length_eq
    have hAt := (List.forall₂_iff_get.mp hDirForall).2 i hi (hLen ▸ hi)
    simp only [List.get_eq_getElem, hReqAt] at hAt
    exact ⟨w.bind.imports.modules.val[i]'(hLen ▸ hi), hAt.1, hAt.2.2⟩
  have hSpTools : ∀ e ∈ sparse.val, (alloc.sync.Arc.deref e).toolchain = w.module.toolchain := by
    intro e he
    obtain ⟨dep, hImpClosed, hArtClosed⟩ := hSpClos e he
    have hArtBefore : moduleMapGet w.before.views.artifacts dep = Result.ok (some e) :=
      (w.bind.inner_registry mapErrOk dep).symm.trans hArtClosed
    obtain ⟨src, dst, hSrcC, hDstC, hNe, hIncC⟩ := artifact_imports_fields hImpClosed
    have hSrcB : moduleMapGet w.before.views.modules w.module.index = Result.ok (some src) :=
      (hModsEq w.module.index).symm.trans hSrcC
    have hDstB : moduleMapGet w.before.views.modules dep = Result.ok (some dst) :=
      (hModsEq dep).symm.trans hDstC
    have hSrcEq : src = cur := Option.some.inj (Result.ok_injective (hSrcB.symm.trans hModCur))
    subst hSrcEq
    have hIncB : parse.views.ModuleViews.includes w.before.views src dst = Result.ok true := by
      unfold parse.views.ModuleViews.includes at hIncC ⊢
      rwa [← hClosEq]
    obtain ⟨pMod, hpMem, op, hOpMod, hOpInc⟩ :=
      tc.active w.module.index src dst hCur hModCur ⟨w.module.name, hNatCur⟩ hNe hIncB
    obtain ⟨ep, hEpArt, hEpTool⟩ := hDirectByMod pMod hpMem
    by_cases hEqOp : op = dst
    · subst hEqOp
      have hModEq : pMod = dep := own.ordinalInj hOpMod hDstB
      subst hModEq
      have hEntryEq : ep = e := Option.some.inj (Result.ok_injective (hEpArt.symm.trans hArtBefore))
      exact hEntryEq ▸ hEpTool
    · have hImpPD : parse.views.Input.artifact_imports w.before pMod dep = Result.ok true := by
        unfold parse.views.Input.artifact_imports
        change Aeneas.Std.bind (moduleMapGet w.before.views.modules pMod) _ = Result.ok true
        rw [hOpMod, bind_ok]
        change Aeneas.Std.bind (moduleMapGet w.before.views.modules dep) _ = Result.ok true
        rw [hDstB, bind_ok]
        simp [hEqOp, hOpInc]
      exact (tc.installed pMod dep ep e hImpPD hEpArt hArtBefore).trans hEpTool
  refine ⟨_, _, ?_, hToolEq, hDirect, sparse, hSpSid hSpTools⟩
  simp only [Product.depAddresses, Product.bytes, manifestDependencies, w.decoded, Option.map_some]

/-- When `enter_module_view` succeeds and the returned `identities` entry at the registered
ordinal is `some _`, every direct import in `imports` appears in `after.views.direct_imports`. -/
private theorem enter_module_direct_imports_of_identity {before after : parse.Input}
    {module : U32} {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    {owner : U32} {idVal : alloc.sync.Arc Str}
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after))
    (hOwnerEnd : owner.val = before.views.closures.len.val)
    (hId : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord after.views.identities
      (UScalar.cast .Usize owner) = Result.ok (some idVal)) :
    ∀ p ∈ imports.val, p ∈ after.views.direct_imports.val := by
  unfold parse.views.Input.enter_module_view at call
  dsimp only at call
  split at call
  · obtain ⟨_, _, call⟩ := bind_eq_ok call; cases Result.ok_injective call
  · split at call
    · obtain ⟨_, _, call⟩ := bind_eq_ok call; cases Result.ok_injective call
    · obtain ⟨noMasks, _, call⟩ := bind_eq_ok call
      obtain ⟨ready, checked, call⟩ := bind_eq_ok call
      cases ready with
      | inr pair =>
        obtain ⟨ret, receiver⟩ := pair
        have refused : ∃ e, ret = .Err e := by
          cases noMasks with
          | true => exact nomatch Result.ok_injective checked
          | false =>
            obtain ⟨_, _, checked⟩ := bind_eq_ok checked
            split at checked
            · exact nomatch Result.ok_injective checked
            · obtain ⟨_, _, checked⟩ := bind_eq_ok checked
              cases Sum.inr.inj (Result.ok_injective checked)
              exact ⟨_, rfl⟩
        obtain ⟨_, rfl⟩ := refused
        cases Result.ok_injective call
      | inl _ =>
        dsimp only at call
        iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
        split at call
        · obtain ⟨_, _, call⟩ := bind_eq_ok call; cases Result.ok_injective call
        · obtain ⟨⟨added, views⟩, hAdd, call⟩ := bind_eq_ok call
          cases added with
          | Err _ => cases Result.ok_injective call
          | Ok val =>
            obtain ⟨reg⟩ := add_module_registration hAdd
            have hValEq : val = owner :=
              UScalar.eq_of_val_eq (reg.ordinalAtEnd.trans hOwnerEnd.symm)
            subst hValEq
            obtain ⟨⟨masked, maskedViews, environment⟩, _, call⟩ := bind_eq_ok call
            obtain ⟨⟨selected, _, _, mv2⟩, _, call⟩ := bind_eq_ok call
            cases selected with
            | Err _ =>
              iterate 2 obtain ⟨_, _, call⟩ := bind_eq_ok call
              cases Result.ok_injective call
            | Ok _ =>
              simp only [lift, bind_ok] at call
              obtain ⟨o1, hO1, call⟩ := bind_eq_ok call
              obtain ⟨v, hV, call⟩ := bind_eq_ok call
              obtain ⟨b5, _, call⟩ := bind_eq_ok call
              have hViewsEq : after.views = { mv2 with direct_imports := v } := by
                split at call
                · obtain ⟨s1, hclear, call⟩ := bind_eq_ok call
                  unfold parse.transaction.Input.clear_checking_stores_for_mask at hclear
                  obtain ⟨s2, hdeps, call⟩ := bind_eq_ok call
                  unfold parse.Input.clear_dependencies at hdeps
                  iterate 2 obtain ⟨_, _, hdeps⟩ := bind_eq_ok hdeps
                  cases Result.ok_injective hdeps
                  cases Result.ok_injective call
                  exact congrArg parse.Input.views (refresh_context_progress hclear).1
                · obtain ⟨s1, href, call⟩ := bind_eq_ok call
                  obtain ⟨s2, hdeps, call⟩ := bind_eq_ok call
                  unfold parse.Input.clear_dependencies at hdeps
                  iterate 2 obtain ⟨_, _, hdeps⟩ := bind_eq_ok hdeps
                  cases Result.ok_injective hdeps
                  cases Result.ok_injective call
                  exact congrArg parse.Input.views (refresh_context_progress href).1
              rw [hViewsEq] at hId
              dsimp only at hId
              have hO1Eq : o1 = some idVal := Result.ok_injective (hO1.symm.trans hId)
              subst hO1Eq
              simp only [core.option.Option.is_some, Option.isSome, ↓reduceIte] at hV
              have hExt := Leap.Refinement.Models.vec_extend_from_slice_val (fun _ => rfl) hV
              intro p hp
              rw [hViewsEq]
              dsimp only
              rw [hExt]
              exact List.mem_append_right _ hp

/-- Entering a module view (`enter_module_view`) preserves `ArtifactToolchainOK` onto `after`. -/
theorem ArtifactToolchainOK.after_enter_module {before after : parse.Input}
    {module : U32} {text : Str} {imports : Slice U32} {axioms : Slice (U32 × U32)}
    {prior : U32 → Option env.Decl}
    (arc : ArcGetMutLaw)
    (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = [])
    (identityWF : BaseLenWF before.views.identities)
    (identityLength : before.views.identities.len = before.views.closures.len)
    (ordinals : ModuleOrdinals before.views)
    (order : ClosureOrder before.views)
    (call : parse.views.Input.enter_module_view before module text imports axioms = Result.ok (.Ok (), after))
    (tc : ArtifactToolchainOK before) :
    ArtifactToolchainOK after := by
  obtain ⟨_, _, _, _, hArtEq, _, registered, owner, ⟨registration⟩, hModsEq, hClosEq, hCurEq,
    hIdEq, _, _, hNatEq, _, _, _, _, _, _, _⟩ :=
    enter_module_mask_frame arc table unmasked call
  have hClosExt := (base_push_extends_and_index (r := alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord)
    order.length registration.closureAppend).1
  have hAfterMod : ∀ key, moduleMapGet after.views.modules key =
      if key = module then Result.ok (some owner) else moduleMapGet before.views.modules key := by
    intro key
    rw [hModsEq]
    simpa only [moduleMapGet, MapRecord.record, id_eq] using
      map_get_insert _ _ _ _ _ _ PairU32U32.Insts.Leap_kernelStoragePageRecord core.clone.CloneU32 lawfulEq_u32
        (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32
        registration.moduleIndexInsert key
  have hArtNeModule : ∀ m em, moduleMapGet before.views.artifacts m = Result.ok (some em) → m ≠ module := by
    intro m em hArtM hEq
    subst hEq
    obtain ⟨om, hom⟩ := tc.installedRegistered m em hArtM
    have hFresh := registration.indexFresh
    rw [hom] at hFresh
    cases Result.ok_injective hFresh
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro m d em ed hImpA hArtM hArtD
    rw [hArtEq] at hArtM hArtD
    obtain ⟨om, od, hModMA, hModDA, hNe, hIncA⟩ := artifact_imports_fields hImpA
    have hIncReg : parse.views.ModuleViews.includes registered om od = Result.ok true := by
      unfold parse.views.ModuleViews.includes at hIncA ⊢
      rwa [← hClosEq]
    have hmNe : m ≠ module := hArtNeModule m em hArtM
    have hdNe : d ≠ module := hArtNeModule d ed hArtD
    rw [hAfterMod m, ite_eq_right hmNe] at hModMA
    rw [hAfterMod d, ite_eq_right hdNe] at hModDA
    have homLt : om.val < before.views.closures.len.val := ordinals.1 m om hModMA
    have hIncBefore : parse.views.ModuleViews.includes before.views om od = Result.ok true := by
      have hSelf := order.refl om homLt
      unfold parse.views.ModuleViews.includes at hSelf hIncReg ⊢
      simp only [lift, bind_ok] at hSelf hIncReg ⊢
      obtain ⟨bits, hBits, _⟩ := bind_eq_ok hSelf
      rw [hClosExt.index hBits, bind_ok] at hIncReg
      rw [hBits, bind_ok]
      exact hIncReg
    have hImpB : parse.views.Input.artifact_imports before m d = Result.ok true := by
      unfold parse.views.Input.artifact_imports
      change Aeneas.Std.bind (moduleMapGet before.views.modules m) _ = Result.ok true
      rw [hModMA, bind_ok]
      change Aeneas.Std.bind (moduleMapGet before.views.modules d) _ = Result.ok true
      rw [hModDA, bind_ok]
      simp [hNe, hIncBefore]
    exact tc.installed m d em ed hImpB hArtM hArtD
  · intro curMod cur ow hCur hModCur hNat hNe hIncA
    rw [hCurEq] at hCur
    cases Option.some.inj hCur
    have hModEq : curMod = module := by
      by_contra hNeMod
      rw [hAfterMod curMod, ite_eq_right hNeMod] at hModCur
      have hLt := ordinals.1 curMod owner hModCur
      have hEnd := registration.ordinalAtEnd
      omega
    subst hModEq
    obtain ⟨idText, hNatText⟩ := hNat
    rw [native_name_get] at hNatText
    obtain ⟨idOpt, hNatOpt, hNatBind⟩ := bind_eq_ok hNatText
    cases idOpt with
    | none => cases Result.ok_injective hNatBind
    | some idName =>
      rw [hNatEq] at hNatOpt
      have hNatReg := Result.ok_injective (registration.nativeLookup.symm.trans hNatOpt)
      have hBaseId := base_push_extends_and_index (r := core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord)
        identityWF registration.identityAppend
      have hIdxEq : UScalar.cast .Usize owner = before.views.identities.len := by
        apply UScalar.eq_of_val_eq
        have hc : (UScalar.cast .Usize owner).val = owner.val := by scalar_tac
        rw [hc, registration.ordinalAtEnd, identityLength]
      have hIdAt : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord after.views.identities
          (UScalar.cast .Usize owner) = Result.ok (some idName) := by
        rw [hIdEq, hIdxEq, ← hNatReg]; exact hBaseId.2
      have hDirSub := enter_module_direct_imports_of_identity call registration.ordinalAtEnd hIdAt
      have hIncReg : parse.views.ModuleViews.includes registered owner ow = Result.ok true := by
        unfold parse.views.ModuleViews.includes at hIncA ⊢
        rwa [← hClosEq]
      rcases (registration.includes_parents order.length).mp hIncReg with hEq | ⟨parent, hpMem, hParentInc⟩
      · exact (hNe hEq).elim
      · rw [registration.orderedParents] at hpMem
        obtain ⟨pair, hPairMem, rfl⟩ := List.mem_map.mp hpMem
        obtain ⟨i, hi, hPairAt⟩ := List.mem_iff_getElem.mp hPairMem
        have hLen := registration.orderedImports.length_eq
        have hImpAt := (List.forall₂_iff_get.mp registration.orderedImports).2 i (hLen.symm ▸ hi) hi
        simp only [List.get_eq_getElem, hPairAt] at hImpAt
        set pMod := imports.val[i]'(hLen.symm ▸ hi)
        have hpMemDir : pMod ∈ after.views.direct_imports.val :=
          hDirSub pMod (List.getElem_mem (hLen.symm ▸ hi))
        have hpNe : pMod ≠ curMod := by
          intro hEq
          have hFresh := registration.indexFresh
          rw [← hEq] at hFresh
          have hIm := hImpAt.1
          change moduleMapGet before.views.modules pMod = Result.ok (some pair.1) at hIm
          rw [hIm] at hFresh
          cases Result.ok_injective hFresh
        have hpModAfter : moduleMapGet after.views.modules pMod = Result.ok (some pair.1) := by
          rw [hAfterMod pMod, ite_eq_right hpNe]; exact hImpAt.1
        have hIncAfter : parse.views.ModuleViews.includes after.views pair.1 ow = Result.ok true := by
          unfold parse.views.ModuleViews.includes at hParentInc ⊢
          simp only [lift, bind_ok] at hParentInc ⊢
          obtain ⟨bits, hBits, hRest⟩ := bind_eq_ok hParentInc
          rw [hClosEq, hClosExt.index hBits, bind_ok]
          exact hRest
        exact ⟨pMod, hpMemDir, pair.1, hpModAfter, hIncAfter⟩
  · intro m em om cur hArtM hCur hModM
    rw [hArtEq] at hArtM
    rw [hCurEq] at hCur
    cases Option.some.inj hCur
    have hmNe : m ≠ module := hArtNeModule m em hArtM
    rw [hAfterMod m, ite_eq_right hmNe] at hModM
    have hLt := ordinals.1 m om hModM
    have hEnd := registration.ordinalAtEnd
    omega
  · intro m em hArtM
    rw [hArtEq] at hArtM
    have hmNe : m ≠ module := hArtNeModule m em hArtM
    obtain ⟨om, hom⟩ := tc.installedRegistered m em hArtM
    exact ⟨om, by rw [hAfterMod m, ite_eq_right hmNe]; exact hom⟩

/-- A returning section commit (`WriterBinds`) preserves `ArtifactToolchainOK` onto `after`. -/
theorem ArtifactToolchainOK.after_writer {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {cp : parse.artifact.ModuleCheckpoint}
    {arg : parse.artifact.Module} {tag : parse.artifact.manifest.Provenance}
    {product : parse.artifact.Section}
    (call : WriterBinds inst hasher before after cp arg tag product)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (mark : cp.module.views.current = none)
    (own : RegistryOwnership before) (order : ClosureOrder before.views)
    (tc : ArtifactToolchainOK before) :
    ArtifactToolchainOK after := by
  obtain ⟨_, closedInactive⟩ := call.inner_idle mapErrOk mark
  obtain ⟨_, _, _, _, hModsEq, _⟩ := call.owner_registry mapErrOk
  have hClosEq := (call.owner_registry mapErrOk).1
  obtain ⟨cur, hCur, hModCur, hNatCur⟩ := call.entry_module
  obtain ⟨hDirMap, hDirForall⟩ := call.direct_imports_at
  have hDirEq := call.direct_imports_eq
  have hAfterCur : after.views.current = none := by
    have hRet := checkpoint_commit_retains_view arc (artifact_commit_success call.publish.close)
      mapErrOk (.inr closedInactive)
    obtain ⟨_, _, _, _, _, _, _, _, _, hFields, _⟩ := hRet
    exact (congrArg (fun f => f.2.1) hFields).trans closedInactive
  have hDirectByMod : ∀ pMod ∈ before.views.direct_imports.val,
      ∃ ep, moduleMapGet before.views.artifacts pMod = Result.ok (some ep) ∧
        (alloc.sync.Arc.deref ep).toolchain = arg.toolchain := by
    intro pMod hp
    rw [← hDirEq, hDirMap] at hp
    obtain ⟨req, hReqMem, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, hi, hReqAt⟩ := List.mem_iff_getElem.mp hReqMem
    have hLen := hDirForall.length_eq
    have hAt := (List.forall₂_iff_get.mp hDirForall).2 i hi (hLen ▸ hi)
    simp only [List.get_eq_getElem, hReqAt] at hAt
    exact ⟨call.imports.modules.val[i]'(hLen ▸ hi), hAt.1, hAt.2.2⟩
  refine ⟨?_, (fun _ _ _ hc => by rw [hAfterCur] at hc; cases hc),
    (fun _ _ _ _ _ hc => by rw [hAfterCur] at hc; cases hc), ?_⟩
  swap
  · intro m em hArtM
    by_cases hmArg : m = arg.index
    · subst hmArg
      exact ⟨cur, (hModsEq arg.index).trans hModCur⟩
    · rw [call.registry_lookup arc mapErrOk mark m, ite_eq_right hmArg] at hArtM
      obtain ⟨om, hom⟩ := tc.installedRegistered m em hArtM
      exact ⟨om, (hModsEq m).trans hom⟩
  intro m d em ed hImpA hArtM hArtD
  obtain ⟨om, od, hModMA, hModDA, hNe, hIncA⟩ := artifact_imports_fields hImpA
  have hModMB : moduleMapGet before.views.modules m = Result.ok (some om) :=
    (hModsEq m).symm.trans hModMA
  have hModDB : moduleMapGet before.views.modules d = Result.ok (some od) :=
    (hModsEq d).symm.trans hModDA
  have hIncB : parse.views.ModuleViews.includes before.views om od = Result.ok true := by
    unfold parse.views.ModuleViews.includes at hIncA ⊢
    rwa [← hClosEq]
  by_cases hmArg : m = arg.index
  · subst hmArg
    have hdNe : d ≠ arg.index := by
      rintro rfl
      exact hNe (Option.some.inj (Result.ok_injective (hModMB.symm.trans hModDB)))
    rw [call.registry_lookup arc mapErrOk mark arg.index, ite_eq_left rfl] at hArtM
    cases Option.some.inj (Result.ok_injective hArtM)
    rw [call.registry_lookup arc mapErrOk mark d, ite_eq_right hdNe] at hArtD
    have homEq : om = cur := Option.some.inj (Result.ok_injective (hModMB.symm.trans hModCur))
    subst homEq
    obtain ⟨pMod, hpMem, op, hOpMod, hOpInc⟩ :=
      tc.active arg.index om od hCur hModCur ⟨arg.name, hNatCur⟩ hNe hIncB
    obtain ⟨ep, hEpArt, hEpTool⟩ := hDirectByMod pMod hpMem
    by_cases hEqOp : op = od
    · subst hEqOp
      have hModEq : pMod = d := own.ordinalInj hOpMod hModDB
      subst hModEq
      have hEntryEq : ep = ed := Option.some.inj (Result.ok_injective (hEpArt.symm.trans hArtD))
      exact hEntryEq ▸ hEpTool
    · have hImpPD : parse.views.Input.artifact_imports before pMod d = Result.ok true := by
        unfold parse.views.Input.artifact_imports
        change Aeneas.Std.bind (moduleMapGet before.views.modules pMod) _ = Result.ok true
        rw [hOpMod, bind_ok]
        change Aeneas.Std.bind (moduleMapGet before.views.modules d) _ = Result.ok true
        rw [hModDB, bind_ok]
        simp [hEqOp, hOpInc]
      exact (tc.installed pMod d ep ed hImpPD hEpArt hArtD).trans hEpTool
  · rw [call.registry_lookup arc mapErrOk mark m, ite_eq_right hmArg] at hArtM
    have hdNe : d ≠ arg.index := by
      rintro rfl
      have hodEq : od = cur := Option.some.inj (Result.ok_injective (hModDB.symm.trans hModCur))
      have hLt := tc.installedBeforeActive m em om cur hArtM hCur hModMB
      have hLe := order.earlier hIncB
      rw [hodEq] at hLe
      omega
    rw [call.registry_lookup arc mapErrOk mark d, ite_eq_right hdNe] at hArtD
    have hImpB : parse.views.Input.artifact_imports before m d = Result.ok true := by
      unfold parse.views.Input.artifact_imports
      change Aeneas.Std.bind (moduleMapGet before.views.modules m) _ = Result.ok true
      rw [hModMB, bind_ok]
      change Aeneas.Std.bind (moduleMapGet before.views.modules d) _ = Result.ok true
      rw [hModDB, bind_ok]
      simp [hNe, hIncB]
    exact tc.installed m d em ed hImpB hArtM hArtD

/-- A returning section import (`ReaderBinds`) preserves `ArtifactToolchainOK` onto `after`. -/
theorem ArtifactToolchainOK.after_import {H : Type} {inst : parse.artifact.SectionHasher H}
    {hasher : H} {before after : parse.Input} {arg : parse.artifact.Module}
    {bytes : Slice U8} {expected : Array U8 32#usize} {tag : parse.artifact.manifest.Provenance}
    (call : ReaderBinds inst hasher before after arg bytes expected tag)
    (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    {prior : U32 → Option env.Decl} (table : EnvRows before.env prior)
    (unmasked : before.views.partial_definitions.val = [])
    (identityWF : BaseLenWF before.views.identities)
    (identityLength : before.views.identities.len = before.views.closures.len)
    (ordinals : ModuleOrdinals before.views)
    (order : ClosureOrder before.views)
    (own : RegistryOwnership before)
    (tc : ArtifactToolchainOK before) :
    ArtifactToolchainOK after := by
  obtain ⟨regBefore, ⟨marked, registered, ordinal, ⟨registration⟩, markedClosures, moduleLookup,
    modules, closures, active, identities, _, markedFrame, _, _, _⟩,
    effective, openedRows, mask, activeCur⟩ :=
    call.opened_rows_registry arc mapErrOk table unmasked
  obtain ⟨_, _, _, _, _, _, trace, names, _, _, _, _⟩ := call.reserved_payload_keys
  obtain ⟨_, closedInactive, jobs, _, _, closedRegistry⟩ :=
    call.close_payload_rows arc mapErrOk openedRows mask activeCur trace names
  have hFinalArt := (call.publish.committed arc mapErrOk jobs closedInactive).1
  have hAfterArt : ∀ key, moduleMapGet after.views.artifacts key =
      if key = arg.index then
        Result.ok (some (alloc.sync.Arc.new
          ⟨call.publish.moduleName, expected, arg.toolchain, tag, call.imports.direct, call.publish.packed⟩))
      else moduleMapGet before.views.artifacts key := by
    intro key
    have h1 := hFinalArt key
    by_cases hEq : key = arg.index
    · simpa [hEq] using h1
    · rw [ite_eq_right hEq] at h1 ⊢
      exact h1.trans ((closedRegistry key).trans (regBefore key))
  have hAfterCur : after.views.current = none := by
    have hRet := checkpoint_commit_retains_view arc (artifact_commit_success call.publish.close)
      mapErrOk (.inr closedInactive)
    obtain ⟨_, _, _, _, _, _, _, _, _, hFields, _⟩ := hRet
    exact (congrArg (fun f => f.2.1) hFields).trans closedInactive
  obtain ⟨opened⟩ := open_module_binds call.openModule
  have named := opened.preflight.registered
  rw [native_name_get] at named
  obtain ⟨entry, namedAt, named⟩ := bind_eq_ok named
  cases entry with
  | none => cases Result.ok_injective named
  | some identity =>
    have markedLookup : moduleMapGet marked.native_modules arg.index = Result.ok (some identity) := by
      rw [markedFrame.2.2.1]; exact namedAt
    have nativeAt := Result.ok_injective (registration.nativeLookup.symm.trans markedLookup)
    have base := base_push_extends_and_index (r := core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord)
      (markedFrame.2.1.symm ▸ identityWF) registration.identityAppend
    have idxEq : UScalar.cast .Usize ordinal = marked.identities.len := by
      apply UScalar.eq_of_val_eq
      have converted : (UScalar.cast .Usize ordinal).val = ordinal.val := by scalar_tac
      rw [converted, registration.ordinalAtEnd, markedFrame.2.1, markedClosures, identityLength]
    have native : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index core.option.OptionArcStr.Insts.Leap_kernelStoragePageRecord call.opened.views.identities
        (UScalar.cast .Usize ordinal) = Result.ok (some identity) := by
      rw [identities, idxEq, ← nativeAt]; exact base.2
    obtain ⟨replayModule, _, _, _, _⟩ := call.replay_native_owners openedRows active native
    obtain ⟨innerClosures, _, _, _, innerModules, _⟩ :=
      artifact_commit_owner_registry call.closeModule mapErrOk
    obtain ⟨outerClosures, _, _, _, outerModules, _⟩ :=
      artifact_commit_owner_registry call.publish.close mapErrOk
    have hAfterClos : after.views.closures = registered.closures :=
      outerClosures.trans (innerClosures.trans ((congrArg Prod.fst replayModule).trans closures))
    have hAfterMod : ∀ key, moduleMapGet after.views.modules key =
        if key = arg.index then Result.ok (some ordinal) else moduleMapGet before.views.modules key := by
      intro key
      have h1 : moduleMapGet after.views.modules key = moduleMapGet registered.modules key := by
        have hOut := outerModules key
        have hIn := innerModules key
        have hRep : call.replayed.views.modules = call.opened.views.modules :=
          congrArg (fun f => f.2.1) replayModule
        dsimp only at hOut
        rw [hOut, hIn, hRep, modules]
      rw [h1]
      have h2 : moduleMapGet registered.modules key =
          if key = arg.index then Result.ok (some ordinal) else moduleMapGet marked.modules key := by
        simpa only [moduleMapGet, MapRecord.record, id_eq] using
          map_get_insert _ _ _ _ _ _ PairU32U32.Insts.Leap_kernelStoragePageRecord core.clone.CloneU32 lawfulEq_u32
            (B := core.borrow.Borrow.Blanket U32) (f := id) (fun _ => rfl) lawfulEq_u32
            registration.moduleIndexInsert key
      by_cases hEq : key = arg.index
      · simpa [hEq] using h2
      · rw [ite_eq_right hEq] at h2 ⊢
        exact h2.trans (moduleLookup key)
    obtain ⟨hDirMap, hDirForall⟩ := call.direct_imports_at
    have hDirectByMod : ∀ pMod ∈ call.imports.direct.val,
        ∃ ep, moduleMapGet before.views.artifacts pMod = Result.ok (some ep) ∧
          (alloc.sync.Arc.deref ep).toolchain = arg.toolchain := by
      intro pMod hp
      rw [hDirMap] at hp
      obtain ⟨req, hReqMem, rfl⟩ := List.mem_map.mp hp
      obtain ⟨i, hi, hReqAt⟩ := List.mem_iff_getElem.mp hReqMem
      have hLen := hDirForall.length_eq
      have hAt := (List.forall₂_iff_get.mp hDirForall).2 i hi (hLen ▸ hi)
      simp only [List.get_eq_getElem, hReqAt] at hAt
      exact ⟨call.imports.modules.val[i]'(hLen ▸ hi), hAt.1, hAt.2.2⟩
    have hMarkedWF : BaseLenWF marked.closures := markedClosures.symm ▸ order.length
    have hClosExt := (base_push_extends_and_index (r := alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord)
      hMarkedWF registration.closureAppend).1
    refine ⟨?_, (fun _ _ _ hc => by rw [hAfterCur] at hc; cases hc),
      (fun _ _ _ _ _ hc => by rw [hAfterCur] at hc; cases hc), ?_⟩
    swap
    · intro m em hArtM
      by_cases hmArg : m = arg.index
      · subst hmArg
        exact ⟨ordinal, by rw [hAfterMod arg.index, ite_eq_left rfl]⟩
      · rw [hAfterArt m, ite_eq_right hmArg] at hArtM
        obtain ⟨om, hom⟩ := tc.installedRegistered m em hArtM
        exact ⟨om, by rw [hAfterMod m, ite_eq_right hmArg]; exact hom⟩
    intro m d em ed hImpA hArtM hArtD
    obtain ⟨om, od, hModMA, hModDA, hNe, hIncA⟩ := artifact_imports_fields hImpA
    have hIncReg : parse.views.ModuleViews.includes registered om od = Result.ok true := by
      unfold parse.views.ModuleViews.includes at hIncA ⊢
      rwa [← hAfterClos]
    by_cases hmArg : m = arg.index
    · subst hmArg
      have hdNe : d ≠ arg.index := by
        rintro rfl
        exact hNe (Option.some.inj (Result.ok_injective (hModMA.symm.trans hModDA)))
      rw [hAfterMod arg.index, ite_eq_left rfl] at hModMA
      have homEq : om = ordinal := Option.some.inj (Result.ok_injective hModMA.symm)
      subst homEq
      rw [hAfterMod d, ite_eq_right hdNe] at hModDA
      rw [hAfterArt arg.index, ite_eq_left rfl] at hArtM
      cases Option.some.inj (Result.ok_injective hArtM)
      rw [hAfterArt d, ite_eq_right hdNe] at hArtD
      have hParents := (registration.includes_parents hMarkedWF).mp hIncReg
      rcases hParents with hEq | ⟨parent, hpMem, hParentInc⟩
      · exact (hNe hEq).elim
      · rw [registration.orderedParents] at hpMem
        obtain ⟨pair, hPairMem, rfl⟩ := List.mem_map.mp hpMem
        obtain ⟨i, hi, hPairAt⟩ := List.mem_iff_getElem.mp hPairMem
        have hLen := registration.orderedImports.length_eq
        have hImpAt := (List.forall₂_iff_get.mp registration.orderedImports).2 i (hLen.symm ▸ hi) hi
        simp only [List.get_eq_getElem, hPairAt] at hImpAt
        have hpModMem : call.imports.direct.deref.val[i]'(hLen.symm ▸ hi) ∈ call.imports.direct.val := by
          simp [alloc.vec.Vec.deref, Slice.from_val]
        set pMod := call.imports.direct.deref.val[i]'(hLen.symm ▸ hi)
        have hOpMod : moduleMapGet before.views.modules pMod = Result.ok (some pair.1) :=
          (moduleLookup pMod).symm.trans hImpAt.1
        obtain ⟨ep, hEpArt, hEpTool⟩ := hDirectByMod pMod hpModMem
        have hOpInc : parse.views.ModuleViews.includes before.views pair.1 od = Result.ok true := by
          unfold parse.views.ModuleViews.includes at hParentInc ⊢
          rwa [← markedClosures]
        by_cases hEqOp : pair.1 = od
        · subst hEqOp
          have hModEq : pMod = d := own.ordinalInj hOpMod hModDA
          subst hModEq
          have hEntryEq : ep = ed := Option.some.inj (Result.ok_injective (hEpArt.symm.trans hArtD))
          exact hEntryEq ▸ hEpTool
        · have hImpPD : parse.views.Input.artifact_imports before pMod d = Result.ok true := by
            unfold parse.views.Input.artifact_imports
            change Aeneas.Std.bind (moduleMapGet before.views.modules pMod) _ = Result.ok true
            rw [hOpMod, bind_ok]
            change Aeneas.Std.bind (moduleMapGet before.views.modules d) _ = Result.ok true
            rw [hModDA, bind_ok]
            simp [hEqOp, hOpInc]
          exact (tc.installed pMod d ep ed hImpPD hEpArt hArtD).trans hEpTool
    · rw [hAfterMod m, ite_eq_right hmArg] at hModMA
      rw [hAfterArt m, ite_eq_right hmArg] at hArtM
      have homLt : om.val < before.views.closures.len.val := ordinals.1 m om hModMA
      have hIncBefore : parse.views.ModuleViews.includes before.views om od = Result.ok true := by
        have hSelf := order.refl om homLt
        unfold parse.views.ModuleViews.includes at hSelf hIncReg ⊢
        simp only [lift, bind_ok] at hSelf hIncReg ⊢
        obtain ⟨bits, hBits, _⟩ := bind_eq_ok hSelf
        have hBitsM : storage.Base.Insts.CoreOpsIndexIndexUsizeT.index alloc.vec.VecU64.Insts.Leap_kernelStoragePageRecord marked.closures
            (UScalar.cast .Usize om) = Result.ok bits := by rwa [markedClosures]
        have hBitsR := hClosExt.index hBitsM
        rw [hBitsR, bind_ok] at hIncReg
        rw [hBits, bind_ok]
        exact hIncReg
      have hdNe : d ≠ arg.index := by
        rintro rfl
        rw [hAfterMod arg.index, ite_eq_left rfl] at hModDA
        have hodEq : od = ordinal := Option.some.inj (Result.ok_injective hModDA.symm)
        have hOrdVal : ordinal.val = before.views.closures.len.val := by
          rw [registration.ordinalAtEnd, markedClosures]
        have hMarkedOrder : ClosureOrder marked := ClosureOrder.of_closures_eq order markedClosures
        have hNot := (registration.closureOrder hMarkedOrder).earlier hIncReg
        rw [hodEq] at hNot
        omega
      rw [hAfterMod d, ite_eq_right hdNe] at hModDA
      rw [hAfterArt d, ite_eq_right hdNe] at hArtD
      have hImpB : parse.views.Input.artifact_imports before m d = Result.ok true := by
        unfold parse.views.Input.artifact_imports
        change Aeneas.Std.bind (moduleMapGet before.views.modules m) _ = Result.ok true
        rw [hModMA, bind_ok]
        change Aeneas.Std.bind (moduleMapGet before.views.modules d) _ = Result.ok true
        rw [hModDA, bind_ok]
        simp [hNe, hIncBefore]
      exact tc.installed m d em ed hImpB hArtM hArtD

/-- At every returning commit (`WriterAt`), `Product.depAddresses prod` equals `some (directSids, sparseSids)`
where `directSids` matches `w.bind.imports.modules` entry by entry (`InstalledSectionIdAt`) and
`sparseSids` matches the encoded sparse references entry by entry (`DirectRefAt`, and `InstalledSectionIdAt`
once each sparse entry carries `w.module.toolchain`). -/
theorem WriterAt.depAddresses_at_return {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {prod : Product p}
    (w : WriterAt I prod) :
    ∃ directSids sparseSids,
      Product.depAddresses prod = some (directSids, sparseSids) ∧
      w.records.manifest.toolchain = Product.checkingIdentity prod ∧
      List.Forall₂ InstalledSectionIdAt w.bind.imports.modules.val directSids ∧
      ∃ sparse : Slice (alloc.sync.Arc parse.artifact.Installed),
        List.Forall₂ DirectRefAt sparse.val w.records.manifest.sparse ∧
        ((∀ e ∈ sparse.val, (alloc.sync.Arc.deref e).toolchain = w.module.toolchain) →
          List.Forall₂ InstalledSectionIdAt sparse.val sparseSids) := by
  obtain ⟨hTool, hDirect, sparse, hSpRef, _, hSpSid⟩ := w.manifest_dependencies_at_return
  refine ⟨_, _, ?_, hTool, hDirect, sparse, hSpRef, hSpSid⟩
  simp only [Product.depAddresses, Product.bytes, manifestDependencies, w.decoded, Option.map_some]

/-- On any reachable input (`RegistryOwnership l.before`), at every returning import (`ReceiverLocalAt`),
`Acq.depAddresses a` equals `some (directSids, sparseSids)` where `directSids` matches the resolved direct
imports (`InstalledSectionIdAt`) and `sparseSids` matches the event-resolved sparse registry entries
(`SparseRefAt` and `InstalledSectionIdAt`). -/
theorem ReceiverLocalAt.depAddresses_of_input {LaterOp : Type → Type} {b : BuildIdentity}
    {I : ArtifactInterpretation b} {p : EndPrefix LaterOp} {a : Acq p} {epoch : Nat}
    (l : ReceiverLocalAt I a epoch) (arc : ArcGetMutLaw)
    (mapErrOk : ∀ r t t', core.result.Result.map_errT0ErrorDiagnosticErrorDiagnosticsettle_batchclosure_1 r t =
      Result.ok (.Ok (), t') → r = .Ok ())
    (unmasked : l.before.views.partial_definitions.val = [])
    (own : RegistryOwnership l.before) :
    ∃ directSids sparseSids,
      Acq.depAddresses a = some (directSids, sparseSids) ∧
      l.records.manifest.toolchain = Acq.checkingIdentity a ∧
      List.Forall₂ InstalledSectionIdAt l.bind.imports.modules.val directSids ∧
      ∃ refs : List SparseRef,
        List.Forall₂ (fun dep sid =>
          SparseRefAt l.bind.opened l.module.index l.module.toolchain dep ∧
          InstalledSectionIdAt dep.2.2 sid) refs sparseSids := by
  obtain ⟨hTool, hDirect, refs, hSparse⟩ :=
    l.manifest_dependencies_of_input arc mapErrOk unmasked own
  refine ⟨_, _, ?_, hTool, hDirect, refs, hSparse⟩
  simp only [Acq.depAddresses, Acq.bytes, manifestDependencies, l.decoded, Option.map_some]

end Layered.Check.ModuleCodec

namespace Layered.Check

/-! ### 2. `display_name`, `ModuleViews.register`, and `register_installed` facts -/

private theorem insert_if_absent_flat {K V : Type} {H : core.hash.Hash K} {E : core.cmp.Eq K}
    {S : storage.StableHash K} {C : core.clone.Clone K} {P : storage.PageRecord (K × V)}
    {m m' : storage.Map K V} {key : K} {v : V} {inserted : Bool}
    (h : storage.Map.insert_if_absent H E S C P m key v = Result.ok (inserted, m')) :
    m'.flat = m.flat := by
  unfold storage.Map.insert_if_absent at h
  unwind h
  all_goals
    cases Result.ok_injective h
    first | rfl | exact map_insert_flat (by assumption)

private theorem record_new_name_flat {ev ev' : env.Environment} {n n' : U32}
    {key : env.NameKey} {display : alloc.sync.Arc Str} {track : Bool}
    (h : env.Environment.record_new_name ev n key display track = Result.ok (n', ev')) :
    ev'.name_map.flat = ev.name_map.flat := by
  have insertFlat {H : core.hash.Hash (alloc.sync.Arc Str)} {E : core.cmp.Eq (alloc.sync.Arc Str)}
      {S : storage.StableHash (alloc.sync.Arc Str)} {e : env.Environment} {m m' : storage.Map (alloc.sync.Arc Str) U32}
      {back : storage.Map (alloc.sync.Arc Str) U32 → env.Environment}
      (hm : env.Environment.name_map_mut e = Result.ok (m, back))
      (hs : storage.Map.insert H E S (core.clone.CloneArc Str)
        PairArcStrU32.Insts.Leap_kernelStoragePageRecord m display n = Result.ok m') :
      (back m').name_map.flat = e.name_map.flat := by
    obtain ⟨hm', hb⟩ := name_map_mut_eq hm
    rw [(hb _).1, map_insert_flat hs, hm']; rfl
  unfold env.Environment.record_new_name at h
  simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases s with
  | inr p =>
    cases track
    · simp only [Bool.false_eq_true, ↓reduceIte] at hs
      obtain ⟨tracked, -, hs⟩ := bind_eq_ok hs
      cases tracked
      · obtain ⟨_, -, hs⟩ := bind_eq_ok hs
        cases Sum.inr.inj (Result.ok_injective hs)
        cases Result.ok_injective h
        rfl
      · cases Result.ok_injective hs
    · cases Result.ok_injective hs
  | inl _ =>
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨held, -, h⟩ := bind_eq_ok h
    cases held
    · simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨⟨o, back⟩, hArc, h⟩ := bind_eq_ok h
      cases o with
      | none =>
        obtain ⟨_, hb⟩ | ⟨hn, _⟩ := arcGetMutLaw _ _ _ hArc
        · obtain ⟨found, -, h⟩ := bind_eq_ok h
          cases found
          · simp only [Bool.false_eq_true, ↓reduceIte] at h
            obtain ⟨⟨_, _⟩, hm, h⟩ := bind_eq_ok h
            obtain ⟨_, hs, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            exact (insertFlat hm hs).trans (congrArg storage.Map.flat hb)
          · cases Result.ok_injective h
            exact congrArg storage.Map.flat hb
        · cases hn
      | some map =>
        obtain ⟨hn, _⟩ | ⟨he, hb⟩ := arcGetMutLaw _ _ _ hArc
        · cases hn
        · cases he
          obtain ⟨⟨inserted, m⟩, hs, h⟩ := bind_eq_ok h
          have hflat := insert_if_absent_flat hs
          cases inserted
          · cases Result.ok_injective h
            dsimp only; rw [hb, hflat]
          · obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
            cases Result.ok_injective h
            dsimp only; rw [hb, hflat]
    · simp only [↓reduceIte] at h
      obtain ⟨found, -, h⟩ := bind_eq_ok h
      cases found
      · simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨⟨_, _⟩, hm, h⟩ := bind_eq_ok h
        obtain ⟨_, hs, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        simpa using insertFlat hm hs
      · cases Result.ok_injective h
        rfl

private theorem intern_name_in_flat {ev ev' : env.Environment} {key : env.NameKey} {n : U32}
    {buf buf' : String} {track : Bool}
    (h : env.Environment.intern_name_in ev key buf track = Result.ok (n, ev', buf')) :
    ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.intern_name_in at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨e, back⟩, _, h⟩ := bind_eq_ok h
  cases e with
  | Occupied _ =>
    cases Result.ok_injective h
    rfl
  | Vacant _ =>
    obtain ⟨⟨⟨key1, _⟩, _⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨s, hs, h⟩ := bind_eq_ok h
    cases s with
    | inr _ =>
      cases key1 with
      | Root =>
        cases Result.ok_injective hs
        cases Result.ok_injective h
        rfl
      | Str _ _ | Num _ _ =>
        obtain ⟨⟨_, _⟩, _, hs⟩ := bind_eq_ok hs
        cases Result.ok_injective hs
    | inl _ =>
      simp only [lift, bind_ok] at h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨_, -, h⟩ := bind_eq_ok h
      obtain ⟨⟨_, e1⟩, hrec, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      simpa using record_new_name_flat hrec

theorem env_str_name_flat_compact {ev ev' : env.Environment} {pre n : U32} {part : Str}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.str_name ev pre part = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.str_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.str_name_in core.option.Option.as_mut at run
  simp only [hc, bind_ok] at run
  obtain ⟨_, -, run⟩ := bind_eq_ok run
  simpa using intern_name_in_flat run

theorem env_num_name_flat_compact {ev ev' : env.Environment} {pre n : U32}
    {part : num_bigint.biguint.BigUint} (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre part = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat := by
  unfold env.Environment.num_name at h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _⟩, run, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.num_name_in core.option.Option.as_mut at run
  simp only [hc, bind_ok] at run
  simpa using intern_name_in_flat run

theorem env_num_name_flat {ev ev' : env.Environment} {pre n : U32}
    {part : num_bigint.biguint.BigUint} (_hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre part = Result.ok (n, ev')) :
    ev'.name_map.flat = ev.name_map.flat :=
  env_num_name_flat_compact hc h

theorem NameStep.of_num {ev ev' : env.Environment} {pre n : U32}
    {part : num_bigint.biguint.BigUint} (hnt : NameTablesOK ev) (hc : ev.compact_name_intern = none)
    (h : env.Environment.num_name ev pre part = Result.ok (n, ev')) : NameStep ev ev' :=
  NameStep.of_num_name hnt hc h

private theorem env_name_compact {ev ev' : env.Environment} {s : Str} {n : U32}
    (hc : ev.compact_name_intern = none)
    (h : env.Environment.name ev s = Result.ok (n, ev')) : ev'.compact_name_intern = none := by
  have nameLoop (bytes : Slice U8) :
      ∀ (e : env.Environment) (key : U32) (start i : Usize) (res : U32 × env.Environment),
      e.compact_name_intern = none → env.Environment.name_loop s e bytes key start i = Result.ok res →
      res.2.compact_name_intern = none := by
    partial_induct env.Environment.name_loop
    intro loop ih e key start i res hc0 call
    unwind call
    all_goals first
      | (cases Result.ok_injective call; exact hc0)
      | exact ih _ _ _ _ _ hc0 call
      | exact ih _ _ _ _ _ (str_name_compact hc0 ‹_›) call
  unfold env.Environment.name at h
  unwind h
  · exact nameLoop _ ev 0#u32 0#usize 0#usize (n, ev') hc h
  · cases Result.ok_injective h; exact hc

private theorem display_step_flat (inp : parse.Input) :
    ∀ (n : U32) (p : U32 × parse.Input),
      inp.env.compact_name_intern = none →
      parse.views.Input.display inp n = Result.ok p →
      p.2.env.name_map.flat = inp.env.name_map.flat ∧
      p.2.env.compact_name_intern = none ∧
      (NameTablesOK inp.env → NameStep inp.env p.2.env) ∧
      p.2.t = inp.t ∧ p.2.views = inp.views ∧ DepKeep p.2 inp ∧
      p.2.string_package = inp.string_package ∧ p.2.jobs = inp.jobs ∧
      p.2.base_verdicts = inp.base_verdicts ∧ p.2.root = inp.root := by
  partial_induct parse.views.Input.display
  intro loop ih n p hc h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  obtain ⟨o1, _, h⟩ := bind_eq_ok h
  cases o1 with
  | some orig =>
    cases Result.ok_injective h
    exact ⟨rfl, hc, fun hnt => NameStep.refl hnt, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl, rfl⟩
  | none =>
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨k, _, h⟩ := bind_eq_ok h
    cases k with
    | Root =>
      cases Result.ok_injective h
      exact ⟨rfl, hc, fun hnt => NameStep.refl hnt, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl, rfl⟩
    | Str parent suffix =>
      obtain ⟨⟨disp, next⟩, hRec, h⟩ := bind_eq_ok h
      obtain ⟨fl1, hc1, st1, ht1, hv1, hd1, hsp1, hj1, hb1, hr1⟩ := ih parent (disp, next) hc hRec
      change (if disp = parent then _ else _) = _ at h
      split at h
      · cases Result.ok_injective h
        exact ⟨fl1, hc1, st1, ht1, hv1, hd1, hsp1, hj1, hb1, hr1⟩
      · simp only [lift, bind_ok] at h
        obtain ⟨⟨_, e'⟩, hStr, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨(env_str_name_flat_compact hc1 hStr).trans fl1, str_name_compact hc1 hStr,
          fun hnt => (st1 hnt).trans (NameStep.of_str (st1 hnt).2.2.1 hc1 hStr),
          ht1, hv1, hd1, hsp1, hj1, hb1, hr1⟩
    | Num parent suffix =>
      obtain ⟨⟨disp, next⟩, hRec, h⟩ := bind_eq_ok h
      obtain ⟨fl1, hc1, st1, ht1, hv1, hd1, hsp1, hj1, hb1, hr1⟩ := ih parent (disp, next) hc hRec
      change (if disp = parent then _ else _) = _ at h
      split at h
      · cases Result.ok_injective h
        exact ⟨fl1, hc1, st1, ht1, hv1, hd1, hsp1, hj1, hb1, hr1⟩
      · obtain ⟨⟨_, e'⟩, hNum, h⟩ := bind_eq_ok h
        cases Result.ok_injective h
        exact ⟨(env_num_name_flat_compact hc1 hNum).trans fl1, num_name_compact hc1 hNum,
          fun hnt => (st1 hnt).trans (NameStep.of_num (st1 hnt).2.2.1 hc1 hNum),
          ht1, hv1, hd1, hsp1, hj1, hb1, hr1⟩

theorem display_name_flat_compact {inp out : parse.Input} {n disp : U32}
    (hc : inp.env.compact_name_intern = none)
    (h : parse.views.Input.display_name inp n = Result.ok (disp, out)) :
    out.env.name_map.flat = inp.env.name_map.flat ∧ out.env.compact_name_intern = none := by
  unfold parse.views.Input.display_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h; exact ⟨rfl, hc⟩
    · have r := display_step_flat inp n (disp, out) hc h
      exact ⟨r.1, r.2.1⟩
  · have r := display_step_flat inp n (disp, out) hc h
    exact ⟨r.1, r.2.1⟩

theorem display_name_step_and_flat {inp out : parse.Input} {n disp : U32}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : parse.views.Input.display_name inp n = Result.ok (disp, out)) :
    NameStep inp.env out.env ∧ out.env.name_map.flat = inp.env.name_map.flat ∧
    out.env.compact_name_intern = none ∧
    out.t = inp.t ∧ out.views = inp.views ∧ DepKeep out inp ∧
    out.string_package = inp.string_package ∧ out.jobs = inp.jobs ∧
    out.base_verdicts = inp.base_verdicts ∧ out.root = inp.root := by
  unfold parse.views.Input.display_name at h
  obtain ⟨_, _, h⟩ := bind_eq_ok h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    split at h
    · cases Result.ok_injective h
      exact ⟨NameStep.refl hnt, rfl, hc, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl, rfl⟩
    · obtain ⟨fl, hc', st, rest⟩ := display_step_flat inp n (disp, out) hc h
      exact ⟨st hnt, fl, hc', rest⟩
  · obtain ⟨fl, hc', st, rest⟩ := display_step_flat inp n (disp, out) hc h
    exact ⟨st hnt, fl, hc', rest⟩

/-- `ModuleViews.register` keeps `current` and `closures` and is monotone on `ModuleViews.visible`
whenever the active module's closure includes itself. -/
theorem views_register_visible_mono {v v' : parse.views.ModuleViews} {n display : U32}
    {ev : env.Environment} {changed : Bool}
    (hSelfInc : ∀ c, v.current = some c → parse.views.ModuleViews.includes v c c = Result.ok true)
    (h : parse.views.ModuleViews.register v n display ev = Result.ok (changed, v')) :
    v'.current = v.current ∧ v'.closures = v.closures ∧
    (∀ k, parse.views.ModuleViews.visible v k = Result.ok true →
      parse.views.ModuleViews.visible v' k = Result.ok true) := by
  unfold parse.views.ModuleViews.register at h
  cases hcur : v.current with
  | none =>
    rw [hcur] at h
    cases Result.ok_injective h
    exact ⟨hcur, rfl, fun _ hv => hv⟩
  | some current =>
    rw [hcur] at h
    simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, row⟩, _, h⟩ := bind_eq_ok h
    obtain ⟨om, hom, h⟩ := bind_eq_ok h
    have hFields : v'.current = some current ∧ v'.closures = v.closures ∧ v'.owners = om := by
      unwind h
      all_goals (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl⟩)
    obtain ⟨hCurEq, hClosEq, hOwnEq⟩ := hFields
    refine ⟨hCurEq, hClosEq, ?_⟩
    intro k hVis
    have hIncEq : ∀ c o, parse.views.ModuleViews.includes v' c o =
        parse.views.ModuleViews.includes v c o := by
      intro c o
      unfold parse.views.ModuleViews.includes
      rw [hClosEq]
    unfold parse.views.ModuleViews.visible at hVis ⊢
    rw [hCurEq]
    rw [hcur] at hVis
    rw [hOwnEq]
    obtain ⟨oldOwn, hOldOwn, hVis⟩ := bind_eq_ok hVis
    have hOwnAt : storage.packed.OwnerMap.owner om k =
        if k = n then Result.ok (some current) else storage.packed.OwnerMap.owner v.owners k := by
      unfold storage.packed.OwnerMap.owner
      have hIns := ModuleCodec.owner_entry_insert hom k
      by_cases hkn : k = n
      · subst hkn
        simp only [↓reduceIte] at hIns ⊢
        rw [hIns, bind_ok]
        simp [core.option.Option.map,
          storage.packed.OwnerMap.owner.closure.Insts.CoreOpsFunctionFnOnceTuplePairU32U32U32.call_once]
      · simp only [ite_eq_right hkn] at hIns ⊢
        rw [hIns]
    rw [hOwnAt]
    by_cases hkn : k = n
    · subst hkn
      simp only [↓reduceIte, bind_ok, hIncEq]
      exact hSelfInc current hcur
    · simp only [ite_eq_right hkn, hOldOwn, bind_ok]
      cases oldOwn with
      | none => exact hVis
      | some owner =>
        dsimp only at hVis ⊢
        rw [hIncEq current owner]
        exact hVis

private theorem nameStep_declared_mono {a b : parse.Input} {rows : U32 → Option env.Decl}
    (hRows : EnvRows a.env rows) (hStep : NameStep a.env b.env)
    (hVis : ∀ k, parse.views.ModuleViews.visible a.views k = Result.ok true →
      parse.views.ModuleViews.visible b.views k = Result.ok true)
    {n : U32} (hDecl : Declared a n) : Declared b n := by
  obtain ⟨d, hd⟩ := hDecl
  unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility at hd
  obtain ⟨rVis, hVisA, hd⟩ := bind_eq_ok hd
  cases rVis with
  | Err _ => cases Result.ok_injective hd
  | Ok _ =>
    dsimp only at hd
    obtain ⟨bVis, hVisBool, hVisA⟩ := bind_eq_ok hVisA
    cases bVis with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hVisA
      obtain ⟨_, _, hVisA⟩ := bind_eq_ok hVisA
      cases Result.ok_injective hVisA
    | true =>
      have hVisB := hVis n hVisBool
      have hGetB : env.Environment.get b.env n = Result.ok (.Ok d) :=
        (env_get_rows (hRows.kept hStep.1) n d).mpr ((env_get_rows hRows n d).mp hd)
      refine ⟨d, ?_⟩
      unfold parse.views.Input.get_dependency parse.views.Input.check_dependency_visibility
      simp only [hVisB, ↓reduceIte, bind_ok, hGetB]

private theorem register_installed_loop0_facts (types : Slice U32) :
    ∀ (inp : parse.Input) (installed : alloc.vec.Vec U32) (i : Usize)
      (p : parse.Input × alloc.vec.Vec U32 × Usize),
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      parse.views.Input.register_installed_loop0 types inp installed i = Result.ok p →
      NameStep inp.env p.1.env ∧ p.1.env.name_map.flat = inp.env.name_map.flat ∧
      p.1.env.compact_name_intern = none ∧
      p.1.t = inp.t ∧ p.1.views = inp.views ∧ DepKeep p.1 inp ∧
      p.1.string_package = inp.string_package ∧ p.1.jobs = inp.jobs ∧
      p.1.base_verdicts = inp.base_verdicts := by
  partial_induct parse.views.Input.register_installed_loop0
  intro loop ih inp installed i p hnt hc h
  unfold parse.views.Input.register_installed_loop0 at h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, e⟩, hStr, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    have hSt := NameStep.of_str hnt hc hStr
    have hFl := env_str_name_flat hStr
    have hc1 := str_name_compact hc hStr
    obtain ⟨st, fl, hc2, ht, hv, hd, hsp, hj, hb⟩ := ih { inp with env := e } _ _ p hSt.2.2.1 hc1 h
    exact ⟨hSt.trans st, fl.trans hFl, hc2, ht, hv, hd, hsp, hj, hb⟩
  · cases Result.ok_injective h
    exact ⟨NameStep.refl hnt, rfl, hc, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl⟩

private theorem register_installed_loop1_facts (i1 : Usize) (first first1 : U32) (nested : Usize) :
    ∀ (inp : parse.Input) (installed : alloc.vec.Vec U32) (k : Usize)
      (p : parse.Input × alloc.vec.Vec U32),
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      parse.views.Input.register_installed_loop1 inp installed i1 first first1 nested k = Result.ok p →
      NameStep inp.env p.1.env ∧ p.1.env.name_map.flat = inp.env.name_map.flat ∧
      p.1.env.compact_name_intern = none ∧
      p.1.t = inp.t ∧ p.1.views = inp.views ∧ DepKeep p.1 inp ∧
      p.1.string_package = inp.string_package ∧ p.1.jobs = inp.jobs ∧
      p.1.base_verdicts = inp.base_verdicts := by
  partial_induct parse.views.Input.register_installed_loop1
  intro loop ih inp installed k p hnt hc h
  dsimp only at h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, e⟩, hStr, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have hSt := NameStep.of_str hnt hc hStr
    have hFl := env_str_name_flat hStr
    have hc1 := str_name_compact hc hStr
    obtain ⟨st, fl, hc2, ht, hv, hd, hsp, hj, hb⟩ := ih { inp with env := e } _ _ p hSt.2.2.1 hc1 h
    exact ⟨hSt.trans st, fl.trans hFl, hc2, ht, hv, hd, hsp, hj, hb⟩
  · cases Result.ok_injective h
    exact ⟨NameStep.refl hnt, rfl, hc, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl⟩

private theorem register_installed_loop2_facts (installed : alloc.vec.Vec U32) :
    ∀ (inp : parse.Input) (changed : Bool) (i : Usize) (out : parse.Input × Bool),
      NameTablesOK inp.env → inp.env.compact_name_intern = none →
      (∀ c, inp.views.current = some c → parse.views.ModuleViews.includes inp.views c c = Result.ok true) →
      parse.views.Input.register_installed_loop2 inp installed changed i = Result.ok out →
      NameStep inp.env out.1.env ∧ out.1.env.name_map.flat = inp.env.name_map.flat ∧
      out.1.env.compact_name_intern = none ∧
      out.1.t = inp.t ∧ out.1.views.current = inp.views.current ∧ out.1.views.closures = inp.views.closures ∧
      (∀ k, parse.views.ModuleViews.visible inp.views k = Result.ok true →
        parse.views.ModuleViews.visible out.1.views k = Result.ok true) ∧
      DepKeep out.1 inp ∧ out.1.string_package = inp.string_package ∧
      out.1.jobs = inp.jobs ∧ out.1.base_verdicts = inp.base_verdicts := by
  partial_induct parse.views.Input.register_installed_loop2
  intro loop ih inp changed i out hnt hc hSelfInc h
  unfold parse.views.Input.register_installed_loop2 at h
  dsimp only at h
  split at h
  · obtain ⟨n, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨disp, self1⟩, hDisp, h⟩ := bind_eq_ok h
    obtain ⟨⟨b, mv⟩, hReg, h⟩ := bind_eq_ok h
    obtain ⟨st1, fl1, hc1, ht1, hv1, hd1, hsp1, hj1, hb1, _⟩ := display_name_step_and_flat hnt hc hDisp
    have hSelf1 : ∀ c, self1.views.current = some c →
        parse.views.ModuleViews.includes self1.views c c = Result.ok true := by
      rw [hv1]; exact hSelfInc
    obtain ⟨hCur1, hClos1, hVis1⟩ := views_register_visible_mono hSelf1 hReg
    have hSelf2 : ∀ c, mv.current = some c →
        parse.views.ModuleViews.includes mv c c = Result.ok true := by
      intro c hc'
      unfold parse.views.ModuleViews.includes
      rw [hClos1]
      exact hSelf1 c (hCur1 ▸ hc')
    obtain ⟨st2, fl2, hc2, ht2, hCur2, hClos2, hVis2, hd2, hsp2, hj2, hb2⟩ :=
      ih { self1 with views := mv } _ _ out st1.2.2.1 hc1 hSelf2 h
    refine ⟨st1.trans st2, fl2.trans fl1, hc2, ht2.trans ht1,
      hCur2.trans (hCur1.trans (congrArg parse.views.ModuleViews.current hv1)),
      hClos2.trans (hClos1.trans (congrArg parse.views.ModuleViews.closures hv1)),
      fun k hk => hVis2 k (hVis1 k (hv1.symm ▸ hk)),
      hd2.trans hd1, hsp2.trans hsp1, hj2.trans hj1, hb2.trans hb1⟩
  · cases Result.ok_injective h
    exact ⟨NameStep.refl hnt, rfl, hc, rfl, rfl, rfl, fun _ hv => hv, DepKeep.refl _, rfl, rfl, rfl⟩

/-- `Input::register_installed` (`parse/views.rs:1012-1042`) under an active (or inactive) module view
performs only `NameStep` updates on `env` and monotone owner registration on `views`, preserving
`NameTablesOK`, `name_map.flat`, `DeclsClosed`, `DepClosed`, `LiteralAdmission`, `base_verdicts`,
and `JobsReady` (for dead job contexts). -/
theorem register_installed_frame {inp out : parse.Input} {names types : Slice U32}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (hSelfInc : ∀ c, inp.views.current = some c →
      parse.views.ModuleViews.includes inp.views c c = Result.ok true)
    (h : parse.views.Input.register_installed inp names types = Result.ok out) :
    NameStep inp.env out.env ∧ out.env.name_map.flat = inp.env.name_map.flat ∧
    out.env.compact_name_intern = none ∧
    out.t = inp.t ∧ out.views.current = inp.views.current ∧ out.views.closures = inp.views.closures ∧
    (∀ k, parse.views.ModuleViews.visible inp.views k = Result.ok true →
      parse.views.ModuleViews.visible out.views k = Result.ok true) ∧
    DepKeep out inp ∧ out.string_package = inp.string_package ∧
    out.jobs = inp.jobs ∧ out.base_verdicts = inp.base_verdicts := by
  unfold parse.views.Input.register_installed at h
  obtain ⟨installed, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, installed1, idx⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨st0, fl0, hc0, ht0, hv0, hd0, hsp0, hj0, hb0⟩ :=
    register_installed_loop0_facts types inp installed 0#usize _ hnt hc h0
  obtain ⟨oFirst, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self2, installed2⟩, h1, h⟩ := bind_eq_ok h
  have hMid : NameStep self1.env self2.env ∧ self2.env.name_map.flat = self1.env.name_map.flat ∧
      self2.env.compact_name_intern = none ∧
      self2.t = self1.t ∧ self2.views = self1.views ∧ DepKeep self2 self1 ∧
      self2.string_package = self1.string_package ∧ self2.jobs = self1.jobs ∧
      self2.base_verdicts = self1.base_verdicts := by
    cases oFirst with
    | none =>
      cases Result.ok_injective h1
      exact ⟨NameStep.refl st0.2.2.1, rfl, hc0, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl⟩
    | some first =>
      obtain ⟨r, _, h1⟩ := bind_eq_ok h1
      cases r with
      | Err _ => dsimp only at h1; exact (vis_not_ok h1).elim
      | Ok d =>
        dsimp only at h1
        cases hk : d.kind with
        | Inductive _ _ _ _ _ nested _ _ _ =>
          rw [hk] at h1
          exact register_installed_loop1_facts idx first first nested self1 installed1 0#usize _ st0.2.2.1 hc0 h1
        | _ => rw [hk] at h1; exact (vis_not_ok h1).elim
  obtain ⟨st1, fl1, hc1, ht1, hv1, hd1, hsp1, hj1, hb1⟩ := hMid
  obtain ⟨⟨self3, changed⟩, h2, h⟩ := bind_eq_ok h
  have hSelf2 : ∀ c, self2.views.current = some c →
      parse.views.ModuleViews.includes self2.views c c = Result.ok true := by
    rw [hv1, hv0]; exact hSelfInc
  obtain ⟨st2, fl2, hc2, ht2, hCur2, hClos2, hVis2, hd2, hsp2, hj2, hb2⟩ :=
    register_installed_loop2_facts installed2 self2 false 0#usize (self3, changed) st1.2.2.1 hc1 hSelf2 h2
  obtain ⟨self4, h4, h⟩ := bind_eq_ok h
  have hRef : self4 = { self3 with context := self4.context, generations := self4.generations } := by
    cases changed with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h4
      cases Result.ok_injective h4; rfl
    | true =>
      simp only [↓reduceIte] at h4
      exact (refresh_context_progress h4).1
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  have hOut : out.env = self3.env ∧ out.t = self3.t ∧
      out.views.current = self3.views.current ∧ out.views.closures = self3.views.closures ∧
      out.views.owners = self3.views.owners ∧ DepKeep out self3 ∧
      out.string_package = self3.string_package ∧ out.jobs = self3.jobs ∧
      out.base_verdicts = self3.base_verdicts := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      cases Result.ok_injective h
      rw [hRef]
      exact ⟨rfl, rfl, rfl, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl⟩
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h
      rw [hRef]
      exact ⟨rfl, rfl, rfl, rfl, rfl, DepKeep.refl _, rfl, rfl, rfl⟩
  obtain ⟨he3, ht3, hCur3, hClos3, hOwn3, hd3, hsp3, hj3, hb3⟩ := hOut
  have hVis3 : ∀ k, parse.views.ModuleViews.visible self3.views k = Result.ok true →
      parse.views.ModuleViews.visible out.views k = Result.ok true := by
    intro k hk
    unfold parse.views.ModuleViews.visible parse.views.ModuleViews.includes at hk ⊢
    rw [hCur3, hClos3, hOwn3]
    exact hk
  refine ⟨he3.symm ▸ (st0.trans (st1.trans st2)), he3.symm ▸ (fl2.trans (fl1.trans fl0)),
    he3.symm ▸ hc2,
    ht3.trans (ht2.trans (ht1.trans ht0)),
    hCur3.trans (hCur2.trans (congrArg parse.views.ModuleViews.current (hv1.trans hv0))),
    hClos3.trans (hClos2.trans (congrArg parse.views.ModuleViews.closures (hv1.trans hv0))),
    fun k hk => hVis3 k (hVis2 k ((hv1.trans hv0).symm ▸ hk)),
    hd3.trans (hd2.trans (hd1.trans hd0)),
    hsp3.trans (hsp2.trans (hsp1.trans hsp0)),
    hj3.trans (hj2.trans (hj1.trans hj0)),
    hb3.trans (hb2.trans (hb1.trans hb0))⟩

private theorem register_installed_loop0_flat (types : Slice U32) :
    ∀ (inp : parse.Input) (installed : alloc.vec.Vec U32) (i : Usize)
      (p : parse.Input × alloc.vec.Vec U32 × Usize),
      inp.env.compact_name_intern = none →
      parse.views.Input.register_installed_loop0 types inp installed i = Result.ok p →
      p.1.env.name_map.flat = inp.env.name_map.flat ∧ p.1.env.compact_name_intern = none := by
  partial_induct parse.views.Input.register_installed_loop0
  intro loop ih inp installed i p hc h
  dsimp only at h
  split at h
  · obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, e⟩, hStr, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    have r := ih { inp with env := e } _ _ p (str_name_compact hc hStr) h
    exact ⟨r.1.trans (env_str_name_flat_compact hc hStr), r.2⟩
  · cases Result.ok_injective h; exact ⟨rfl, hc⟩

private theorem register_installed_loop1_flat (i1 : Usize) (first first1 : U32) (nested : Usize) :
    ∀ (inp : parse.Input) (installed : alloc.vec.Vec U32) (k : Usize)
      (p : parse.Input × alloc.vec.Vec U32),
      inp.env.compact_name_intern = none →
      parse.views.Input.register_installed_loop1 inp installed i1 first first1 nested k = Result.ok p →
      p.1.env.name_map.flat = inp.env.name_map.flat ∧ p.1.env.compact_name_intern = none := by
  partial_induct parse.views.Input.register_installed_loop1
  intro loop ih inp installed k p hc h
  dsimp only at h
  split at h
  · simp only [lift, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, e⟩, hStr, h⟩ := bind_eq_ok h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    have r := ih { inp with env := e } _ _ p (str_name_compact hc hStr) h
    exact ⟨r.1.trans (env_str_name_flat_compact hc hStr), r.2⟩
  · cases Result.ok_injective h; exact ⟨rfl, hc⟩

private theorem register_installed_loop2_flat (installed : alloc.vec.Vec U32) :
    ∀ (inp : parse.Input) (changed : Bool) (i : Usize) (out : parse.Input × Bool),
      inp.env.compact_name_intern = none →
      parse.views.Input.register_installed_loop2 inp installed changed i = Result.ok out →
      out.1.env.name_map.flat = inp.env.name_map.flat ∧ out.1.env.compact_name_intern = none := by
  partial_induct parse.views.Input.register_installed_loop2
  intro loop ih inp changed i out hc h
  dsimp only at h
  split at h
  · obtain ⟨n, _, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨⟨disp, self1⟩, hDisp, h⟩ := bind_eq_ok h
    obtain ⟨⟨_, mv⟩, _, h⟩ := bind_eq_ok h
    have hD := display_name_flat_compact hc hDisp
    have hRec := ih { self1 with views := mv } _ _ out hD.2 h
    exact ⟨hRec.1.trans hD.1, hRec.2⟩
  · cases Result.ok_injective h; exact ⟨rfl, hc⟩

/-- `Input::register_installed` preserves `env.name_map.flat` when `compact_name_intern = none`. -/
theorem register_installed_nameMapFlat {inp out : parse.Input} {names types : Slice U32}
    (hc : inp.env.compact_name_intern = none)
    (h : parse.views.Input.register_installed inp names types = Result.ok out) :
    out.env.name_map.flat = inp.env.name_map.flat := by
  unfold parse.views.Input.register_installed at h
  obtain ⟨installed, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self1, installed1, idx⟩, h0, h⟩ := bind_eq_ok h
  obtain ⟨fl0, hc0⟩ := register_installed_loop0_flat types inp installed 0#usize _ hc h0
  obtain ⟨oFirst, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨self2, installed2⟩, h1, h⟩ := bind_eq_ok h
  have fl1 : self2.env.name_map.flat = self1.env.name_map.flat ∧ self2.env.compact_name_intern = none := by
    cases oFirst with
    | none => cases Result.ok_injective h1; exact ⟨rfl, hc0⟩
    | some first =>
      obtain ⟨r, _, h1⟩ := bind_eq_ok h1
      cases r with
      | Err _ => dsimp only at h1; exact (vis_not_ok h1).elim
      | Ok d =>
        dsimp only at h1
        cases hk : d.kind with
        | Inductive _ _ _ _ _ nested _ _ _ =>
          rw [hk] at h1
          exact register_installed_loop1_flat idx first first nested self1 installed1 0#usize _ hc0 h1
        | _ => rw [hk] at h1; exact (vis_not_ok h1).elim
  obtain ⟨⟨self3, changed⟩, h2, h⟩ := bind_eq_ok h
  have fl2 := (register_installed_loop2_flat installed2 self2 false 0#usize (self3, changed) fl1.2 h2).1
  obtain ⟨self4, h4, h⟩ := bind_eq_ok h
  have hRef : self4.env = self3.env := by
    cases changed with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h4; cases Result.ok_injective h4; rfl
    | true => simp only [↓reduceIte] at h4; rw [(refresh_context_progress h4).1]
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  have fl3 : out.env = self4.env := by
    cases b with
    | false => simp only [Bool.false_eq_true, ↓reduceIte] at h; cases Result.ok_injective h; rfl
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases Result.ok_injective h; rfl
  rw [fl3, hRef, fl2, fl1.1, fl0]

theorem register_installed_facts {inp out : parse.Input} {names types : Slice U32}
    {rows : U32 → Option env.Decl}
    (hRows : EnvRows inp.env rows)
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (hSelfInc : ∀ c, inp.views.current = some c →
      parse.views.ModuleViews.includes inp.views c c = Result.ok true)
    (h : parse.views.Input.register_installed inp names types = Result.ok out) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out ∧
    out.env.name_map.flat = inp.env.name_map.flat ∧ out.base_verdicts = inp.base_verdicts ∧
    ((∀ j ∈ inp.jobs.val, j.context.live = false) → JobsReady inp → JobsReady out) := by
  obtain ⟨hStep, hFlat, _, hT, _, _, hVis, hDk, hSp, hJobs, hBase⟩ :=
    register_installed_frame hnt hc hSelfInc h
  have hDcOut : DeclsClosed out.t out.env := by
    rw [hT]
    exact DeclsClosed.intern hdc hnt hStep.2.2.1 hStep.1.1 hStep.2.2.2.1 hStep.2.2.2.2 hStep.2.1
  have hDepOut : DepClosed out :=
    DepClosed.grow hdep (hT.symm ▸ TermArenasExtend.refl _)
      (fun n hn => nameStep_declared_mono hRows hStep hVis hn) hDk.1 hDk.2.2 hDk.2.1
  have hLitOut : LiteralAdmission out :=
    LiteralAdmission.grow_cells hok hdep hlit (hT.symm ▸ TermArenasExtend.refl _)
      (fun u hu => by unfold DepMarked at hu ⊢; rw [hDk.1, hDk.2.1, hDk.2.2] at hu; exact hu)
      hSp (fun nm hnm sp => hStep.spelled hnt hnm sp)
  refine ⟨hDcOut, hDepOut, hLitOut, hFlat, hBase, ?_⟩
  intro hDead hJobsReady j hj
  rw [hJobs] at hj
  obtain ⟨hKr, hTy, hVal⟩ := hJobsReady j hj
  refine ⟨?_, hT.symm ▸ hTy, fun v hv => hT.symm ▸ hVal v hv⟩
  have hDeadJ := hDead j hj
  intro nm hNm
  have h0 := hKr nm hNm
  unfold synthetic.resolve at h0 ⊢
  simp only [hDeadJ, Bool.false_eq_true, ↓reduceIte] at h0 ⊢
  exact h0

/-! ### 3. `quotient.declare` at arbitrary `inp.root : Bool` (`false` or `true`) -/

theorem quotient_prerequisite_step_flat {inp out : parse.Input} {text : Str} {n : U32}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : quotient.prerequisite inp text = Result.ok (n, out)) :
    NameStep inp.env out.env ∧ out.env.name_map.flat = inp.env.name_map.flat ∧
    out.env.compact_name_intern = none ∧
    out = { inp with env := out.env } := by
  unfold quotient.prerequisite at h
  obtain ⟨⟨n0, e'⟩, hNm, h⟩ := bind_eq_ok h
  obtain ⟨b, _, h⟩ := bind_eq_ok h
  have hOut : out = { inp with env := e' } := by
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
    | true =>
      simp only [↓reduceIte] at h
      obtain ⟨_, _, h⟩ := bind_eq_ok h
      exact (Prod.mk.inj (Result.ok_injective h)).2.symm
  subst hOut
  exact ⟨env_name_step hnt hc hNm, env_name_flat hnt hc hNm, env_name_compact hc hNm, rfl⟩

private theorem insert_decl_arc_all_frame {inp out : parse.Input} {d : env.Decl}
    (h : parse.Input.insert_decl_arc inp d = Result.ok (.Ok (), out)) :
    env.Environment.insert inp.env d = Result.ok (.Ok (), out.env) ∧
    out.views = inp.views ∧ out.t = inp.t ∧ out.string_package = inp.string_package ∧
    DepKeep out inp ∧ out.env.compact_name_intern = inp.env.compact_name_intern := by
  have hdecl : parse.Input.insert_decl inp d = Result.ok (.Ok (), out) := by
    unfold parse.Input.insert_decl
    simpa only [lift, alloc.sync.Arc.new, bind_ok] using h
  refine ⟨insert_decl_env hdecl, ?_, ?_, ?_, ?_, insert_decl_compact hdecl⟩
  all_goals
    unfold parse.Input.insert_decl_arc at h
    simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
    obtain ⟨⟨r, e⟩, -, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
    | Ok u =>
      obtain ⟨b, -, h⟩ := bind_eq_ok h
      cases b
      · cases (Prod.mk.inj (Result.ok_injective h)).2
        first | rfl | exact DepKeep.refl _
      · simp only [↓reduceIte] at h
        obtain ⟨self1, hr, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).2
        rewrite [(refresh_context_progress hr).1]
        first | rfl | exact DepKeep.refl _

private theorem validate_signature_store_ok {t t' : term.Terms} {ev : env.Environment}
    {ctx : synthetic.Context} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hok : StoreOK t.u.levels t.scope) (hlw : LevelArenaWF t.u.levels) (hinst : InstOK t)
    (h : parse.validate_signature t ev ctx d = Result.ok (r, t')) :
    StoreOK t'.u.levels t'.scope := by
  obtain ⟨base, checked, _, hb, hv, _, hbranch⟩ := validate_signature_calls h
  have hx := builtins_validate_priv_ext hok hlw hinst hv
  rcases hbranch with ⟨_, rfl⟩ | ⟨_, hrew⟩
  · exact hx.1
  · let pre : TermsPrefix t checked :=
      ⟨arenaVals_prefix_of_extends hok.terms.store.packed hx.1.terms.store.packed hx.nodesExt.packed,
       arenaVals_prefix_of_extends hok.terms.store.extra hx.1.terms.store.extra hx.nodesExt.extra,
       arenaVals_prefix_of_extends hok.terms.store.level_args hx.1.terms.store.level_args hx.nodesExt.level_args,
       arenaVals_prefix_of_extends hok.terms.store.wide_masks hx.1.terms.store.wide_masks hx.nodesExt.wide_masks,
       arenaVals_prefix_of_extends hok.terms.store.nats hx.1.terms.store.nats hx.nodesExt.nats,
       arenaVals_prefix_of_extends hok.terms.store.strs hx.1.terms.store.strs hx.nodesExt.strs,
       arenaVals_prefix_of_extends hlw.mem hx.2.1.mem hx.levelsExt⟩
    have hbl : checked.scope.base_len.val ≤ termLen t.scope := by
      rw [hx.2.2.2.2.2.2.2]; exact hok.terms.freeBounds.baseLen
    exact (terms_rewind_restores hok hlw hx.1 hx.2.1 pre hbl hb hrew).1

/-- `quotient::declare` keeps `env.name_map.flat` and `compact_name_intern = none` on both
session (`inp.root = false`) and import-root (`inp.root = true`) inputs. -/
theorem quotient_nameMapFlat_anyRoot {inp out : parse.Input} {d : env.Decl} {kind : Str}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), out)) :
    out.env.name_map.flat = inp.env.name_map.flat ∧ out.env.compact_name_intern = none := by
  obtain ⟨spelling, display, first, quot, selected, mk, atMk, eq, atEq, ctor, checked, t,
    -, -, route, -, family, nameMk, -, -, nameEq, -, -, -, primitive, -, -, inserted⟩ :=
    quotient_declare_calls h
  have step0 : NameStep inp.env first.env ∧ first.env.name_map.flat = inp.env.name_map.flat ∧
      first.env.compact_name_intern = none := by
    rcases route with ⟨-, rfl, -⟩ | ⟨-, hDisp⟩
    · exact ⟨NameStep.refl hnt, rfl, hc⟩
    · obtain ⟨st, fl, hc', _⟩ := display_name_step_and_flat hnt hc hDisp
      exact ⟨st, fl, hc'⟩
  have step1 : NameStep first.env selected.env ∧ selected.env.name_map.flat = first.env.name_map.flat ∧
      selected.env.compact_name_intern = none := by
    rcases family with ⟨-, -, rfl⟩ | ⟨-, hPr⟩
    · exact ⟨NameStep.refl step0.1.2.2.1, rfl, step0.2.2⟩
    · obtain ⟨st, fl, hc', _⟩ := quotient_prerequisite_step_flat step0.1.2.2.1 step0.2.2 hPr
      exact ⟨st, fl, hc'⟩
  obtain ⟨st2, fl2, hc2, _⟩ := quotient_prerequisite_step_flat step1.1.2.2.1 step1.2.2 nameMk
  obtain ⟨st3, fl3, hc3, _⟩ := quotient_prerequisite_step_flat st2.2.2.1 hc2 nameEq
  have hcEnv : checked.env = atEq.env := by rw [quotient_primitive_frame primitive]
  obtain ⟨insEnv, _, _, _, _, insComp⟩ := insert_decl_arc_all_frame inserted
  have map : out.env.name_map = atEq.env.name_map := by
    rw [← hcEnv]
    exact insert_nameMap insEnv
  refine ⟨?_, insComp.trans (hcEnv.symm ▸ hc3)⟩
  rw [map, fl3, fl2, step1.2.1, step0.2.1]

private theorem checker_into_parts_terms {ck : check.Checker} {t : term.Terms} {s : nbe.Store}
    (call : check.Checker.into_parts ck = Result.ok (t, s)) : t = ck.en.t := by
  unfold check.Checker.into_parts nbe.Engine.into_parts at call
  cases Result.ok_injective call
  rfl

/-- A successful `if` returns the result of one of its branches. -/
private theorem guard_ite_ok {α : Type} {p : Prop} [Decidable p] {x y : Result α} {z : α}
    (h : (if p then x else y) = Result.ok z) : x = Result.ok z ∨ y = Result.ok z := by
  by_cases hp : p
  · exact .inl ((ite_eq_left hp).symm.trans h)
  · exact .inr ((ite_eq_right hp).symm.trans h)

/-- A successful primitive check other than `Quot` itself finds the `Quot` row. -/
private theorem check_primitive_quot_prereq {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk eq : U32}
    (run : quotient.check_primitive input d kind quot mk (some eq) = Result.ok (.Ok (), output)) :
    kind ≠ toStr "type" → ∃ dq, env.Environment.get input.env quot = Result.ok (.Ok dq) := by
  unfold quotient.check_primitive at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨count, _, run⟩ := bind_eq_ok run
  rcases guard_ite_ok run with run | run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨b3, hb3, run⟩ := bind_eq_ok run
  obtain ⟨first, guardQ, run⟩ := bind_eq_ok run
  cases first with
  | inr p =>
    cases Result.ok_injective run
    cases b3 with
    | false => cases Result.ok_injective guardQ
    | true =>
      simp only [↓reduceIte] at guardQ
      obtain ⟨r1, _, guardQ⟩ := bind_eq_ok guardQ
      cases r1 with
      | Err _ => cases Result.ok_injective guardQ
      | Ok _ =>
        obtain ⟨⟨_, b⟩, _, guardQ⟩ := bind_eq_ok guardQ
        cases b
        · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
          cases Result.ok_injective guardQ
        · rcases guard_ite_ok guardQ with guardQ | guardQ
          · rcases guard_ite_ok guardQ with guardQ | guardQ
            · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
              cases Result.ok_injective guardQ
            rcases guard_ite_ok guardQ with guardQ | guardQ
            · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
              cases Result.ok_injective guardQ
            cases Result.ok_injective guardQ
          obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
          cases Result.ok_injective guardQ
  | inl _ =>
  intro hne
  have hbt : b3 = true := by
    simp only [core.cmp.impls.PartialEqShared.ne, core.cmp.PartialEq.ne.default,
      Str.Insts.CoreCmpPartialEqStr.eq, bind_tc_ok] at hb3
    rw [← Result.ok_injective hb3]
    simp [hne]
  rw [ite_eq_left_of_eq_true _ _ (eq_true hbt)] at guardQ
  obtain ⟨r1, hr1, guardQ⟩ := bind_eq_ok guardQ
  cases r1 with
  | Err _ => cases Result.ok_injective guardQ
  | Ok dq => exact ⟨dq, hr1⟩

/-- A successful primitive check of `Quot.lift` or `Quot.ind` finds the `Quot.mk` row. -/
private theorem check_primitive_mk_prereq {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk eq : U32}
    (run : quotient.check_primitive input d kind quot mk (some eq) = Result.ok (.Ok (), output)) :
    (kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, env.Environment.get input.env mk = Result.ok (.Ok dm) := by
  unfold quotient.check_primitive at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨count, _, run⟩ := bind_eq_ok run
  rcases guard_ite_ok run with run | run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨b3, _, run⟩ := bind_eq_ok run
  obtain ⟨first, guardQ, run⟩ := bind_eq_ok run
  cases first with
  | inr p =>
    cases Result.ok_injective run
    cases b3 with
    | false => cases Result.ok_injective guardQ
    | true =>
      simp only [↓reduceIte] at guardQ
      obtain ⟨r1, _, guardQ⟩ := bind_eq_ok guardQ
      cases r1 with
      | Err _ => cases Result.ok_injective guardQ
      | Ok _ =>
        obtain ⟨⟨_, b⟩, _, guardQ⟩ := bind_eq_ok guardQ
        cases b
        · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
          cases Result.ok_injective guardQ
        · rcases guard_ite_ok guardQ with guardQ | guardQ
          · rcases guard_ite_ok guardQ with guardQ | guardQ
            · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
              cases Result.ok_injective guardQ
            rcases guard_ite_ok guardQ with guardQ | guardQ
            · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
              cases Result.ok_injective guardQ
            cases Result.ok_injective guardQ
          obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
          cases Result.ok_injective guardQ
  | inl _ =>
  obtain ⟨bLift, hbLift, run⟩ := bind_eq_ok run
  have kbLift := str_eq_ok hbLift
  obtain ⟨b4, hb4, run⟩ := bind_eq_ok run
  obtain ⟨second, guardMk, run⟩ := bind_eq_ok run
  cases second with
  | inr p =>
    cases Result.ok_injective run
    cases b4 with
    | false => cases Result.ok_injective guardMk
    | true =>
      simp only [↓reduceIte] at guardMk
      obtain ⟨r1, _, guardMk⟩ := bind_eq_ok guardMk
      cases r1 with
      | Err _ => cases Result.ok_injective guardMk
      | Ok _ =>
        obtain ⟨⟨_, b⟩, _, guardMk⟩ := bind_eq_ok guardMk
        cases b
        · obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
          cases Result.ok_injective guardMk
        · rcases guard_ite_ok guardMk with guardMk | guardMk
          · rcases guard_ite_ok guardMk with guardMk | guardMk
            · obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
              cases Result.ok_injective guardMk
            rcases guard_ite_ok guardMk with guardMk | guardMk
            · obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
              cases Result.ok_injective guardMk
            cases Result.ok_injective guardMk
          obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
          cases Result.ok_injective guardMk
  | inl _ =>
  intro hli
  have hbt : b4 = true := by
    split at hb4
    · exact (Result.ok_injective hb4).symm
    · rename_i hb2f
      have hnl : kind ≠ toStr "lift" := fun h' => hb2f (kbLift ▸ decide_eq_true h')
      have hind : kind = toStr "ind" := hli.resolve_left hnl
      obtain ⟨b6, hb6, hb4⟩ := bind_eq_ok hb4
      have k6 := str_eq_ok hb6
      have h6t : b6 = true := by rw [k6, hind]; simp
      simp only [h6t, ↓reduceIte] at hb4
      exact (Result.ok_injective hb4).symm
  rw [ite_eq_left_of_eq_true _ _ (eq_true hbt)] at guardMk
  obtain ⟨r1, hr1, guardMk⟩ := bind_eq_ok guardMk
  cases r1 with
  | Err _ => cases Result.ok_injective guardMk
  | Ok dm => exact ⟨dm, hr1⟩

/-- A successful primitive check validates the canonical signature and finds the `Eq` row. -/
private theorem check_primitive_sig_eq {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk eq : U32}
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (hT : RawTermDenotes (termCell input.t.scope) d.ty T)
    (run : quotient.check_primitive input d kind quot mk (some eq) = Result.ok (.Ok (), output)) :
    (∃ u v, T = quotSigRaw kind quot mk eq u v) ∧
    (∃ eqi, env.Environment.get input.env eq = Result.ok (.Ok eqi)) := by
  unfold quotient.check_primitive at run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨count, _, run⟩ := bind_eq_ok run
  rcases guard_ite_ok run with run | run
  · obtain ⟨_, _, run⟩ := bind_eq_ok run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨⟨u, tA⟩, levelU, run⟩ := bind_eq_ok run
  obtain ⟨⟨t1, v⟩, levelV, run⟩ := bind_eq_ok run
  have levelSteps : LevelSteps input.t t1 := by
    split at levelV
    · obtain ⟨_, _, levelV⟩ := bind_eq_ok levelV
      obtain ⟨⟨_, _⟩, found, levelV⟩ := bind_eq_ok levelV
      cases Result.ok_injective levelV
      exact .step (.step .refl levelU) found
    · cases Result.ok_injective levelV
      exact .step .refl levelU
  obtain ⟨scope1, store1, levels1, inst1, _⟩ := levelSteps.ok store levels inst
  obtain ⟨b3, _, run⟩ := bind_eq_ok run
  obtain ⟨first, guardQ, run⟩ := bind_eq_ok run
  cases first with
  | inr p =>
    cases Result.ok_injective run
    cases b3 with
    | false => cases Result.ok_injective guardQ
    | true =>
      simp only [↓reduceIte] at guardQ
      obtain ⟨r1, _, guardQ⟩ := bind_eq_ok guardQ
      cases r1 with
      | Err _ => cases Result.ok_injective guardQ
      | Ok _ =>
        obtain ⟨⟨_, b⟩, _, guardQ⟩ := bind_eq_ok guardQ
        cases b
        · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
          cases Result.ok_injective guardQ
        · rcases guard_ite_ok guardQ with guardQ | guardQ
          · rcases guard_ite_ok guardQ with guardQ | guardQ
            · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
              cases Result.ok_injective guardQ
            rcases guard_ite_ok guardQ with guardQ | guardQ
            · obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
              cases Result.ok_injective guardQ
            cases Result.ok_injective guardQ
          obtain ⟨_, _, guardQ⟩ := bind_eq_ok guardQ
          cases Result.ok_injective guardQ
  | inl _ =>
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨b4, _, run⟩ := bind_eq_ok run
  obtain ⟨second, guardMk, run⟩ := bind_eq_ok run
  cases second with
  | inr p =>
    cases Result.ok_injective run
    cases b4 with
    | false => cases Result.ok_injective guardMk
    | true =>
      simp only [↓reduceIte] at guardMk
      obtain ⟨r1, _, guardMk⟩ := bind_eq_ok guardMk
      cases r1 with
      | Err _ => cases Result.ok_injective guardMk
      | Ok _ =>
        obtain ⟨⟨_, b⟩, _, guardMk⟩ := bind_eq_ok guardMk
        cases b
        · obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
          cases Result.ok_injective guardMk
        · rcases guard_ite_ok guardMk with guardMk | guardMk
          · rcases guard_ite_ok guardMk with guardMk | guardMk
            · obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
              cases Result.ok_injective guardMk
            rcases guard_ite_ok guardMk with guardMk | guardMk
            · obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
              cases Result.ok_injective guardMk
            cases Result.ok_injective guardMk
          obtain ⟨_, _, guardMk⟩ := bind_eq_ok guardMk
          cases Result.ok_injective guardMk
  | inl _ =>
  obtain ⟨third, guardEq, run⟩ := bind_eq_ok run
  have noError (err : error_ast.Error error.Diagnostic) (state : parse.Input) :
      third ≠ .inr (.Err err, state) := by
    intro rejected
    rw [rejected] at run
    cases (Prod.mk.inj (Result.ok_injective run)).1
  obtain ⟨foundEq, familyEq, guardEq⟩ := bind_eq_ok guardEq
  cases foundEq with
  | Err _ => exact (noError _ _ (Result.ok_injective guardEq).symm).elim
  | Ok former =>
  have hEqRow : ∃ eqi, env.Environment.get input.env eq = Result.ok (.Ok eqi) := ⟨former, familyEq⟩
  have hStage : ∃ t2, third = .inl (t2, some eq) ∧
      StoreOK t2.u.levels t2.scope ∧ TermArenasExtend input.t.scope t2.scope := by
    cases tag : former.kind <;> simp only [tag] at guardEq
    all_goals try (obtain ⟨_, _, rejected⟩ := bind_eq_ok guardEq; exact (noError _ _ (Result.ok_injective rejected).symm).elim)
    rename_i np ni ctors recursive reflexive nested all result index
    split at guardEq
    case h_2 => obtain ⟨_, _, rejected⟩ := bind_eq_ok guardEq; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    split at guardEq
    case h_2 => obtain ⟨_, _, rejected⟩ := bind_eq_ok guardEq; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨wrongBlock, _, guardEq⟩ := bind_eq_ok guardEq
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    obtain ⟨ctorKey, _, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨foundC, ctor, guardEq⟩ := bind_eq_ok guardEq
    cases foundC with
    | Err _ => exact (noError _ _ (Result.ok_injective guardEq).symm).elim
    | Ok con =>
    obtain ⟨⟨row, good⟩, rowCheck, guardEq⟩ := bind_eq_ok guardEq
    have actual : row = con := by
      split at rowCheck
      · split at rowCheck
        · split at rowCheck
          · split at rowCheck <;> exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
          · exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
        · exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
      · exact (Prod.mk.inj (Result.ok_injective rowCheck)).1.symm
    subst row
    rcases guard_ite_ok guardEq with guardEq | rejected
    swap
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected
      exact (noError _ _ (Result.ok_injective rejected).symm).elim
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    rcases guard_ite_ok guardEq with rejected | guardEq
    · obtain ⟨_, _, rejected⟩ := bind_eq_ok rejected; exact (noError _ _ (Result.ok_injective rejected).symm).elim
    obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨⟨_, startEq⟩, level, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨⟨_, _⟩, took, guardEq⟩ := bind_eq_ok guardEq
    cases take_terms took
    obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨_, _, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨_, fresh, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨⟨status, _⟩, accepted, guardEq⟩ := bind_eq_ok guardEq
    obtain ⟨⟨t2, _⟩, returned, guardEq⟩ := bind_eq_ok guardEq
    cases status with
    | Err _ => exact (noError _ _ (Result.ok_injective guardEq).symm).elim
    | Ok done =>
    cases done
    cases Result.ok_injective guardEq
    have inRows key row (found : env.Environment.get input.env key = Result.ok (.Ok row)) :
        ∃ T', RawTermDenotes (termCell t1.scope) row.ty T' := by
      rw [scope1]
      exact rows key row found
    have hEqRes : StoreOK t2.u.levels t2.scope ∧ LevelArenaWF t2.u.levels ∧ InstOK t2 ∧
        TermArenasExtend t1.scope t2.scope := by
      obtain ⟨shape, store', levels', inst', _, levelCell⟩ := terms_level_ok store1 levels1 inst1 level
      have scope : startEq.scope = t1.scope := by rw [shape]
      have terms := checker_new_terms fresh
      obtain ⟨TI, hI⟩ := inRows _ former familyEq
      obtain ⟨TC, hC⟩ := inRows _ con ctor
      obtain ⟨_, nodes, _, ok', wf', memo', _⟩ := check_eq_frame
        (terms ▸ store') (terms ▸ levels') (terms ▸ inst')
        (by rw [terms, scope]; exact hI) (by rw [terms, scope]; exact hC)
        (by rw [terms]; exact LvlEval.param levelCell) accepted
      rw [checker_into_parts_terms returned]
      exact ⟨ok', wf', memo', by rw [← scope, ← terms]; exact nodes⟩
    obtain ⟨store2, _, _, nodes2⟩ := hEqRes
    exact ⟨t2, rfl, store2, by rwa [← scope1]⟩
  obtain ⟨t2, rfl, store2, nodes2⟩ := hStage
  obtain ⟨⟨start, _⟩, took, run⟩ := bind_eq_ok run
  cases take_terms took
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨_, _, run⟩ := bind_eq_ok run
  obtain ⟨base, baseAt, run⟩ := bind_eq_ok run
  simp only [lift, bind_ok, core.option.Option.unwrap_or] at run
  obtain ⟨⟨checkedStatus, _⟩, checkedAt, run⟩ := bind_eq_ok run
  obtain ⟨⟨_, _⟩, _, run⟩ := bind_eq_ok run
  cases checkedStatus with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective run)).1
  | Ok _ =>
  have hckt : base.en.t = t2 := checker_new_terms baseAt
  have hTck : RawTermDenotes (termCell base.en.t.scope) d.ty T := by
    rw [hckt]
    exact hT.mono nodes2.cells
  obtain ⟨hTsig, _⟩ := check_quotient_type_sig (hckt ▸ store2) hTck checkedAt
  exact ⟨⟨u, v, hTsig⟩, hEqRow⟩

private theorem check_primitive_sig_and_prereqs {input output : parse.Input} {d : env.Decl}
    {kind : Str} {quot mk eq : U32}
    (store : StoreOK input.t.u.levels input.t.scope) (levels : LevelArenaWF input.t.u.levels)
    (inst : InstOK input.t)
    (rows : ∀ key row, env.Environment.get input.env key = Result.ok (.Ok row) →
      ∃ T, RawTermDenotes (termCell input.t.scope) row.ty T)
    {T : RawTerm} (hT : RawTermDenotes (termCell input.t.scope) d.ty T)
    (run : quotient.check_primitive input d kind quot mk (some eq) = Result.ok (.Ok (), output)) :
    (∃ u v, T = quotSigRaw kind quot mk eq u v) ∧
    (kind ≠ toStr "type" → ∃ dq, env.Environment.get input.env quot = Result.ok (.Ok dq)) ∧
    ((kind = toStr "lift" ∨ kind = toStr "ind") → ∃ dm, env.Environment.get input.env mk = Result.ok (.Ok dm)) ∧
    (∃ eqi, env.Environment.get input.env eq = Result.ok (.Ok eqi)) := by
  obtain ⟨hSig, hEqRow⟩ := check_primitive_sig_eq store levels inst rows hT run
  exact ⟨hSig, check_primitive_quot_prereq run, check_primitive_mk_prereq run, hEqRow⟩

/-- `quotient::declare` keeps `DeclsClosed`, `DepClosed`, and `LiteralAdmission` on both
session (`inp.root = false`) and import-root (`inp.root = true`) inputs whenever `d` is a
safe quotient declaration whose name is in bounds (as constructed by `Signature::into_decl`). -/
theorem quotient_declsClosed_anyRoot {inp out : parse.Input} {d : env.Decl} {kind : Str} {k : String}
    {ctx : synthetic.Context} {rows : U32 → Option env.Decl}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (hok : StoreOK inp.t.u.levels inp.t.scope) (hlw : LevelArenaWF inp.t.u.levels)
    (hinst : InstOK inp.t) (henv : EnvOK inp.t inp.env ctx rows)
    (hdc : DeclsClosed inp.t inp.env) (hdep : DepClosed inp) (hlit : LiteralAdmission inp)
    (hk : d.kind = .Quot k) (hks : ∃ x, StdModel.strOfString k = Result.ok x)
    (hsafe : d.unsafe_ = false ∧ d.«partial» = false)
    (hNamed : ∃ x, arenaCell inp.env.names d.name.val = some x)
    (h : quotient.declare inp d kind = Result.ok (.Ok (), out)) :
    DeclsClosed out.t out.env ∧ DepClosed out ∧ LiteralAdmission out := by
  obtain ⟨spelling, display, first, quot, selected, mk, atMk, eq, atEq, ctor, checked, t,
    closed, primName, route, -, family, nameMk, -, -, nameEq, -, -, -, primitive, -, validate,
    inserted⟩ := quotient_declare_calls h
  have hKindStr : kind = toStr "type" ∨ kind = toStr "ctor" ∨ kind = toStr "lift" ∨ kind = toStr "ind" := by
    unfold quotient.primitive_name at primName
    simp only [Str.Insts.CoreCmpPartialEqStr.eq, bind_ok] at primName
    split at primName
    · exact .inl (by simpa using ‹decide _ = true›)
    · split at primName
      · exact .inr (.inl (by simpa using ‹decide _ = true›))
      · split at primName
        · exact .inr (.inr (.inl (by simpa using ‹decide _ = true›)))
        · split at primName
          · exact .inr (.inr (.inr (by simpa using ‹decide _ = true›)))
          · obtain ⟨_, _, contra⟩ := bind_eq_ok primName
            cases Result.ok_injective contra
  have step0 : NameStep inp.env first.env ∧ first.env.compact_name_intern = none ∧
      first.t = inp.t ∧ first.views = inp.views ∧
      first.string_package = inp.string_package ∧ DepKeep first inp ∧
      first.env.name_map.flat = inp.env.name_map.flat := by
    rcases route with ⟨-, rfl, -⟩ | ⟨-, hDisp⟩
    · exact ⟨NameStep.refl hnt, hc, rfl, rfl, rfl, DepKeep.refl _, rfl⟩
    · obtain ⟨st, hfl, hc', ht, hv, hdk, hsp, _⟩ := display_name_step_and_flat hnt hc hDisp
      exact ⟨st, hc', ht, hv, hsp, hdk, hfl⟩
  have step1 : NameStep first.env selected.env ∧ selected.env.compact_name_intern = none ∧
      selected = { first with env := selected.env } ∧
      selected.env.name_map.flat = first.env.name_map.flat := by
    rcases family with ⟨-, -, rfl⟩ | ⟨-, hPr⟩
    · exact ⟨NameStep.refl step0.1.2.2.1, step0.2.1, rfl, rfl⟩
    · obtain ⟨st, hfl, hc', hs⟩ := quotient_prerequisite_step_flat step0.1.2.2.1 step0.2.1 hPr
      exact ⟨st, hc', hs, hfl⟩
  obtain ⟨st2, hfl2, hc2, hAtMk⟩ := quotient_prerequisite_step_flat step1.1.2.2.1 step1.2.1 nameMk
  obtain ⟨st3, hfl3, _, hAtEq⟩ := quotient_prerequisite_step_flat st2.2.2.1 hc2 nameEq
  have stepC : NameStep inp.env atEq.env := step0.1.trans (step1.1.trans (st2.trans st3))
  have hAtEqMapFlat : atEq.env.name_map.flat = inp.env.name_map.flat :=
    hfl3.trans (hfl2.trans (step1.2.2.2.trans step0.2.2.2.2.2.2))
  have hAtEqT : atEq.t = inp.t := by rw [hAtEq, hAtMk, step1.2.2.1]; exact step0.2.2.1
  have hAtEqViews : atEq.views = inp.views := by rw [hAtEq, hAtMk, step1.2.2.1]; exact step0.2.2.2.1
  have hAtEqFlag : atEq.string_package = inp.string_package := by
    rw [hAtEq, hAtMk, step1.2.2.1]; exact step0.2.2.2.2.1
  have hAtEqDep : DepKeep atEq inp := by
    rw [hAtEq, hAtMk, step1.2.2.1]; exact step0.2.2.2.2.2.1
  have hrowsC : EnvRows atEq.env rows := henv.table.kept stepC.1
  obtain ⟨T, hT, hT0⟩ := check_closed_ok hok closed
  obtain ⟨⟨u, v, hTsig⟩, hDq, hDm, ⟨eqi, hEqRow⟩⟩ := check_primitive_sig_and_prereqs
    (hAtEqT.symm ▸ hok) (hAtEqT.symm ▸ hlw) (hAtEqT.symm ▸ hinst)
    (fun key row hget => by
      obtain ⟨raw, hraw, -⟩ := henv.tyClosed key row ((env_get_rows hrowsC key row).mp hget)
      exact ⟨raw, hAtEqT.symm ▸ hraw⟩)
    (hAtEqT.symm ▸ hT) primitive
  subst hTsig
  obtain ⟨xP, okP, lwP, instP⟩ := check_primitive_grows primitive
    (hAtEqT.symm ▸ hok) (hAtEqT.symm ▸ hlw) (hAtEqT.symm ▸ hinst)
    (fun key row hget => by
      obtain ⟨raw, hraw, -⟩ := henv.tyClosed key row ((env_get_rows hrowsC key row).mp hget)
      exact ⟨raw, hAtEqT.symm ▸ hraw⟩)
    (hAtEqT.symm ▸ hT)
  obtain ⟨-, -, -, xV, -⟩ := builtinsValidateFrame _ _ _ _ _ _ validate okP lwP instP
  obtain ⟨insEnv, insViews, insT, insFlag, insDep, _⟩ := insert_decl_arc_all_frame inserted
  have hx : TermArenasExtend inp.t.scope out.t.scope := by
    rw [insT]; exact (hAtEqT ▸ xP).trans xV
  have hcP := quotient_primitive_frame primitive
  have hvw : out.views = inp.views := by rw [insViews, hcP, hAtEqViews]
  have hflag : out.string_package = inp.string_package := by rw [insFlag, hcP, hAtEqFlag]
  have hcEnv : checked.env = atEq.env := by rw [hcP]
  have insEnv' : env.Environment.insert atEq.env d = Result.ok (.Ok (), out.env) := hcEnv ▸ insEnv
  obtain ⟨hfresh, outRows, -, map, keys, -⟩ := env_insert_rows hrowsC insEnv'
  have hdcC : DeclsClosed inp.t atEq.env :=
    DeclsClosed.intern hdc hnt stepC.2.2.1 stepC.1.1 stepC.2.2.2.1 stepC.2.2.2.2 stepC.2.1
  have hroots : ∀ root ∈ declRoots d, root = d.ty := by
    intro root mem
    simpa [declRoots, hk] using mem
  have hdcOut : DeclsClosed inp.t out.env := by
    refine DeclsClosed.insert_row hdcC hrowsC outRows hfresh map keys (fun hp => by rw [hsafe.2] at hp; cases hp)
      (by simp [declMeta, hk]) (fun root mem n hn => ?_) (fun root mem nm hl => ?_)
    · rw [hroots root mem] at hn
      rcases quotSig_consts hKindStr (raw_reach hT hn) with ⟨hne, hnq⟩ | ⟨hli, hnm⟩ | hne
      · obtain ⟨dq, hq⟩ := hDq hne
        rw [hnq]
        exact .inl ⟨dq, (env_get_rows hrowsC _ _).mp hq⟩
      · obtain ⟨dm, hm⟩ := hDm hli
        rw [hnm]
        exact .inl ⟨dm, (env_get_rows hrowsC _ _).mp hm⟩
      · rw [hne]
        exact .inl ⟨eqi, (env_get_rows hrowsC _ _).mp hEqRow⟩
    · rw [hroots root mem] at hl
      have := raw_literal hT hl
      rw [quotSig_noLit] at this
      cases this
  have hNamedC : d.name.val < arenaLen atEq.env.names := by
    obtain ⟨x, hxNm⟩ := hNamed
    exact stepC.2.2.1.1.some_lt (stepC.2.2.2.1 _ _ hxNm)
  have hE3 : EnvOK inp.t atEq.env synthetic.Context.LIVE rows := by
    have hELive := envOK_live_of_nameTablesOK henv hnt
    refine ⟨hrowsC, hELive.tyClosed, hELive.valueClosed, hELive.rhsClosed, hELive.resLevel,
      hELive.ctorFields, ?_, ?_, ?_, stepC.2.2.1.1,
      stepC.1.1 ▸ hELive.declsFlat, fun fm hfm => hELive.nameMapFlat fm (hAtEqMapFlat ▸ hfm), hELive.quotKind⟩
    · intro k r text hr hcell hres
      obtain ⟨x, hx0⟩ := arenaCell_of_lt hELive.namesWF (hELive.rowsNamed k r hr)
      obtain rfl := Option.some.inj (hcell.symm.trans (stepC.2.2.2.1 _ _ hx0))
      exact hELive.reservedSafe k r text hr hx0 hres
    · intro text m _ hres
      rw [resolve_live_get _ _ _ (by simp [synthetic.Context.LIVE])] at hres
      obtain ⟨o, ho, hres⟩ := bind_eq_ok hres
      cases Result.ok_injective hres
      exact stepC.2.2.1.2.2.2.2.2.1 text m ho
    · intro k r hr
      exact Nat.lt_of_lt_of_le (hELive.rowsNamed k r hr) stepC.2.1.1
  have hEnv' : EnvOK inp.t out.env synthetic.Context.LIVE (Function.update rows d.name (some d)) :=
    hE3.insert_quot insEnv' hk ⟨_, hT, hT0⟩ hsafe hNamedC hks
  have hdk := quotient_declare_depKeep h
  have hdecl : ∀ n, Declared inp n → Declared out n := by
    intro n hn
    obtain ⟨x, hxr⟩ := declared_rows henv.table hn
    refine declared_of_rows (b := out) outRows hvw hn ⟨x, ?_⟩
    have hne : n ≠ d.name := by rintro rfl; rw [hfresh] at hxr; cases hxr
    rw [Function.update_of_ne hne]
    exact hxr
  refine ⟨DeclsClosed.grow hdcOut hEnv' hx, DepClosed.grow hdep hx hdecl hdk.1 hdk.2.2 hdk.2.1, ?_⟩
  refine LiteralAdmission.grow_cells hok hdep hlit hx (fun u hu => ?_) hflag
    (fun nm hnm sp => spelled_insert hrowsC insEnv' (stepC.spelled hnt hnm sp))
  unfold DepMarked at hu ⊢
  rw [insDep.1, insDep.2.1, insDep.2.2, hcP, hAtEqDep.1, hAtEqDep.2.1, hAtEqDep.2.2] at hu
  exact hu

/-! ### 4. Name-table, store, and row preservation across `install` and `mutual_definition_block` -/

/-- `Environment::put` leaves the four name tables unchanged. -/
theorem env_put_name_tables {ev ev' : env.Environment} {d : alloc.sync.Arc env.Decl}
    (h : env.Environment.put ev d = Result.ok ev') :
    ev'.names = ev.names ∧ ev'.name_map = ev.name_map ∧
    ev'.name_keys = ev.name_keys ∧ ev'.name_intern = ev.name_intern := by
  unfold env.Environment.put at h
  split at h
  · obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    simp only [lift, bind_ok] at h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := decls_mut_back hdm m1
    exact ⟨h1, h2, h3, h4⟩
  · simp only [lift, bind_ok] at h
    obtain ⟨_, -, h⟩ := bind_eq_ok h
    obtain ⟨⟨m, back⟩, hdm, h⟩ := bind_eq_ok h
    obtain ⟨m1, -, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    obtain ⟨-, -, -, h1, h2, h3, h4⟩ := decls_mut_back hdm m1
    exact ⟨h1, h2, h3, h4⟩

/-- `Environment::insert_arc` leaves the four name tables unchanged. -/
theorem env_insert_arc_name_tables {ev : env.Environment} {d : alloc.sync.Arc env.Decl} {p}
    (h : env.Environment.insert_arc ev d = Result.ok p) :
    p.2.names = ev.names ∧ p.2.name_map = ev.name_map ∧
    p.2.name_keys = ev.name_keys ∧ p.2.name_intern = ev.name_intern := by
  unfold env.Environment.insert_arc at h
  unwind h using [env_put_name_tables]
  all_goals first
    | (cases Result.ok_injective h; exact ⟨rfl, rfl, rfl, rfl⟩)
    | (cases Result.ok_injective h; clear_steps; simp_all only [and_self])

/-- `Environment::insert` leaves the four name tables unchanged. -/
theorem env_insert_name_tables {ev : env.Environment} {d : env.Decl} {p}
    (h : env.Environment.insert ev d = Result.ok p) :
    p.2.names = ev.names ∧ p.2.name_map = ev.name_map ∧
    p.2.name_keys = ev.name_keys ∧ p.2.name_intern = ev.name_intern := by
  unfold env.Environment.insert at h
  simp only [lift, bind_ok] at h
  exact env_insert_arc_name_tables h

private theorem insert_arc_rows {ev ev' : env.Environment} {rows : U32 → Option env.Decl}
    {d : env.Decl} (hRows : EnvRows ev rows)
    (h : env.Environment.insert_arc ev (alloc.sync.Arc.new d) = Result.ok (.Ok (), ev')) :
    EnvRows ev' (Function.update rows d.name (some d)) := by
  have hins : env.Environment.insert ev d = Result.ok (.Ok (), ev') := by
    unfold env.Environment.insert
    simpa only [lift, bind_ok] using h
  exact (env_insert_rows hRows hins).2.1

/-- A successful `install` of an unsafe or partial declaration: its core frame, signature validation, and insertion. -/
private theorem install_ok_steps_uninterp {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool}
    (hU : (if d.unsafe_ = true then Result.ok true else Result.ok d.partial : Result Bool) = Result.ok true)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    ∃ (self2 self3 : parse.Input) (k : env.Kind) (o : Option (alloc.sync.Arc env.Identity))
      (ctx : synthetic.Context) (t1 : term.Terms),
      InputInstallCoreEq self2 inp ∧
      parse.validate_signature self2.t self2.env ctx { d with kind := k, identity := o } =
        Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl_arc { self2 with t := t1 } { d with kind := k, identity := o } =
        Result.ok (.Ok (), self3) ∧
      inp'.env = self3.env ∧ inp'.t = self3.t := by
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨b0, _, h⟩ := bind_eq_ok h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          obtain ⟨sVal, hsVal, h⟩ := bind_eq_ok h
          cases sVal with
          | inr p =>
            cases value with
            | none => cases Result.ok_injective hsVal
            | some v =>
              obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
              cases r2 with
              | Ok _ => cases Result.ok_injective hsVal
              | Err e =>
                cases Sum.inr.inj (Result.ok_injective hsVal)
                cases (Prod.mk.inj (Result.ok_injective h)).1
          | inl value1 =>
            obtain ⟨unint, hun, h⟩ := bind_eq_ok h
            have hUnint := Result.ok_injective (hun.symm.trans hU)
            clear hun hU
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            cases s1 with
            | inr p =>
              have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
              subst hUnint
              simp only [↓reduceIte] at hs1
              obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
              obtain ⟨r3, _, hs1⟩ := bind_eq_ok hs1
              cases r3 with
              | Err _ =>
                cases Result.ok_injective hs1
                cases hp1
              | Ok _ =>
                cases value1 with
                | none => cases Result.ok_injective hs1
                | some _ =>
                  obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
                  obtain ⟨r5, _, hs1⟩ := bind_eq_ok hs1
                  cases r5 with
                  | Ok _ => cases Result.ok_injective hs1
                  | Err _ =>
                    cases Result.ok_injective hs1
                    cases hp1
            | inl tup =>
              rcases tup with ⟨self1, k1, value2⟩
              have hCore1 : InputInstallCoreEq self1 inp := by
                rw [hUnint] at hs1
                simp only [↓reduceIte] at hs1
                obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                obtain ⟨⟨_, _⟩, hA, hs1⟩ := bind_eq_ok hs1
                obtain ⟨r3, _, hs1⟩ := bind_eq_ok hs1
                cases r3 with
                | Err _ => cases Result.ok_injective hs1
                | Ok _ =>
                  cases value1 with
                  | none =>
                    cases Result.ok_injective hs1
                    exact check_uninterpreted_expr_install_core hA
                  | some _ =>
                    obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨⟨_, _⟩, hB, hs1⟩ := bind_eq_ok hs1
                    obtain ⟨r5, _, hs1⟩ := bind_eq_ok hs1
                    cases r5 with
                    | Ok _ =>
                      cases Result.ok_injective hs1
                      exact (check_uninterpreted_expr_install_core hB).trans (check_uninterpreted_expr_install_core hA)
                    | Err _ => cases Result.ok_injective hs1
              obtain ⟨b2, _, h⟩ := bind_eq_ok h
              obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
              cases s2 with
              | inr p =>
                have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
                rcases guard_ite_ok hs2 with hs2 | hs2
                · rcases guard_ite_ok hs2 with hs2 | hs2
                  · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                    rcases s3 with ⟨_, _⟩ | q
                    · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      cases Result.ok_injective hs2
                    cases Result.ok_injective hs2
                    rcases guard_ite_ok hs3 with hs3 | hs3
                    · obtain ⟨⟨r2, _⟩, _, hs3⟩ := bind_eq_ok hs3
                      cases r2 with
                      | Ok _ => cases Result.ok_injective hs3
                      | Err _ =>
                        cases Result.ok_injective hs3
                        cases hp1
                    cases Result.ok_injective hs3
                  cases Result.ok_injective hs2
                cases Result.ok_injective hs2
              | inl tup2 =>
                rcases tup2 with ⟨self2, idOpt⟩
                have hCore2 : InputInstallCoreEq self2 self1 := by
                  rcases guard_ite_ok hs2 with hs2 | hs2
                  · rcases guard_ite_ok hs2 with hs2 | hs2
                    · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                      rcases s3 with ⟨_, _⟩ | _
                      · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                        cases Result.ok_injective hs2
                        rcases guard_ite_ok hs3 with hs3 | hs3
                        · obtain ⟨⟨r2, _⟩, hfp, hs3⟩ := bind_eq_ok hs3
                          cases r2 with
                          | Ok _ =>
                            cases Result.ok_injective hs3
                            exact fingerprint_of_install_core hfp
                          | Err _ => cases Result.ok_injective hs3
                        cases Result.ok_injective hs3
                        exact InputInstallCoreEq.refl _
                      cases Result.ok_injective hs2
                    cases Result.ok_injective hs2
                    exact InputInstallCoreEq.refl _
                  cases Result.ok_injective hs2
                  exact InputInstallCoreEq.refl _
                simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
                obtain ⟨ctx3, _, h⟩ := bind_eq_ok h
                obtain ⟨⟨r2, t1⟩, hval1, h⟩ := bind_eq_ok h
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok _ =>
                  subst hUnint
                  simp only [↓reduceIte] at h
                  obtain ⟨⟨r3, self3⟩, hins, h⟩ := bind_eq_ok h
                  cases r3 with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    cases (Prod.mk.inj (Result.ok_injective h)).2
                    have hinsArc : parse.Input.insert_decl_arc { self2 with t := t1 }
                        { d with kind := k1, identity := idOpt } = Result.ok (.Ok (), self3) := by
                      unfold parse.Input.insert_decl at hins
                      simpa only [lift, alloc.sync.Arc.new, bind_ok] using hins
                    exact ⟨self2, self3, k1, idOpt, ctx3, t1, hCore2.trans hCore1, hval1, hinsArc, rfl, rfl⟩

/-- A successful `install` of a safe total declaration: its core frame, signature validation, and insertion. -/
private theorem install_ok_steps_interp {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool}
    (hU : (if d.unsafe_ = true then Result.ok true else Result.ok d.partial : Result Bool) = Result.ok false)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    ∃ (self2 self3 : parse.Input) (k : env.Kind) (o : Option (alloc.sync.Arc env.Identity))
      (ctx : synthetic.Context) (t1 : term.Terms),
      InputInstallCoreEq self2 inp ∧
      parse.validate_signature self2.t self2.env ctx { d with kind := k, identity := o } =
        Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl_arc { self2 with t := t1 } { d with kind := k, identity := o } =
        Result.ok (.Ok (), self3) ∧
      inp'.env = self3.env ∧ inp'.t = self3.t := by
  unfold parse.Input.install at h
  obtain ⟨r0, _, h⟩ := bind_eq_ok h
  cases r0 with
  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
  | Ok _ =>
    obtain ⟨b0, _, h⟩ := bind_eq_ok h
    cases b0 with
    | true =>
      simp only [↓reduceIte] at h
      iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
      cases (Prod.mk.inj (Result.ok_injective h)).1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      obtain ⟨b1, _, h⟩ := bind_eq_ok h
      cases b1 with
      | true =>
        simp only [↓reduceIte] at h
        iterate 8 obtain ⟨_, _, h⟩ := bind_eq_ok h
        cases (Prod.mk.inj (Result.ok_injective h)).1
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        obtain ⟨r1, _, h⟩ := bind_eq_ok h
        cases r1 with
        | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
        | Ok _ =>
          obtain ⟨sVal, hsVal, h⟩ := bind_eq_ok h
          cases sVal with
          | inr p =>
            cases value with
            | none => cases Result.ok_injective hsVal
            | some v =>
              obtain ⟨r2, _, hsVal⟩ := bind_eq_ok hsVal
              cases r2 with
              | Ok _ => cases Result.ok_injective hsVal
              | Err e =>
                cases Sum.inr.inj (Result.ok_injective hsVal)
                cases (Prod.mk.inj (Result.ok_injective h)).1
          | inl value1 =>
            obtain ⟨unint, hun, h⟩ := bind_eq_ok h
            have hUnint := Result.ok_injective (hun.symm.trans hU)
            clear hun hU
            obtain ⟨s1, hs1, h⟩ := bind_eq_ok h
            cases s1 with
            | inr p =>
              have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
              subst hUnint
              simp only [Bool.false_eq_true, ↓reduceIte] at hs1
              obtain ⟨⟨r2, _⟩, _, hs1⟩ := bind_eq_ok hs1
              cases r2 with
              | Err _ =>
                cases Result.ok_injective hs1
                cases hp1
              | Ok _ =>
                obtain ⟨⟨r3, _⟩, _, hs1⟩ := bind_eq_ok hs1
                cases r3 with
                | Err _ =>
                  cases Result.ok_injective hs1
                  cases hp1
                | Ok _ =>
                  cases value1 with
                  | none => cases Result.ok_injective hs1
                  | some _ =>
                    obtain ⟨⟨r4, _⟩, _, hs1⟩ := bind_eq_ok hs1
                    cases r4 with
                    | Err _ =>
                      cases Result.ok_injective hs1
                      cases hp1
                    | Ok _ =>
                      obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
                      rcases guard_ite_ok hs1 with hs1 | hs1
                      · obtain ⟨⟨r5, _⟩, _, hs1⟩ := bind_eq_ok hs1
                        cases r5 with
                        | Ok _ => cases Result.ok_injective hs1
                        | Err _ =>
                          cases Result.ok_injective hs1
                          cases hp1
                      cases Result.ok_injective hs1
            | inl tup =>
              rcases tup with ⟨self1, k1, value2⟩
              have hCore1 : InputInstallCoreEq self1 inp := by
                rw [hUnint] at hs1
                simp only [Bool.false_eq_true, ↓reduceIte] at hs1
                obtain ⟨⟨r2, _⟩, hA, hs1⟩ := bind_eq_ok hs1
                cases r2 with
                | Err _ => cases Result.ok_injective hs1
                | Ok _ =>
                  obtain ⟨⟨r3, _⟩, hB, hs1⟩ := bind_eq_ok hs1
                  cases r3 with
                  | Err _ => cases Result.ok_injective hs1
                  | Ok _ =>
                    have hAB := (check_universe_scope_install_core hB).trans (check_dependencies_install_core hA)
                    cases value1 with
                    | none =>
                      cases Result.ok_injective hs1
                      exact hAB
                    | some _ =>
                      obtain ⟨⟨r4, _⟩, hC, hs1⟩ := bind_eq_ok hs1
                      cases r4 with
                      | Err _ => cases Result.ok_injective hs1
                      | Ok _ =>
                        have hABC := (check_dependencies_install_core hC).trans hAB
                        obtain ⟨⟨_, _⟩, _, hs1⟩ := bind_eq_ok hs1
                        rcases guard_ite_ok hs1 with hs1 | hs1
                        · obtain ⟨⟨r5, _⟩, hD, hs1⟩ := bind_eq_ok hs1
                          cases r5 with
                          | Ok _ =>
                            cases Result.ok_injective hs1
                            exact (check_universe_scope_install_core hD).trans hABC
                          | Err _ => cases Result.ok_injective hs1
                        cases Result.ok_injective hs1
                        exact hABC
              obtain ⟨b2, _, h⟩ := bind_eq_ok h
              obtain ⟨s2, hs2, h⟩ := bind_eq_ok h
              cases s2 with
              | inr p =>
                have hp1 := (Prod.mk.inj (Result.ok_injective h)).1
                rcases guard_ite_ok hs2 with hs2 | hs2
                · rcases guard_ite_ok hs2 with hs2 | hs2
                  · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                    obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                    rcases s3 with ⟨_, _⟩ | q
                    · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      cases Result.ok_injective hs2
                    cases Result.ok_injective hs2
                    rcases guard_ite_ok hs3 with hs3 | hs3
                    · obtain ⟨⟨r2, _⟩, _, hs3⟩ := bind_eq_ok hs3
                      cases r2 with
                      | Ok _ => cases Result.ok_injective hs3
                      | Err _ =>
                        cases Result.ok_injective hs3
                        cases hp1
                    cases Result.ok_injective hs3
                  cases Result.ok_injective hs2
                cases Result.ok_injective hs2
              | inl tup2 =>
                rcases tup2 with ⟨self2, idOpt⟩
                have hCore2 : InputInstallCoreEq self2 self1 := by
                  rcases guard_ite_ok hs2 with hs2 | hs2
                  · rcases guard_ite_ok hs2 with hs2 | hs2
                    · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                      obtain ⟨s3, hs3, hs2⟩ := bind_eq_ok hs2
                      rcases s3 with ⟨_, _⟩ | _
                      · obtain ⟨_, _, hs2⟩ := bind_eq_ok hs2
                        cases Result.ok_injective hs2
                        rcases guard_ite_ok hs3 with hs3 | hs3
                        · obtain ⟨⟨r2, _⟩, hfp, hs3⟩ := bind_eq_ok hs3
                          cases r2 with
                          | Ok _ =>
                            cases Result.ok_injective hs3
                            exact fingerprint_of_install_core hfp
                          | Err _ => cases Result.ok_injective hs3
                        cases Result.ok_injective hs3
                        exact InputInstallCoreEq.refl _
                      cases Result.ok_injective hs2
                    cases Result.ok_injective hs2
                    exact InputInstallCoreEq.refl _
                  cases Result.ok_injective hs2
                  exact InputInstallCoreEq.refl _
                simp only [lift, alloc.sync.Arc.deref, bind_ok] at h
                obtain ⟨ctx3, _, h⟩ := bind_eq_ok h
                obtain ⟨⟨r2, t1⟩, hval1, h⟩ := bind_eq_ok h
                cases r2 with
                | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                | Ok _ =>
                  subst hUnint
                  simp only [Bool.false_eq_true, ↓reduceIte, alloc.sync.Arc.new, alloc.sync.Arc.clone] at h
                  obtain ⟨⟨r3, self3⟩, hins, h⟩ := bind_eq_ok h
                  cases r3 with
                  | Err _ => cases (Prod.mk.inj (Result.ok_injective h)).1
                  | Ok _ =>
                    obtain ⟨_, -, h⟩ := bind_eq_ok h
                    obtain ⟨_, -, h⟩ := bind_eq_ok h
                    cases (Prod.mk.inj (Result.ok_injective h)).2
                    exact ⟨self2, self3, k1, idOpt, ctx3, t1, hCore2.trans hCore1, hval1, hins, rfl, rfl⟩

/-- A successful `install`: its core frame, signature validation, and insertion. -/
private theorem install_ok_steps {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool}
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    ∃ (self2 self3 : parse.Input) (k : env.Kind) (o : Option (alloc.sync.Arc env.Identity))
      (ctx : synthetic.Context) (t1 : term.Terms),
      InputInstallCoreEq self2 inp ∧
      parse.validate_signature self2.t self2.env ctx { d with kind := k, identity := o } =
        Result.ok (.Ok (), t1) ∧
      parse.Input.insert_decl_arc { self2 with t := t1 } { d with kind := k, identity := o } =
        Result.ok (.Ok (), self3) ∧
      inp'.env = self3.env ∧ inp'.t = self3.t := by
  have hU : (if d.unsafe_ = true then Result.ok true else Result.ok d.partial : Result Bool) =
      Result.ok (d.unsafe_ || d.partial) := by
    cases d.unsafe_ <;> rfl
  cases hb : (d.unsafe_ || d.partial)
  · exact install_ok_steps_interp (hU.trans (congrArg Result.ok hb)) h
  · exact install_ok_steps_uninterp (hU.trans (congrArg Result.ok hb)) h

theorem install_tables_store_rows (hArc : ArcBaseGetMutLaw) {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool} {rows : U32 → Option env.Decl}
    (hRows : EnvRows inp.env rows)
    (hnt : NameTablesOK inp.env) (hok : StoreOK inp.t.u.levels inp.t.scope)
    (hlw : LevelArenaWF inp.t.u.levels) (hinst : InstOK inp.t)
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    NameTablesOK inp'.env ∧ inp'.env.compact_name_intern = inp.env.compact_name_intern ∧
    StoreOK inp'.t.u.levels inp'.t.scope ∧ ∃ rows', EnvRows inp'.env rows' := by
  have _ : ArcBaseGetMutLaw := hArc
  obtain ⟨self2, self3, _, _, _, t1, hCore, hval1, hins, hEnv, hT⟩ := install_ok_steps h
  have hT2 : self2.t = inp.t := hCore.1
  have hEnv2 : self2.env = inp.env := hCore.2.1
  have hOkT1 : StoreOK t1.u.levels t1.scope :=
    validate_signature_store_ok (hT2.symm ▸ hok) (hT2.symm ▸ hlw) (hT2.symm ▸ hinst) hval1
  obtain ⟨insEnv, _, insT, _, _, insComp⟩ := insert_decl_arc_all_frame hins
  obtain ⟨hn, hm, hk, hi⟩ := env_insert_name_tables insEnv
  rw [hEnv, hT]
  exact ⟨(hEnv2.symm ▸ hnt).congr hn hm hk hi, insComp.trans (congrArg env.Environment.compact_name_intern hEnv2),
    insT.symm ▸ hOkT1, _, (env_insert_rows (hEnv2.symm ▸ hRows) insEnv).2.1⟩

private theorem install_compact {inp inp' : parse.Input} {d : env.Decl}
    {value : Option U32} {thm fp : Bool}
    (h : parse.Input.install inp d value thm fp = Result.ok (.Ok (), inp')) :
    inp'.env.compact_name_intern = inp.env.compact_name_intern := by
  obtain ⟨_, _, _, _, _, _, hCore, -, hins, hEnv, -⟩ := install_ok_steps h
  rw [hEnv]
  exact (insert_decl_arc_all_frame hins).2.2.2.2.2.trans
    (congrArg env.Environment.compact_name_intern hCore.2.1)

private theorem insert_decl_nameMap_local {inp out : parse.Input} {d : env.Decl}
    (h : parse.Input.insert_decl inp d = Result.ok (.Ok (), out)) :
    out.env.name_map = inp.env.name_map :=
  insert_nameMap (insert_decl_env h)

private theorem mutual_insert_loop_nameMap (names : alloc.vec.Vec U32)
    (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (iter : alloc.vec.into_iter.IntoIter (env.Decl × U32)) (self : parse.Input)
      (res : _root_.Sum parse.Input (core.result.Result Unit (error_ast.Error error.Diagnostic) × parse.Input)),
      parse.Input.mutual_definitions_loop0_loop0 iter self names scope = Result.ok res →
      ∀ out, res = .inl out →
        out.env.name_map = self.env.name_map ∧
        out.env.compact_name_intern = self.env.compact_name_intern := by
  partial_induct parse.Input.mutual_definitions_loop0_loop0
  intro loop ih iter self res h out hres
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    subst hres; cases Result.ok_injective h; exact ⟨rfl, rfl⟩
  | some p =>
    obtain ⟨⟨r, self1⟩, hins, h⟩ := bind_eq_ok h
    cases r with
    | Err _ => subst hres; cases Result.ok_injective h
    | Ok u =>
      cases u
      simp only [lift, bind_ok] at h
      obtain ⟨hm, hc⟩ := ih iter1 _ res h out hres
      exact ⟨(show out.env.name_map = self1.env.name_map from hm).trans (insert_decl_nameMap_local hins),
        (show out.env.compact_name_intern = self1.env.compact_name_intern from hc).trans (insert_decl_compact hins)⟩

private theorem call_of_map_err' {T E F O : Type} {inst : core.ops.function.FnOnce O E F}
    {x : Result (core.result.Result T E × parse.Input)} {r : core.result.Result T E} {s : parse.Input} {f : O} {v : T}
    (hc : x = Result.ok (r, s)) (hm : core.result.Result.map_err inst r f = Result.ok (.Ok v)) :
    x = Result.ok (.Ok v, s) := by
  rw [map_err_ok_inv hm] at hc
  exact hc

private theorem mutual_loop0_nameMap (decls : alloc.vec.Vec (env.Decl × U32))
    (names : alloc.vec.Vec U32) (scope : alloc.vec.Vec (U32 × Usize)) :
    ∀ (self : parse.Input) (iter : core.slice.iter.Iter (env.Decl × U32)) res,
      parse.Input.mutual_definitions_loop0 self decls names scope iter = Result.ok res →
      ∀ out, (res = .inr out ∨ res = .inl (.Ok (), out)) →
        out.env.name_map = self.env.name_map ∧
        out.env.compact_name_intern = self.env.compact_name_intern := by
  partial_induct parse.Input.mutual_definitions_loop0
  intro loop ih self iter res h out hres
  obtain ⟨⟨o, iter1⟩, _, h⟩ := bind_eq_ok h
  simp only [Aeneas.Std.uncurry_apply_pair] at h
  obtain ⟨s, hs, h⟩ := bind_eq_ok h
  cases o with
  | none =>
    obtain ⟨iter2, _, hs⟩ := bind_eq_ok hs
    obtain ⟨s1, hs1, hs⟩ := bind_eq_ok hs
    cases s1 with
    | inr p =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases hres
        exact absurd rfl (mutual_insert_loop_err names scope _ _ _ hs1 out)
    | inl self1 =>
      cases Result.ok_injective hs
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
        exact mutual_insert_loop_nameMap names scope iter2 self (.inl out) hs1 out rfl
      · cases hres
  | some p =>
    dsimp only at hs
    cases s with
    | inl q =>
      cases Result.ok_injective h
      rcases hres with hres | hres
      · cases hres
      · cases Sum.inl.inj hres
        exfalso
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hs
        unwind hs
        all_goals cases Result.ok_injective hs
    | inr s' =>
      cases s' with
      | inr _ =>
        cases Result.ok_injective h
        exfalso
        simp only [lift, alloc.sync.Arc.deref, bind_ok] at hs
        unwind hs
        all_goals cases Result.ok_injective hs
      | inl tup =>
        have key : ∃ (self1 self2 : parse.Input) (t' : term.Terms) (ps ps' : Slice U32)
            (sc0 sc1 : Slice (U32 × Usize)) (rej rej' : Bool) (d0 : env.Decl) (v0 : U32),
            tup = ({ self2 with t := t' }, decls, names, scope, iter1) ∧
            parse.Input.check_uninterpreted_expr self d0.ty ps sc0 rej = Result.ok (.Ok (), self1) ∧
            parse.Input.check_uninterpreted_expr self1 v0 ps' sc1 rej' = Result.ok (.Ok (), self2) := by
          obtain ⟨d0, v0⟩ := p
          simp only [lift, alloc.sync.Arc.deref, bind_ok] at hs
          unwind hs
          all_goals first
            | (cases Result.ok_injective hs
               exact ⟨_, _, _, _, _, _, _, _, _, d0, v0, rfl,
                 call_of_map_err' ‹_› ‹_›, call_of_map_err' ‹_› ‹_›⟩)
            | cases Result.ok_injective hs
        obtain ⟨self1, self2, t', _, _, _, _, _, _, _, _, rfl, hu1, hu2⟩ := key
        simp only at h
        have hE1 : self1.env = self.env := (check_uninterpreted_expr_install_core hu1).2.1
        have hE2 : self2.env = self1.env := (check_uninterpreted_expr_install_core hu2).2.1
        obtain ⟨hRecM, hRecC⟩ := ih { self2 with t := t' } iter1 res h out hres
        exact ⟨hRecM.trans (congrArg env.Environment.name_map (hE2.trans hE1)),
          hRecC.trans (congrArg env.Environment.compact_name_intern (hE2.trans hE1))⟩

theorem mutual_definition_block_nameMap {inp out : parse.Input}
    {defs : alloc.vec.Vec declaration.MutualDefinition} {sf : declaration.Safety}
    (h : declaration.Input.mutual_definition_block inp defs sf = Result.ok (.Ok (), out)) :
    out.env.name_map = inp.env.name_map ∧
    out.env.compact_name_intern = inp.env.compact_name_intern := by
  obtain ⟨_, _, decls, -, -, hmd⟩ := mutual_definition_block_calls h
  unfold parse.Input.mutual_definitions at hmd
  iterate 3 obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
  obtain ⟨b, _, hmd⟩ := bind_eq_ok hmd
  cases b with
  | true =>
    simp only [↓reduceIte] at hmd
    obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
    cases (Prod.mk.inj (Result.ok_injective hmd)).1
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hmd
    iterate 4 obtain ⟨_, _, hmd⟩ := bind_eq_ok hmd
    obtain ⟨s3, hs3, hmd⟩ := bind_eq_ok hmd
    cases s3 with
    | inl p =>
      cases Result.ok_injective hmd
      exact mutual_loop0_nameMap decls _ _ inp _ (.inl (.Ok (), out)) hs3 out (.inr rfl)
    | inr self1 =>
      obtain ⟨_, rfl⟩ := Prod.mk.inj (Result.ok_injective hmd)
      exact mutual_loop0_nameMap decls _ _ inp _ (.inr self1) hs3 self1 (.inl rfl)

/-! ### 5. Full `declare_nameMapFlat_full` (active module view & import root) -/

/-- `Input::declare` of a constant, quotient primitive, or mutual definition block preserves
`env.name_map.flat` under both idle and active module views and on both session and import-root
inputs. -/
theorem declare_nameMapFlat_full {inp out : parse.Input} {d : declaration.Declaration}
    (hnt : NameTablesOK inp.env) (hc : inp.env.compact_name_intern = none)
    (hnotInd : ∀ blk, d ≠ .Inductive blk)
    (h : declaration.Input.declare inp d = Result.ok (.Ok (), out)) :
    out.env.name_map.flat = inp.env.name_map.flat := by
  obtain ⟨checked, -, inner, registration⟩ := declare_success_calls h
  have hInner : checked.env.name_map.flat = inp.env.name_map.flat ∧
      checked.env.compact_name_intern = none := by
    rcases declare_inner_arms inner with ⟨-, rfl⟩ | ⟨-, arm⟩
    · exact ⟨rfl, hc⟩
    · cases d with
      | Axiom sig uns =>
        obtain ⟨decl, -, hi⟩ := arm
        exact ⟨by rw [install_nameMap hi], (install_compact hi).trans hc⟩
      | Definition sig val hints safety =>
        obtain ⟨-, decl, -, hi⟩ := arm
        exact ⟨by rw [install_nameMap hi], (install_compact hi).trans hc⟩
      | Theorem sig val =>
        obtain ⟨-, decl, -, hi⟩ := arm
        exact ⟨by rw [install_nameMap hi], (install_compact hi).trans hc⟩
      | Opaque sig val uns =>
        obtain ⟨-, decl, -, hi⟩ := arm
        exact ⟨by rw [install_nameMap hi], (install_compact hi).trans hc⟩
      | Inductive block => exact absurd rfl (hnotInd block)
      | Quotient sig kind =>
        obtain ⟨kindStr, s, decl, inp1, -, -, -, hq, hf⟩ := arm
        obtain ⟨hf1, hc1⟩ := quotient_nameMapFlat_anyRoot hnt hc hq
        rw [(finish_package_ok hf).2.2.1]
        exact ⟨hf1, hc1⟩
      | MutualDefinitions defs safety =>
        obtain ⟨hm, hc'⟩ := mutual_definition_block_nameMap arm
        exact ⟨by rw [hm], hc'.trans hc⟩
  rcases registration with rfl | ⟨_, _, -, -, hReg⟩
  · exact hInner.1
  · exact (register_installed_nameMapFlat hInner.2 hReg).trans hInner.1

end Layered.Check
