import Layered.Stateful.InductiveZeroRank
import LeapRefinement.Host.Transfer.Exclusive
import Model.Module.Cone
import Layered.Check.InductiveDeclareEntry
import Layered.Check.CheckBlockNested
import Layered.Check.NestedSetSupported
import Layered.Check.InputShape

/-!
# Milestone 3 inductive block decomposition (`inductive.rs`, `stateful-layer-m3-inductive.md`)

Complete stage-by-stage statement decomposition of `inductive.add_typed` (`Declare.lean`) against
`fd7185ea7f`, matching `stateful-layer-m3-inductive.md` §§1.3–2.9 (`BlockRecords.Generated` only;
Row N4 `check_zero_rank` / `check_zero_rank_inner` lives in `Layered.Stateful.InductiveZeroRank`):
- §1.3: `identical_inductive_sim` (`declaration/identical.rs`);
- §1.4: `finish_package_frame`, `stage_store_spec`, `take_package_store_frame`,
  `take_package_store_spec`, `return_package_verdicts_frame`, `return_package_verdicts_rep`;
- §1.5 (body-level `save_decls` chain, `host-interface.md:225`): `DeclMapReply`, `saveDeclsReply`,
  `save_decls_reply_spec` (exercising both `Arc::get_mut` branches under `ArcReplyOK` with explicit
  empty-holders precondition), pure source `restore_decls_ok` / `discard_decls_err`, dual-path
  `SavedDeclsMode`/`EnvJournaledDuringSave`/`OuterMarksUntouched`/`RepPhysFailedDuringSave`/
  `IndFailCoreDuringSave`, `with_saved_decls_reply_err`, and monomorphized
  `with_saved_decls_gen_aux_reply_frame`;
- §2.2 S0–S5: front checks, formers (`type_former_telescope`, `check_type_formers`,
  `check_ctor_param_domains`), `declare_checked_inductives`, constructors (`unannotated`,
  `expose_head`, `positive`, `check_ctor`, `check_ctors`), and elimination
  (`eliminates_only_into_prop`);
- §2.2 S6: recursor generation and computation rules (`binder_locals`, `motive_info`,
  `motive_infos`, `ctor_fields`, `minor_premise`, `minor_premises`, `Recursors.rule`/`rules`/
  `declarations`, `recursor_declarations`, `without_rules`, `RecursorApp.check_rule`,
  `recursor_rules_preserve_types`, `check_recursor_rules`, `check_computation_rules`,
  `install_rules`);
- §2.2 N1–N3, N5–N6, S7: nested discovery, group order, auxiliary generation, restoration,
  public constructors, occurrences, restored checks, metadata, validation;
- §2.3: `may_have_nested_sound` (non-hitting characterization below `np` leading `Pi`s);
- §§2.4–2.6: `BlockStageInv`, body-level `save_decls`-chain frames (`generateNestedReply`,
  `checkBlockWithStoreReply`, `checkBlockReply`), and `inductive_unsafe_block_body_sim`;
- §2.9: `ConeReachable` through `add_typed_refs_in_cone` (`RefsInCone`).
-/

set_option autoImplicit false

open Aeneas Aeneas.Std Result Kernel KernelModel
open Leap.EndStatement Leap.Refinement.Terms Leap.Refinement.Levels
open Leap.Host Leap.Host.Transfer
open Layered.Terms Layered.Check Layered.Session Layered.Sim

noncomputable section

namespace Layered.Stateful

/-! ### Shared input/freshness well-formedness helpers -/

/-- Name handle `nm` does not denote any already-accepted row in `Model.allRows k.entries`,
so inserting/replacing `nm` preserves `RepRowsForward`. -/
def FreshOfAccepted (k : Model.K) (s : parse.Input) (nm : U32) : Prop :=
  ∀ r ∈ Model.allRows k.entries, ¬ DenotesName s nm r.name

/-- Expression handles of an `inductive.Info` (`motive`, `major`, `indices`) lie in `t.scope`. -/
structure InfoHandlesIn (t : term.Terms) (info : inductive.Info) : Prop where
  indices : ∀ i ∈ info.indices.val, i.val < termLen t.scope
  major : info.major.val < termLen t.scope
  motive : info.motive.val < termLen t.scope

/-- Handle and name well-formedness of an `inductive.Recursors` bundle against `(t, nLen)`. -/
structure RecursorsWF (t : term.Terms) (nLen : Nat) (recs : inductive.Recursors) : Prop where
  names : ∀ n ∈ recs.names.val, n.val < nLen
  universes : ∀ u ∈ recs.universes.val, u.val < nLen
  levels : ∀ l ∈ recs.levels.val, l.val < arenaLen t.u.levels
  params : ∀ p ∈ recs.params.val, p.val < termLen t.scope
  motives : ∀ m ∈ recs.motives.val, m.val < termLen t.scope
  minors : ∀ m ∈ recs.minors.val, m.val < termLen t.scope

/-- Handle and name well-formedness of an `inductive.RecursorApp` against `(t, nLen)`. -/
structure RecursorAppWF (t : term.Terms) (nLen : Nat) (app : inductive.RecursorApp) : Prop where
  «name» : app.«name».val < nLen
  induct : app.induct.val < nLen
  levels : ∀ l ∈ app.levels.val, l.val < arenaLen t.u.levels
  inductLevels : ∀ l ∈ app.induct_levels.val, l.val < arenaLen t.u.levels
  pref : ∀ p ∈ app.«prefix».val, p.val < termLen t.scope
  inductArgs : ∀ a ∈ app.induct_args.val, a.val < termLen t.scope

/-- Handle and name well-formedness of block inputs `(inds, ctors)` against `s`. -/
def BlockInputsWF (s : parse.Input) (inds : List inductive.Ind) (ctors : List inductive.Ctor) :
    Prop :=
  (∀ ind ∈ inds, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind) ∧
  (∀ c ∈ ctors, CtorHandlesIn s.t c ∧ CtorNamesIn (arenaLen s.env.names) c)

/-- Handle and name well-formedness of `inductive.BlockHeader` against `s`. -/
def BlockHeaderWF (s : parse.Input) (hdr : inductive.BlockHeader) : Prop :=
  (∀ n ∈ hdr.names.val, n.val < arenaLen s.env.names) ∧
  (∀ p ∈ hdr.ps.val, p.val < arenaLen s.env.names) ∧
  (∀ l ∈ hdr.levels.val, l.val < arenaLen s.t.u.levels)

/-- `ordered_ctors`: the constructors are grouped by family in the order of the formers, each family's in its own
order. -/
def CtorsFamilyMajor (inds : List inductive.Ind) (ctors : List inductive.Ctor) : Prop :=
  ctors = inds.flatMap fun i => ctors.filter (·.induct == i.d.«name»)

/-- Denotation tie between lowered `(inds, ctors, header)` block inputs and `b : Model.BlockDecl`. -/
def DenotesBlockInputs (s : parse.Input) (inds : List inductive.Ind)
    (ctors : List inductive.Ctor) (hdr : inductive.BlockHeader) (b : Model.BlockDecl) : Prop :=
  inds ≠ [] ∧
  hdr.np.val = b.params ∧
  hdr.names.val = inds.map (·.d.«name») ∧
  hdr.ps.val.Nodup ∧
  (∀ i₀ rest, inds = i₀ :: rest → hdr.ps.val = i₀.d.params.val) ∧
  List.Forall₂ (fun p l => arenaCell s.t.u.levels l.val = some (.Param p)) hdr.ps.val hdr.levels.val ∧
  (∀ c ∈ ctors, c.induct ∈ hdr.names.val) ∧
  ctors.length = (inds.map (·.ctors.val.length)).sum ∧
  List.Forall₂ (fun (ind : inductive.Ind) (t : Model.IndDecl) =>
    DenotesSig s ind.d t.sig ∧
    ind.d.params.val.Nodup ∧
    ind.d.«partial» = false ∧
    ind.all.val = hdr.names.val ∧
    ind.ctors.val = (ctors.filter (fun c => c.induct == ind.d.«name»)).map (·.d.«name») ∧
    ind.params.val = b.params ∧ ind.indices.val = t.indices ∧ ind.d.unsafe_ = t.unsafeFlag ∧
    List.Forall₂ (fun (p : inductive.Ctor × Nat) (cd : Model.CtorDecl) =>
      DenotesSig s p.1.d cd.sig ∧ p.1.d.params.val.Nodup ∧ p.1.d.«partial» = false ∧
      p.1.induct = ind.d.«name» ∧ p.1.index.val = p.2 ∧
      p.1.params.val = b.params ∧ p.1.fields.val = cd.fields ∧ p.1.d.unsafe_ = cd.unsafeFlag)
      ((ctors.filter (fun c => c.induct == ind.d.«name»)).zipIdx) t.ctors)
    inds b.types

/-! ### §1.3 Identical inductive redeclaration (`declaration/identical.rs`) -/

/-- `identical_redeclaration` on `Declaration.Inductive` is read-only and sound for
`Model.Identical`, using `RepRows.declIdentity` (`DeclIdentityOK`) and `Equal` DAG soundness. -/
theorem identical_inductive_sim {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {b : Model.BlockDecl}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hden : DenotesInductiveBlock s block b)
    (hcall : declaration.identical.Input.identical_redeclaration s (.Inductive block) = .ok r) :
    r = .Ok true → Model.Identical k.entries (.inductive b.params b.types) := by
  sorry

/-! ### §1.4 Package store and verdict lifecycle -/

/-- Term-side physical well-formedness of an unpacked input (`TermsPhysOK`, `TermNamesIn`,
`freshBase`, zero term leases, and unpacked term arenas/maps). Shared between `RepPhysFailed`
and `RepPhysFailedDuringSave` so `env`-preserving helpers (`native.record` rewind, nested
container-level checks, and nested recursor restoration) work identically inside and outside
`with_saved_decls` (including the shared-`Arc` save branch where `Unleased` is false). -/
structure TermsOnlyPhys (s : parse.Input) : Prop where
  terms : TermsPhysOK s.t
  termNames : TermNamesIn s.t s.env.names
  freshBase : s.t.scope.hints.packed = none ∧ s.t.scope.base_len = 0#usize
  termsUnleased :
    s.t.scope.packed.leases = 0#usize ∧
    s.t.scope.extra.leases = 0#usize ∧
    s.t.scope.level_args.leases = 0#usize ∧
    s.t.scope.wide_masks.leases = 0#usize ∧
    s.t.scope.nats.leases = 0#usize ∧
    s.t.scope.strs.leases = 0#usize ∧
    s.t.scope.free_bounds.leases = 0#usize ∧
    s.t.scope.hints.heads.leases = 0#usize ∧
    s.t.scope.hints.previous.leases = 0#usize ∧
    s.t.u.levels.leases = 0#usize ∧
    s.t.u.map.leases = 0#usize
  termsUnpacked :
    s.t.scope.packed.base.flat = none ∧
    s.t.scope.extra.base.flat = none ∧
    s.t.scope.level_args.base.flat = none ∧
    s.t.scope.wide_masks.base.flat = none ∧
    s.t.scope.nats.base.flat = none ∧
    s.t.scope.strs.base.flat = none ∧
    s.t.scope.free_bounds.base.flat = none ∧
    s.t.u.levels.base.flat = none ∧
    s.t.u.map.base.flat = none

theorem RepPhysFailed.termsOnly {s : parse.Input} {rows : U32 → Option env.Decl}
    (h : RepPhysFailed s rows) : TermsOnlyPhys s where
  terms := h.terms
  termNames := h.termNames
  freshBase := h.freshBase
  termsUnleased := ⟨h.unleased.2.2.2.2.1, h.unleased.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.2.2.2.2.2.1, h.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    h.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
  termsUnpacked := ⟨h.unpacked.1, h.unpacked.2.1, h.unpacked.2.2.1, h.unpacked.2.2.2.1,
    h.unpacked.2.2.2.2.1, h.unpacked.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.1,
    h.unpacked.2.2.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.2.2.1⟩

/-- `parse.Input.stage_store` (`stateful-layer-m3-inductive.md` §1.4): preserves `StorePhysOK`
and `HolderOK` across every intra-block checker stage, resetting values/verdicts whenever
`context.known()` changes and merging `base_verdicts` when `known` matches. -/
theorem stage_store_spec {s : parse.Input} {st st' stRem : nbe.Store} {ctx : synthetic.Context}
    (hphys : StorePhysOK st s.t.scope s.env.names)
    (hhold : HolderOK s.t s.env st.verdict_known st.native)
    (hbase : HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2)
    (hcall : parse.Input.stage_store s st ctx = .ok (st', stRem)) :
    StorePhysOK st' s.t.scope s.env.names ∧
    HolderOK s.t s.env st'.verdict_known st'.native ∧
    st'.verdict_known = ctx.known := by
  sorry

/-- Physical rewind lemma for `native.record` (`native.rs:28-50`), usable from `IndFailCore`
without `EnvOK` or `HolderOK`: `native.record` checkpoints and rewinds `s.t` around every
operation, preserving `TermsOnlyPhys` and bidirectional `ArenasExtend`. -/
theorem native_record_phys_rewind {s : parse.Input} {t' : term.Terms} {ctx : synthetic.Context}
    {verdicts verdicts' : std.collections.hash.map.HashMap U32 Bool
      rustc_hash.FxBuildHasher alloc.alloc.Global}
    {ops : Slice U32}
    (ht : TermsOnlyPhys s)
    (hcall : native.record s.t s.env ctx verdicts ops = .ok (t', verdicts')) :
    ArenasExtend s { s with t := t' } ∧
    ArenasExtend { s with t := t' } s ∧
    TermsOnlyPhys { s with t := t' } := by
  sorry

/-- `parse.Input.take_package_store` full `Rep` spec (`stateful-layer-m3-inductive.md` §1.4):
establishes `StorePhysOK` and `HolderOK` on `checks` while preserving `Rep` apart from temporarily
moving out `package_verdicts`. -/
theorem take_package_store_spec {s s' : parse.Input} {checks : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr)
    (hcall : parse.Input.take_package_store s = .ok (checks, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ s'.env = s.env ∧
    StorePhysOK checks s'.t.scope s'.env.names ∧
    HolderOK s'.t s'.env checks.verdict_known checks.native ∧
    Rep { s' with package_verdicts := s.package_verdicts } k g ctr := by
  sorry

/-! ### Replacing `package_verdicts`

The failed-input core and its parts read no field but the projections of `t`, `env`, `dependencies`
and the arenas, so replacing `package_verdicts` keeps them. -/

/-- `ArenasExtend` between two inputs that differ only in `package_verdicts`. -/
theorem arenasExtend_of_packageVerdicts {s : parse.Input} {pv} :
    ArenasExtend s { s with package_verdicts := pv } :=
  ⟨Layered.Check.TermsPrefix.refl _, NamesPrefix.refl _, TermArenasExtend.refl _, ArenaExtends.refl _,
   ArenaExtends.refl _, ArenaExtends.refl _⟩
theorem RepPhysFailed.of_packageVerdicts {s : parse.Input} {rows : U32 → Option env.Decl} {pv}
    (h : RepPhysFailed s rows) : RepPhysFailed { s with package_verdicts := pv } rows :=
  ⟨h.envRows, h.keys, h.terms, h.termNames, h.envNames, h.envHandles, h.quotValid, h.unpacked,
   h.freshBase, h.compactNone, h.unleased, h.depsTail⟩

theorem RepRowsForward.of_packageVerdicts {s : parse.Input} {k : Model.K} {g : RepGhost} {pv}
    (h : RepRowsForward s k g) : RepRowsForward { s with package_verdicts := pv } k g := by
  intro r hr
  obtain ⟨i, raw, h1, h2⟩ := h r hr
  exact ⟨i, raw, h1,
    DenotesRow.mono (arenasExtend_of_packageVerdicts (s := s) (pv := pv)) h2⟩

theorem RepMarks.of_packageVerdicts {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {pv}
    (h : RepMarks s k g ctr) : RepMarks { s with package_verdicts := pv } k g ctr :=
  ⟨h.mark, h.views.congr rfl rfl, h.readers, h.transaction, h.parents, h.owners, h.journaled, h.chain,
   h.nameChain, h.depUndo, h.outermost, h.depUndoDesc, h.outermostUndo, h.constant, h.model⟩

theorem RepCachesFailed.of_packageVerdicts {s : parse.Input} {pv}
    (h : RepCachesFailed s) : RepCachesFailed { s with package_verdicts := pv } :=
  ⟨h.baseHolder, h.constant⟩

theorem IndFailCore.of_packageVerdicts {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {pv}
    (h : IndFailCore s₀ k g ctr s) : IndFailCore s₀ k g ctr { s with package_verdicts := pv } := by
  obtain ⟨htf, hae, rows', hp, hrw, hrm, hrc⟩ := h
  exact ⟨htf, hae, rows', RepPhysFailed.of_packageVerdicts hp, RepRowsForward.of_packageVerdicts hrw,
    RepMarks.of_packageVerdicts hrm, RepCachesFailed.of_packageVerdicts hrc⟩

/-- m3-inductive §1.6: a represented input reached by arena growth from `s₀` satisfies the failed core relative
to `s₀`. -/
theorem IndFailCore.of_rep_extend {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hext : ArenasExtend s₀ s) (hrep : Rep s k g ctr) : IndFailCore s₀ k g ctr s := by
  obtain ⟨unfailed, _, phys, rows, marks, caches, _⟩ := hrep
  refine ⟨unfailed, hext, g.rows, phys.core, rows.complete, ?_, ?_⟩
  · cases g
    exact marks
  · exact ⟨caches.baseHolder, caches.constant⟩

/-- `parse.Input.take_package_store` physical/error frame: moves `s.package_verdicts` into a
fresh `nbe.Store` staged for the current context and runs `native::record` (via
`native_record_phys_rewind`, which rewinds `s.t`), preserving `ArenasExtend` bidirectionally,
`s'.env = s.env`, `IndFailCore`, and `StorePhysOK`. -/
theorem take_package_store_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.take_package_store s = .ok (checks, s')) :
    ArenasExtend s s' ∧ ArenasExtend s' s ∧ s'.env = s.env ∧
    IndFailCore s₀ k g ctr s' ∧
    StorePhysOK checks s'.t.scope s'.env.names := by
  obtain ⟨ctx, empty, original, staged, _, ops, _, _, horiginal, hstage, _, hrecord,
    hchecks, hout⟩ := Layered.Check.take_package_store_fields hcall
  obtain ⟨unfailed, hbase, rows, phys, forward, marks, caches⟩ := hcore
  obtain ⟨hgrow, hrewind, hterms⟩ := native_record_phys_rewind phys.termsOnly hrecord
  let t' := s'.t
  have heq : s' = { s with t := t', package_verdicts := (nbe.Known.NONE, empty) } := hout
  rw [heq]
  have hunpacked : InputUnpacked { s with t := t' } := by
    obtain ⟨p, e, a, w, n, str, f, l, m⟩ := hterms.termsUnpacked
    exact ⟨p, e, a, w, n, str, f, l, m, phys.unpacked.2.2.2.2.2.2.2.2.2⟩
  have hunleased : Unleased { s with t := t' } := by
    obtain ⟨p, e, a, w, n, str, f, h, hpr, l, m⟩ := hterms.termsUnleased
    exact ⟨phys.unleased.1, phys.unleased.2.1, phys.unleased.2.2.1,
      phys.unleased.2.2.2.1, p, e, a, w, n, str, f, h, hpr, l, m,
      phys.unleased.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩
  have phys' : RepPhysFailed { s with t := t' } rows :=
    ⟨phys.envRows, phys.keys, hterms.terms, hterms.termNames, phys.envNames,
      envHandlesIn_mono_terms phys.terms.store.terms.store hterms.terms.store.terms.store
        phys.terms.levels.mem hterms.terms.levels.mem phys.envHandles hgrow.1,
      phys.quotValid, hunpacked, hterms.freshBase, phys.compactNone, hunleased, phys.depsTail⟩
  have chain : ((g.marks.reverse.map (·.inpC.t)) ++ [t']).Pairwise TermsPrefix := by
    have old := marks.chain
    rw [List.pairwise_append] at old ⊢
    refine ⟨old.1, List.pairwise_singleton _ _, ?_⟩
    intro x hx y hy
    rw [List.mem_singleton] at hy
    subst y
    exact (old.2.2 x hx s.t (List.mem_singleton_self _)).trans hgrow.1
  have core' : IndFailCore s₀ k g ctr { s with t := t' } := by
    refine ⟨unfailed, Layered.Sim.ArenasExtend.trans hbase hgrow, rows, phys', ?_, ?_, ?_⟩
    · intro row mem
      obtain ⟨nm, raw, present, denotes⟩ := forward row mem
      exact ⟨nm, raw, present, denotes.mono hgrow⟩
    · exact { marks with views := marks.views.congr rfl rfl, chain := chain }
    · exact ⟨caches.baseHolder.grow hgrow.2.2.1 hgrow.2.2.2.1
        (IndexExtends.refl _) (IndexExtends.refl _) (rowsKept_refl _), caches.constant⟩
  refine ⟨hgrow, hrewind, rfl, IndFailCore.of_packageVerdicts core', ?_⟩
  obtain ⟨selected, _, hselected, hstaged⟩ := stage_store_fields hstage
  have hpos : StorePhysOK selected s.t.scope s.env.names :=
    storePhysOK_for_context (storePhysOK_with_verdicts horiginal) hselected
  have hstagedPhys : StorePhysOK staged s.t.scope s.env.names := by
    rw [hstaged]
    exact ⟨hpos.termsIn, ⟨hpos.names.lvlNames, hpos.names.valNames⟩⟩
  have hchecksPhys : StorePhysOK checks s.t.scope s.env.names := by
    rw [hchecks]
    exact ⟨hstagedPhys.termsIn, ⟨hstagedPhys.names.lvlNames, hstagedPhys.names.valNames⟩⟩
  exact storePhysOK_mono phys.terms.store.terms.store hterms.terms.store.terms.store
    phys.keys.tables.1 phys.keys.tables.1 hchecksPhys hgrow.1 hgrow.2.1

/-- `parse.Input.return_package_verdicts` physical/error frame: writes `checks.into_verdicts()`
back into `s'.package_verdicts`, preserving `s.t`, `s.env`, and `IndFailCore`. -/
theorem return_package_verdicts_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {checks : nbe.Store}
    (hcore : IndFailCore s₀ k g ctr s)
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    s' = { s with package_verdicts := (checks.verdict_known, checks.native) } ∧
    IndFailCore s₀ k g ctr s' := by
  unfold parse.Input.return_package_verdicts at hcall
  obtain ⟨p, hp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold nbe.Store.into_verdicts at hp
  cases Result.ok_injective hp
  cases Result.ok_injective hcall
  exact ⟨rfl, IndFailCore.of_packageVerdicts hcore⟩

/-- `parse.Input.return_package_verdicts` full `Rep` restoration from `HolderOK` on `checks`. -/
theorem return_package_verdicts_rep {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {oldVerdicts}
    (hrep : Rep { s with package_verdicts := oldVerdicts } k g ctr)
    (hhold : HolderOK s.t s.env checks.verdict_known checks.native)
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    Rep s' k g ctr := by
  unfold parse.Input.return_package_verdicts at hcall
  obtain ⟨p, hp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold nbe.Store.into_verdicts at hp
  cases Result.ok_injective hp
  cases Result.ok_injective hcall
  obtain ⟨unfailed, modelUnfailed, phys, rows, marks, caches, jobs⟩ := hrep
  have hext := arenasExtend_of_packageVerdicts
    (s := { s with package_verdicts := oldVerdicts }) (pv := (checks.verdict_known, checks.native))
  refine ⟨unfailed, modelUnfailed, ?_, rows.of_arenasExtend hext rows.envRows,
    RepMarks.of_packageVerdicts (s := { s with package_verdicts := oldVerdicts }) marks, ?_, ?_⟩
  · exact ⟨RepPhysFailed.of_packageVerdicts (s := { s with package_verdicts := oldVerdicts }) phys.core,
      phys.partialShape, phys.live⟩
  · refine ⟨caches.cached, hhold, caches.baseHolder, ?_, caches.poolPhys, caches.entry,
      ⟨caches.literals.cached, caches.literals.memo⟩, ?_, caches.constant⟩
    swap
    · exact caches.fingerprints.mono
        ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩
    intro st hst
    rcases caches.pool st hst with good | ⟨tag, gen, live, le, holder, bounds, eligible⟩
    · exact .inl good
    · refine .inr ⟨tag, gen, live, le, holder, bounds, ?_⟩
      intro reader ctx hreader htag
      apply eligible reader ctx _ htag
      cases hreader with
      | captured => exact .captured
      | queued hj => exact .queued hj
  · reframe jobs using [@DenotesRow.mono, @DenotesTerm.mono, @DenotesName.mono] with [hext]

/-! ### §1.5 Body-level `save_decls` chain (`host-interface.md:225`, `env.rs:869-911`)

Parameterizing `save_decls` by a reply oracle `reply : env.Environment → DeclMapReply` obeying
`ArcReplyOK` exercises both the exclusive undo path (`reply.1 = some _`) and the shared-`Arc`
fallback (`reply.1 = none`), whereas the source function only reaches the exclusive branch under
`FunsExternal.lean:343-345`'s proof device (`ok (some a, fun o => o.getD a)`).

A single `reply` function of the environment is faithful to the real run because the entire
`check_block` chain calls `with_saved_decls` (and hence `save_decls`) at most once per call
(`inductive.rs:3783`, on the nested branch only). Each `…Reply` unfolding below is pinned to the
extracted `Kernel.Funs` source at `deviceReply` (catching any transcription drift immediately).
Over the derived host cores for this chain (`Host/Generated/Bodies`), a bridge lemma
showing that each derived core under `CursorContractsOK` agrees with its `…Reply` unfolding at the
cursor's `.exclusive` reply connects these frames directly to the kernel's run. -/

/-- Reply type of the `.exclusive` `Arc::get_mut` site in `env.Environment.save_decls`
(`env.rs:870`, `Funs.lean:74346`). -/
abbrev DeclMapReply :=
  Option (storage.Map U32 (alloc.sync.Arc env.Decl)) ×
    (Option (storage.Map U32 (alloc.sync.Arc env.Decl)) →
      alloc.sync.Arc (storage.Map U32 (alloc.sync.Arc env.Decl)))

/-- Proof-device reply of `FunsExternal.lean:343-345` (`alloc.sync.Arc.get_mut` is defined
unconditionally as `ok (some a, fun o => o.getD a)`): pins every `*Reply` definition to
`Kernel.Funs` with zero hypothesis about `std`. -/
def deviceReply (ev : env.Environment) : DeclMapReply :=
  (some ev.decls, fun o => o.getD ev.decls)

theorem deviceReply_arcReplyOK (ev : env.Environment) : ArcReplyOK ev.decls (deviceReply ev) :=
  ⟨fun _ hx => ⟨(Option.some.inj hx).symm, fun _ => rfl⟩, fun h => nomatch h⟩

/-- Body-level step of `env.Environment.save_decls` (`Funs.lean:74344-74361`) at an arbitrary
`Arc::get_mut` reply. -/
def saveDeclsReply (ev : env.Environment) (reply : DeclMapReply) :
    Result (env.SavedDecls × env.Environment) := do
  let (o, get_mut_back) := reply
  match o with
  | none =>
    let (label, ml) ← env.MapLedger.hold ev.decls_ledger
    let a := get_mut_back none
    let a1 ← lift (alloc.sync.Arc.clone a)
    Result.ok ({ map := some a1, label }, { ev with decls := a, decls_ledger := ml })
  | some decls =>
    let decls1 ←
      storage.Map.begin U32.Insts.CoreHashHash core.cmp.EqU32
        U32.Insts.Leap_kernelStorageStableHash decls
    let i ← lift (Std.Usize.wrapping_add ev.saved_decls_undo 1#usize)
    let a := get_mut_back (some decls1)
    Result.ok ({ map := none, label := ev.decls_ledger.label },
      { ev with decls := a, saved_decls_undo := i })

/-- Extraction pin: `env.Environment.save_decls` factors through `saveDeclsReply` at its
`Arc.get_mut` bind (`Funs.lean:74344-74361`). -/
theorem save_decls_eq_bind_reply (ev : env.Environment) :
    env.Environment.save_decls ev =
      (alloc.sync.Arc.get_mut alloc.alloc.Global ev.decls) >>= saveDeclsReply ev := by
  sorry

/-- Dual-path save mode established by `saveDeclsReply` (`env.rs:869-878`) from an entry state
with `s.env.decls_ledger.holders.val = []`:
either the exclusive undo path (`saved.map = none`, `saved_decls_undo` incremented, no ledger
holders) or the shared-`Arc` fallback (`saved.map = some s.env.decls`, `saved_decls_undo`
unchanged, one `decls_ledger` holder at `saved.label`). -/
def SavedDeclsMode (s : parse.Input) (saved : env.SavedDecls) (ev : env.Environment) : Prop :=
  saved.label = s.env.decls_ledger.label ∧
  match saved.map with
  | none =>
      ev.saved_decls_undo.val = s.env.saved_decls_undo.val + 1 ∧
      ev.decls_ledger.holders.val = []
  | some map =>
      ev.saved_decls_undo = s.env.saved_decls_undo ∧
      map = s.env.decls ∧
      ev.decls_ledger.holders.val = [(saved.label, 1#usize)]

/-- Journal invariant while `with_saved_decls` is active:
on the exclusive path, one inner undo frame (`mapSnap s.env.decls`) sits atop the outer frames of
`ev.decls`; on the shared-`Arc` path, `ev` keeps ordinary `EnvJournaled` over the outer frames. -/
def EnvJournaledDuringSave (s : parse.Input) (saved : env.SavedDecls) (g : RepGhost)
    (ev : env.Environment) : Prop :=
  let snaps := g.marks.reverse.map (·.e0)
  match saved.map with
  | none =>
      Journaled ev.decls (snaps.map (fun e => mapSnap e.decls) ++ [mapSnap s.env.decls]) ∧
      (∀ e ∈ snaps, e.decls.flat = ev.decls.flat) ∧
      s.env.decls.flat = ev.decls.flat ∧
      Journaled ev.name_map (snaps.map fun e => mapSnap e.name_map) ∧
      (∀ e ∈ snaps, e.name_map.flat = ev.name_map.flat) ∧
      Journaled ev.name_intern (snaps.map fun e => mapSnap e.name_intern) ∧
      (∀ e ∈ snaps, e.name_intern.flat = ev.name_intern.flat) ∧
      (snaps ++ [ev]).Pairwise NamesPrefix
  | some _ =>
      EnvJournaled ev snaps

/-- Outer transaction, dependency-memo, reader-index, view, job, and save-state fields that the
callback inside `with_saved_decls` leaves untouched. -/
def OuterMarksUntouched (s₁ s₂ : parse.Input) : Prop :=
  s₂.transaction = s₁.transaction ∧
  s₂.dependencies = s₁.dependencies ∧
  s₂.dependency_undo = s₁.dependency_undo ∧
  s₂.views = s₁.views ∧
  s₂.names = s₁.names ∧
  s₂.levels = s₁.levels ∧
  s₂.exprs = s₁.exprs ∧
  s₂.base_verdicts = s₁.base_verdicts ∧
  s₂.jobs = s₁.jobs ∧
  s₂.recording_deps = s₁.recording_deps ∧
  s₂.root = s₁.root ∧
  s₂.threads = s₁.threads ∧
  s₂.env.written = s₁.env.written ∧
  s₂.env.saved_decls_undo = s₁.env.saved_decls_undo ∧
  s₂.env.decls_ledger.holders = s₁.env.decls_ledger.holders ∧
  s₂.env.names_ledger.holders = s₁.env.names_ledger.holders

/-- Non-spelling half of `CachedContextOK` (independent of `env` since `live = false`): holds from
`CachedContextOK` and from `ContextBuilt`, is preserved by every `refresh_context`, and suffices
for the post-restore `refresh_context _ false` of `with_saved_decls` to restore `CachedContextOK`. -/
def ContextWellFormed (inp : parse.Input) : Prop :=
  (∀ ev, KnownResolutions ev inp.context inp.context.known) ∧
  inp.context.live = false ∧
  inp.context.generation.val ≤ inp.generations.val

theorem ContextWellFormed.of_cached {inp : parse.Input} (hc : CachedContextOK inp) :
    ContextWellFormed inp := by
  obtain ⟨hkr, hlive, hgen, -⟩ := hc
  refine ⟨fun ev => ?_, hlive, hgen⟩
  intro i text o ht ho
  have h1 := hkr i text o ht ho
  have hres : synthetic.resolve ev inp.context text = synthetic.resolve inp.env inp.context text := by
    unfold synthetic.resolve
    simp only [hlive, Bool.false_eq_true, ↓reduceIte]
  exact hres.trans h1

theorem ContextWellFormed.of_built {inp : parse.Input} (hb : ContextBuilt inp) :
    ContextWellFormed inp := by
  obtain ⟨hnew, hgen⟩ := hb
  refine ⟨fun _ => knownResolutions_of_context_new hnew, ?_, hgen⟩
  unfold synthetic.Context.new at hnew
  obtain ⟨_, _, hnew⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hnew
  exact (congrArg synthetic.Context.live (Result.ok_injective hnew)).symm

/-- Active local-save predicate passed into the callback by `withSavedDeclsReply` (covering both
the exclusive undo path and the shared-`Arc` path). -/
def SavedDeclsActive (s : parse.Input) (saved : env.SavedDecls) (s₁ : parse.Input) : Prop :=
  s₁.transaction_failed = true ∧
  SavedDeclsMode s saved s₁.env ∧
  s₁.t = s.t ∧
  s₁.env.names = s.env.names ∧
  s₁.env.name_keys = s.env.name_keys ∧
  OuterMarksUntouched { s with env := s₁.env, transaction_failed := true } s₁

/-- Physical failed-state core while `with_saved_decls` holds a save (`Unleased` replaced by
`SavedDeclsMode` plus zero arena leases; preserves `compactNone` and `depsTail` for post-save
`RepPhysFailed` reconstruction). -/
structure RepPhysFailedDuringSave (s : parse.Input) (saved : env.SavedDecls)
    (s₂ : parse.Input) (rows₂ : U32 → Option env.Decl) : Prop where
  envRows : EnvRows s₂.env rows₂
  keys : NameKeysOK s₂.env
  terms : TermsPhysOK s₂.t
  termNames : TermNamesIn s₂.t s₂.env.names
  envNames : EnvNamesIn rows₂ (arenaLen s₂.env.names)
  envHandles : EnvHandlesIn s₂.t rows₂
  quotValid : QuotKindValid rows₂
  unpacked : InputUnpacked s₂
  freshBase : s₂.t.scope.hints.packed = none ∧ s₂.t.scope.base_len = 0#usize
  compactNone : s₂.env.compact_name_intern = none
  depsTail : MemoTailClear s₂.dependencies
  saveMode : SavedDeclsMode s saved s₂.env
  namesUnleased : s₂.env.names_ledger.holders.val = [] ∧
    s₂.env.names.leases = 0#usize ∧ s₂.env.name_keys.leases = 0#usize
  termsUnleased :
    s₂.t.scope.packed.leases = 0#usize ∧
    s₂.t.scope.extra.leases = 0#usize ∧
    s₂.t.scope.level_args.leases = 0#usize ∧
    s₂.t.scope.wide_masks.leases = 0#usize ∧
    s₂.t.scope.nats.leases = 0#usize ∧
    s₂.t.scope.strs.leases = 0#usize ∧
    s₂.t.scope.free_bounds.leases = 0#usize ∧
    s₂.t.scope.hints.heads.leases = 0#usize ∧
    s₂.t.scope.hints.previous.leases = 0#usize ∧
    s₂.t.u.levels.leases = 0#usize ∧
    s₂.t.u.map.leases = 0#usize

theorem RepPhysFailedDuringSave.termsOnly {s s₂ : parse.Input} {saved : env.SavedDecls}
    {rows₂ : U32 → Option env.Decl} (h : RepPhysFailedDuringSave s saved s₂ rows₂) :
    TermsOnlyPhys s₂ where
  terms := h.terms
  termNames := h.termNames
  freshBase := h.freshBase
  termsUnleased := h.termsUnleased
  termsUnpacked := ⟨h.unpacked.1, h.unpacked.2.1, h.unpacked.2.2.1, h.unpacked.2.2.2.1,
    h.unpacked.2.2.2.2.1, h.unpacked.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.1,
    h.unpacked.2.2.2.2.2.2.2.1, h.unpacked.2.2.2.2.2.2.2.2.1⟩

/-- Failed core preserved by the callback inside `with_saved_decls` on `Err`, ready for
`env.Environment.discard_decls`. -/
def IndFailCoreDuringSave (s₀ s : parse.Input) (saved : env.SavedDecls)
    (k : Model.K) (g : RepGhost) (ctr : Nat) (s₁ s₂ : parse.Input) : Prop :=
  ArenasExtend s₀ s₂ ∧
  ArenasExtend s₁ s₂ ∧
  OuterMarksUntouched s₁ s₂ ∧
  ∃ rows₂,
    RepPhysFailedDuringSave s saved s₂ rows₂ ∧
    RepRowsForward s₂ k { g with rows := rows₂ } ∧
    EnvJournaledDuringSave s saved g s₂.env ∧
    RepCachesFailed s₂

/-- Body-level leaf spec for `saveDeclsReply` under `ArcReplyOK` with explicit entry preconditions
(`s.env.decls_ledger.holders.val = []` and `s.env.saved_decls_undo = 0#usize`, both from
`Unleased`): establishes `SavedDeclsMode` and `EnvJournaledDuringSave` on both the exclusive
(`reply.1 = some _`) and shared-`Arc` (`reply.1 = none`) branches. -/
theorem save_decls_reply_spec {s : parse.Input} {g : RepGhost} {reply : DeclMapReply}
    {saved : env.SavedDecls} {ev' : env.Environment}
    (hhold : s.env.decls_ledger.holders.val = [])
    (hundo : s.env.saved_decls_undo = 0#usize)
    (hrows : EnvRows s.env g.rows)
    (hjour : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hreply : ArcReplyOK s.env.decls reply)
    (hcall : saveDeclsReply s.env reply = .ok (saved, ev')) :
    SavedDeclsMode s saved ev' ∧
    EnvJournaledDuringSave s saved g ev' ∧
    EnvRows ev' g.rows ∧
    ev'.names = s.env.names ∧ ev'.name_keys = s.env.name_keys ∧
    ev'.written = s.env.written ∧ ev'.names_ledger = s.env.names_ledger ∧
    ev'.compact_name_intern = s.env.compact_name_intern := by
  sorry

/-- Pure source lemma for `env.Environment.restore_decls` (`Funs.lean:74262-74292`, no
`Arc.get_mut` site): handles both `saved.map = none` (`Map.rollback`) and `saved.map = some map`
(`MapLedger.release` + swap back), restoring `EnvRows e' g.rows`, `EnvJournaled` (using the
original `hjour0` on the shared-`Arc` swap-back branch), and empty `decls_ledger.holders` /
`saved_decls_undo`. -/
theorem restore_decls_ok {s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {g : RepGhost} {rows₂ : U32 → Option env.Decl} {e' : env.Environment}
    (hhold : s.env.decls_ledger.holders.val = [])
    (hrows0 : EnvRows s.env g.rows)
    (hjour0 : EnvJournaled s.env (g.marks.reverse.map (·.e0)))
    (hact : SavedDeclsActive s saved s₁)
    (hp₂ : RepPhysFailedDuringSave s saved s₂ rows₂)
    (hjour₂ : EnvJournaledDuringSave s saved g s₂.env)
    (hcall : env.Environment.restore_decls s₂.env saved = .ok e') :
    EnvRows e' g.rows ∧
    EnvJournaled e' (g.marks.reverse.map (·.e0)) ∧
    e'.saved_decls_undo = s.env.saved_decls_undo ∧
    e'.decls_ledger.holders.val = [] ∧
    e'.names = s₂.env.names ∧ e'.name_keys = s₂.env.name_keys ∧
    e'.written = s₂.env.written ∧ e'.names_ledger = s₂.env.names_ledger ∧
    e'.compact_name_intern = s₂.env.compact_name_intern := by
  sorry

/-- Pure source lemma for `env.Environment.discard_decls` (`Funs.lean:74150-74171`, no
`Arc.get_mut` site): handles both `saved.map = none` (`Map.commit`) and `saved.map = some map`
(`drop` + `MapLedger.release`), restoring `EnvJournaled` and empty `decls_ledger.holders` /
`saved_decls_undo` while keeping `rows₂` (including `RepRowsForward`). -/
theorem discard_decls_err {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {e' : env.Environment}
    (hhold : s.env.decls_ledger.holders.val = [])
    (hcore0 : IndFailCore s₀ k g ctr s)
    (hact : SavedDeclsActive s saved s₁)
    (hcore₂ : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂)
    (hcall : env.Environment.discard_decls s₂.env saved = .ok e') :
    IndFailCore s₀ k g ctr { s₂ with env := e', transaction_failed := s.transaction_failed } := by
  sorry

/-- Body-level monadic unfolding of `parse.Input.with_saved_decls` at a single `Arc::get_mut` reply
(`Funs.lean:122418-122440`). -/
def withSavedDeclsReply {α : Type} (reply : DeclMapReply)
    (f : parse.Input → Result ((core.result.Result α (error_ast.Error error.Diagnostic)) ×
      parse.Input))
    (s : parse.Input) :
    Result ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input) := do
  let (saved, e) ← saveDeclsReply s.env reply
  let (r, s1) ← f { s with env := e, transaction_failed := true }
  let s1 := { s1 with transaction_failed := s.transaction_failed }
  match r with
  | .Ok _ =>
    let e1 ← env.Environment.restore_decls s1.env saved
    let s2 ← parse.views.Input.refresh_context { s1 with env := e1 } false
    Result.ok (r, s2)
  | .Err _ =>
    let e1 ← env.Environment.discard_decls s1.env saved
    Result.ok (r, { s1 with env := e1 })

/-- Extraction pin: at `deviceReply`, `withSavedDeclsReply` equals `parse.Input.with_saved_decls`
(`Funs.lean:122418-122440`). -/
theorem with_saved_decls_eq_deviceReply {α F : Type}
    (inst : core.ops.function.FnOnce F parse.Input
      ((core.result.Result α (error_ast.Error error.Diagnostic)) × parse.Input))
    (s : parse.Input) (f : F) :
    withSavedDeclsReply (deviceReply s.env) (inst.call_once f) s =
      parse.Input.with_saved_decls inst s f := by
  sorry

/-- Body-level `with_saved_decls` on `.Err err` (both `Arc::get_mut` branches under `ArcReplyOK`):
`discard_decls` releases the local save and folds any inner undo frame into the enclosing
transaction journal, preserving `IndFailCore`. -/
theorem with_saved_decls_reply_err {α : Type} {reply : DeclMapReply}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {err : error_ast.Error error.Diagnostic}
    {f : parse.Input → Result ((core.result.Result α (error_ast.Error error.Diagnostic)) ×
      parse.Input)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hreply : ArcReplyOK s.env.decls reply)
    (hf : ∀ saved s₁, SavedDeclsActive s saved s₁ →
      ∀ s₂, f s₁ = .ok (.Err err, s₂) →
        IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂)
    (hcall : withSavedDeclsReply reply f s = .ok (.Err err, s')) :
    IndFailCore s₀ k g ctr s' := by
  sorry

/-- Body-level monadic unfolding of the monomorphized
`parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1`
(`Funs.lean:74366-74388`) at a single `Arc::get_mut` reply. -/
def withSavedDeclsGenAuxReply (reply : DeclMapReply) (s : parse.Input)
    (cap : inductive.generate_nested.closure_1) :
    Result ((core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)) × parse.Input × inductive.generate_nested.closure_1) := do
  let (checks, nested, inds, ctors, auxrecnames, recmap) := cap
  let (saved, e) ← saveDeclsReply s.env reply
  let (r, s1, checks1) ←
    inductive.generate_auxiliary { s with env := e, transaction_failed := true } checks nested
      inds ctors (alloc.vec.Vec.deref auxrecnames) (alloc.vec.Vec.deref recmap)
  let s1 := { s1 with transaction_failed := s.transaction_failed }
  match r with
  | .Ok _ =>
    let e1 ← env.Environment.restore_decls s1.env saved
    let s2 ← parse.views.Input.refresh_context { s1 with env := e1 } false
    Result.ok (r, s2, (checks1, nested, inds, ctors, auxrecnames, recmap))
  | .Err _ =>
    let e1 ← env.Environment.discard_decls s1.env saved
    Result.ok (r, { s1 with env := e1 }, (checks1, nested, inds, ctors, auxrecnames, recmap))

/-- Extraction pin: at `deviceReply`, `withSavedDeclsGenAuxReply` equals the extracted
monomorphized `with_saved_decls0Tuple...` (`Funs.lean:74366-74388`). -/
theorem with_saved_decls_gen_aux_eq_deviceReply
    (s : parse.Input) (cap : inductive.generate_nested.closure_1) :
    withSavedDeclsGenAuxReply (deviceReply s.env) s cap =
      parse.Input.with_saved_decls0TupleBoolBoolU32VecU32VecDeclgenerate_nestedclosure_1 s cap := by
  sorry

/-- Body-level spec for `withSavedDeclsGenAuxReply` (chaining `save_decls_reply_spec`,
`generate_auxiliary_sim`, and `restore_decls_ok` / `discard_decls_err`) across both
`Arc::get_mut` branches. -/
theorem with_saved_decls_gen_aux_reply_frame {s₀ s s' : parse.Input} {reply : DeclMapReply}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks checks' : nbe.Store} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    {cap' : inductive.generate_nested.closure_1}
    (hcore : IndFailCore s₀ k g ctr s)
    (hp : RepPhysFailed s g.rows) (hm : RepMarks s k g ctr)
    (hc : Layered.Check.CachedContextOK s)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hnst : NestedWF nst s) (hwf : BlockInputsWF s inds.val ctors.val)
    (haux : ∀ n ∈ auxrecnames.val, n.val < arenaLen s.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ nst.inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ nst.ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ auxrecnames.val, FreshOfAccepted k s n))
    (hreply : ArcReplyOK s.env.decls reply)
    (hcall : withSavedDeclsGenAuxReply reply s (checks, nst, inds, ctors, auxrecnames, recmap) =
      .ok (r, s', cap')) :
    cap'.1 = checks' →
    ArenasExtend s s' ∧
    IndFailCore s₀ k g ctr s' ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ rec refl res idx rest, r = .Ok (rec, refl, res, idx, rest) →
      RepPhysFailed s' g.rows ∧ RepMarks s' k g ctr ∧ Layered.Check.CachedContextOK s' ∧
      res.val < arenaLen s'.t.u.levels ∧
      (∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) ∧
      (∀ d ∈ rest.val, DeclHandlesIn s'.t d ∧ DeclNamesIn (arenaLen s'.env.names) d)) := by
  sorry

/-! ### §2.2 S0–S5: Front checks, formers, constructors, and elimination -/

/-- S0 closedness check (`inductive.check_block_closed`, `.Generated`): read-only, establishes
closedness of all submitted former and constructor types. -/
theorem check_block_closed_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hcall : inductive.check_block_closed s inds ctors .Generated = .ok (.Ok ())) :
    (∀ ind ∈ inds.val, TermClosed s.t ind.d.ty) ∧
    (∀ ct ∈ ctors.val, TermClosed s.t ct.d.ty) := by
  sorry

/-! ### S0 literal check keeps the input up to its string-package flag

`check_block_literals` runs `check_string_literals` over the formers' and constructors' types and the
recursors' rules; each of those returns its input with only `string_package` possibly flipped
(`string_literal_support_sp`). `SPKept` is `SPOnly` in the argument order of the `Kept` frame, so these
proofs transpose the `*_kept` loop inductions of `Layered.Session.BlockSteps`. -/

/-- `b` differs from `a` only in its string-package flag. Definitionally `SPOnly b a`. -/
def SPKept (a b : parse.Input) : Prop := SPOnly b a

theorem SPKept.refl (a : parse.Input) : SPKept a a := SPOnly.refl a

theorem SPKept.trans {a b c : parse.Input} (h₁ : SPKept a b) (h₂ : SPKept b c) : SPKept a c :=
  SPOnly.trans h₂ h₁

theorem string_literal_support_spk {self self' : parse.Input}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.string_literal_support self = Result.ok (r, self')) : SPKept self self' :=
  string_literal_support_sp h

theorem check_string_literals_loop_spk (i : parse.Input) :
    ∀ (ret : alloc.vec.Vec U32)
      (seen : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global) s,
      parse.Input.check_string_literals_loop ret i seen = Result.ok s → SPKept i (litOut s) := by
  partial_induct parse.Input.check_string_literals_loop
  intro loop ih ret seen s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; first | exact SPKept.refl _ | exact string_literal_support_spk ‹_›)
    | exact ih _ _ _ h

theorem check_string_literals_spk {self self' : parse.Input} {root : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : parse.Input.check_string_literals self root = Result.ok (r, self')) : SPKept self self' := by
  unfold parse.Input.check_string_literals at h
  split at h
  · cases Result.ok_injective h; exact SPKept.refl _
  · obtain ⟨_, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
    obtain ⟨_, -, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    obtain ⟨s, hs, h3⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h2
    have hf := check_string_literals_loop_spk _ _ _ s hs
    cases s with
    | inl i => cases Result.ok_injective h3; exact hf
    | inr p => cases Result.ok_injective h3; exact hf

theorem check_block_literals_loop0_spk :
    ∀ iter (input : parse.Input) s, inductive.check_block_literals_loop0 iter input = Result.ok s →
      SPKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop0
  intro loop ih iter input s h
  obtain ⟨⟨o, iter1⟩, -, h1⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h
  try simp only [Aeneas.Std.uncurry_apply_pair] at h1
  cases o with
  | none => cases Result.ok_injective h1; exact SPKept.refl _
  | some d =>
    simp only at h1
    obtain ⟨⟨r, input1⟩, hcs, h2⟩ := Leap.Refinement.Fixpoint.bind_eq_ok h1
    try simp only [Aeneas.Std.uncurry_apply_pair] at h2
    have hf := check_string_literals_spk hcs
    cases r with
    | Ok _ => exact hf.trans (ih iter1 input1 s h2)
    | Err _ => cases Result.ok_injective h2; exact hf

theorem check_block_literals_rules_spk (recs : alloc.vec.Vec inductive.Rec) (n : U32)
    (ps : alloc.vec.Vec U32) (ty : U32) (i i1 i2 i3 : Usize) (rules : alloc.vec.Vec env.Rule)
    (b : Bool) (i4 : U32) (u pa : Bool) (id : Option (alloc.sync.Arc env.Identity))
    (all : alloc.vec.Vec U32) (iter1 : core.slice.iter.Iter inductive.Rec) :
    ∀ iter2 (input : parse.Input) s,
      inductive.check_block_literals_loop1_loop0 iter2 input recs n ps ty i i1 i2 i3 rules b i4 u pa id all iter1
        = Result.ok s → SPKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1_loop0
  intro loop ih iter2 input s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact SPKept.refl _)
    | exact (check_string_literals_spk ‹_›).trans (ih _ _ _ h)
    | (cases Result.ok_injective h; exact check_string_literals_spk ‹_›)

theorem check_block_literals_loop1_spk :
    ∀ iter (input : parse.Input) recs s,
      inductive.check_block_literals_loop1 iter input recs = Result.ok s →
      SPKept input (litOut s) := by
  partial_induct inductive.check_block_literals_loop1
  intro loop ih iter input recs s h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact SPKept.refl _)
    | (cases Result.ok_injective h; exact check_string_literals_spk ‹_›)
    | exact (check_string_literals_spk ‹_›).trans (ih _ _ _ _ h)
    | (cases Result.ok_injective h; exact (check_string_literals_spk ‹_›).trans
        (check_block_literals_rules_spk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›))
    | exact (check_string_literals_spk ‹_›).trans
        ((check_block_literals_rules_spk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹_›).trans
          (ih _ _ _ _ h))

theorem check_block_literals_spk {input input' : parse.Input} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {recursors : inductive.BlockRecords}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : inductive.check_block_literals input inds ctors recursors = Result.ok (r, input')) :
    SPKept input input' := by
  unfold inductive.check_block_literals at h
  unwind h
  all_goals first
    | (cases Result.ok_injective h; exact check_block_literals_loop0_spk _ _ _ ‹_›)
    | (cases Result.ok_injective h; exact (check_block_literals_loop0_spk _ _ _ ‹_›).trans
        (check_block_literals_loop1_spk _ _ _ _ ‹_›))

/-- `RepPhysFailed` reads no field but the projections of `t`, `env` and `dependencies`, so flipping
`string_package` keeps it. -/
theorem RepPhysFailed.of_stringPackage {s : parse.Input} {rows : U32 → Option env.Decl} {b : Bool}
    (h : RepPhysFailed s rows) : RepPhysFailed { s with string_package := b } rows :=
  ⟨h.envRows, h.keys, h.terms, h.termNames, h.envNames, h.envHandles, h.quotValid, h.unpacked,
   h.freshBase, h.compactNone, h.unleased, h.depsTail⟩

/-- S0 literal check (`inductive.check_block_literals`, `.Generated`): mutates only
`s.string_package` (leaving `t`, `env`, `marks`, `checks`, and `jobs` unchanged). -/
theorem check_block_literals_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hcall : inductive.check_block_literals s inds ctors .Generated = .ok (r, s')) :
    s' = { s with string_package := s'.string_package } ∧ RepPhysFailed s' rows := by
  obtain ⟨sp, rfl⟩ := check_block_literals_spk hcall
  exact ⟨rfl, RepPhysFailed.of_stringPackage hp⟩

/-- S2 former telescope (`inductive.type_former_telescope`): opens a former into parameter and
index locals via `Checker::whnf` + `unannotated` (`FormerOpensT`, §2.7), preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem type_former_telescope_frame {ck ck' : check.Checker}
    {ty : U32} {np : Usize} {first : Bool} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (Usize × U32 × U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.type_former_telescope ck ty np first params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ p ∈ params'.val, p.val < termLen ck'.en.t.scope) := by
  sorry

/-- S2 type formers (`inductive.check_type_formers`): infers every former type, checks shared
parameter domains across mutual members, returns `(resultLevel, indexLevels)`, and preserves
`EnginePhysOK` and `TermsPrefix`. -/
theorem check_type_formers_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {np : Usize} {params params' : alloc.vec.Vec U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.check_type_formers ck inds np params = .ok (r, ck', params')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    (∀ p ∈ params'.val, p.val < termLen ck'.en.t.scope) ∧
    (∀ res idxs, r = .Ok (res, idxs) →
      res.val < arenaLen ck'.en.t.u.levels ∧
      idxs.val.length = inds.val.length ∧
      ∀ l ∈ idxs.val, l.val < arenaLen ck'.en.t.u.levels) := by
  sorry

/-- S2 constructor parameter domain comparison (`inductive.check_ctor_param_domains`). -/
theorem check_ctor_param_domains_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {params : Slice U32} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.check_ctor_param_domains ck ctors params np = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S3 temporary former installation (`inductive.declare_checked_inductives`): installs each former
as `Kind.Inductive` with no constructor or recursor rows yet, preserving `RepPhysFailed` and
`ArenasExtend` over an extended row map `rows'`. -/
theorem declare_checked_inductives_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {names : Slice U32}
    {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hnames : ∀ n ∈ names.val, n.val < arenaLen s.env.names)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.declare_checked_inductives s inds ctors names recursive result indexLevels =
      .ok (r, s')) :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ inds.val.map (·.d.«name») → rows' n = some d) := by
  sorry

/-- S4 gadget stripping (`inductive.unannotated`): strips unary/binary gadgets only on application
nodes (leaving `.pi`/`.sort`/`.free`/`.bound` terms unchanged, §2.7), preserving `EnginePhysOK`. -/
theorem unannotated_phys_frame {ck ck' : check.Checker} {ty ty' : U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.unannotated ck ty = .ok (ty', ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ty'.val < termLen ck'.en.t.scope := by
  sorry

/-- S4 source-level head exposure (`inductive.expose_head`): β/ζ/δ source steps only (refusing
unsafe/partial definitions and level-count mismatches, `ExposeStepT`), preserving `EnginePhysOK`. -/
theorem expose_head_phys_frame {ck ck' : check.Checker} {e : U32} {res : Option U32}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hcall : inductive.expose_head ck e = .ok (res, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ e', res = some e' → e'.val < termLen ck'.en.t.scope := by
  sorry

/-- S4 strict positivity walk (`inductive.positive`): establishes `FieldWalkAtT` and classifies
each constructor field as ordinary or recursive with its exit locals, preserving `EnginePhysOK`. -/
theorem positive_phys_frame {ck ck' : check.Checker} {e : U32}
    {inds : Slice inductive.Ind} {params levels earlier : Slice U32}
    {xs : alloc.vec.Vec U32} {arg : U32 × Usize}
    {r : core.result.Result (Option (U32 × alloc.vec.Vec U32)) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (he : e.val < termLen ck.en.t.scope)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hear : ∀ x ∈ earlier.val, x.val < termLen ck.en.t.scope)
    (hxs : ∀ x ∈ xs.val, x.val < termLen ck.en.t.scope)
    (hcall : inductive.positive ck e inds params levels earlier xs arg = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S4.4a `check_ctor`: validates a single constructor (universe sort, parameter domains,
`positive` field shapes, and return head), preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem check_ctor_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (Option (U32 × Usize)))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hc : CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.check_ctor ck c inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ refl shapes, r = .Ok (refl, shapes) →
      ∀ o ∈ shapes.val, ∀ e n, o = some (e, n) → e.val < termLen ck'.en.t.scope := by
  sorry

/-- S4 constructor checking (`inductive.check_ctors`): iterates `check_ctor_phys_frame` across
all constructors under `fields` (`Fields.Positive` or `Fields.Restored`), returning
`(reflexive, shapes)` and preserving `EnginePhysOK`. -/
theorem check_ctors_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor} {inds : Slice inductive.Ind}
    {params levels names : Slice U32} {result : U32} {fields : inductive.Fields}
    {r : core.result.Result (Bool × alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize))))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.check_ctors ck ctors inds params levels result names fields = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ refl shapes, r = .Ok (refl, shapes) →
      ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck'.en.t.scope := by
  sorry

/-- S5 elimination check (`inductive.eliminates_only_into_prop`): determines `onlyProp` (subsingleton
elimination) while preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem eliminates_only_into_prop_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {params : Slice U32} {result : U32}
    {r : core.result.Result Bool (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hres : result.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.eliminates_only_into_prop ck inds ctors params result = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-! ### §2.2 S6: Recursor generation and computation rules -/

/-- S6.1 `binder_locals`: opens the first former's `n` parameters into the fresh generator local
context (`genP` in `GenSortOfT`, §2.7), preserving `EnginePhysOK`. -/
theorem binder_locals_phys_frame {ck ck' : check.Checker} {ty : U32} {n : Usize}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en) (hty : ty.val < termLen ck.en.t.scope)
    (hcall : inductive.binder_locals ck ty n = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ps, r = .Ok ps → ps.val.length = n.val ∧ ∀ p ∈ ps.val, p.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.2a `motive_info`: instantiates one former's parameters and opens its index locals,
building `constant(ind.d.name, levels)` (`inductive.rs:1742`), preserving `EnginePhysOK` and
yielding `InfoHandlesIn` on `.Ok`. -/
theorem motive_info_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {ind : inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result inductive.Info (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hind : IndHandlesIn ck.en.t ind ∧ ind.d.«name».val < arenaLen ck.en.env.names)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.motive_info ck ind params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ info, r = .Ok info → InfoHandlesIn ck'.en.t info := by
  sorry

/-- S6.2 `motive_infos`: iterates `motive_info_phys_frame` across every former in `inds`. -/
theorem motive_infos_phys_frame {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {params levels : Slice U32} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec inductive.Info) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind ∧ ind.d.«name».val < arenaLen ck.en.env.names)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.motive_infos ck inds params levels elim = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ infos, r = .Ok infos →
      infos.val.length = inds.val.length ∧ ∀ info ∈ infos.val, InfoHandlesIn ck'.en.t info := by
  sorry

/-- S6.3a `ctor_fields`: opens one constructor's non-parameter field telescope in `ck`,
preserving `EnginePhysOK` and `TermsPrefix`. -/
theorem ctor_fields_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {params : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × U32) (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en) (hc : CtorHandlesIn ck.en.t c)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hcall : inductive.ctor_fields ck c params = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ fs ret, r = .Ok (fs, ret) →
      (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧ ret.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.3b `minor_premise`: chains `ctor_fields_phys_frame`, `constant(c.d.name, levels)`
(`inductive.rs:1789`), and `ck.telescope(shape, ...)` (`:1801`) for one constructor, preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem minor_premise_phys_frame {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {c : inductive.Ctor} {shapes : Slice (Option (U32 × Usize))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result (U32 × alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hc : CtorHandlesIn ck.en.t c ∧ c.d.«name».val < arenaLen ck.en.env.names)
    (hsh : ∀ o ∈ shapes.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (hcall : inductive.minor_premise ck c shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ m fs recArgs, r = .Ok (m, fs, recArgs) →
      m.val < termLen ck'.en.t.scope ∧
      (∀ f ∈ fs.val, f.val < termLen ck'.en.t.scope) ∧
      ∀ entry ∈ recArgs.val, entry.1.val < termLen ck'.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck'.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck'.en.t.scope) := by
  sorry

/-- S6.3 `minor_premises`: iterates `minor_premise_phys_frame` across every constructor. -/
theorem minor_premises_phys_frame {ck ck' : check.Checker}
    {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {inds : Slice inductive.Ind} {params levels motives : Slice U32}
    {r : core.result.Result
      (alloc.vec.Vec U32 × alloc.vec.Vec (alloc.vec.Vec U32 ×
        alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)))
      (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c ∧ c.d.«name».val < arenaLen ck.en.env.names)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind)
    (hps : ∀ p ∈ params.val, p.val < termLen ck.en.t.scope)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (hmot : ∀ m ∈ motives.val, m.val < termLen ck.en.t.scope)
    (hcall : inductive.minor_premises ck ctors shapes inds params levels motives = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ ms cargs, r = .Ok (ms, cargs) →
      ms.val.length = ctors.val.length ∧ cargs.val.length = ctors.val.length ∧
      (∀ m ∈ ms.val, m.val < termLen ck'.en.t.scope) ∧
      ∀ ca ∈ cargs.val,
        (∀ f ∈ ca.1.val, f.val < termLen ck'.en.t.scope) ∧
        ∀ entry ∈ ca.2.val, entry.1.val < termLen ck'.en.t.scope ∧
          (∀ x ∈ entry.2.2.1.val, x.val < termLen ck'.en.t.scope) ∧
          (∀ x ∈ entry.2.2.2.val, x.val < termLen ck'.en.t.scope) := by
  sorry

/-- S6.4 `Recursors.rule`: constructs one computation rule
`λ params motives minors fields, minor fields ihs` with `rule.ctor = ctor`,
`rule.nfields = fields.length`, and in-range `rule.rhs`, preserving `EnginePhysOK`. -/
theorem recursors_rule_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {ctor minor : U32} {fields : Slice U32}
    {recursive : Slice (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32)}
    {rl : env.Rule} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hrecs : RecursorsWF ck.en.t (arenaLen ck.en.env.names) recs)
    (hmin : minor.val < termLen ck.en.t.scope)
    (hfs : ∀ f ∈ fields.val, f.val < termLen ck.en.t.scope)
    (hrec : ∀ entry ∈ recursive.val,
      entry.1.val < termLen ck.en.t.scope ∧
      (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
      (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope))
    (hcall : inductive.Recursors.rule recs ck ctor fields recursive minor = .ok (rl, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    rl.ctor = ctor ∧ rl.nfields.val = fields.val.length ∧
    rl.rhs.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.4b `Recursors.rules`: iterates `recursors_rule_spec` across all constructors of one
former, preserving `EnginePhysOK` and `TermsPrefix` and producing in-range `env.Rule` RHS handles. -/
theorem recursors_rules_spec {rows : U32 → Option env.Decl} {recs : inductive.Recursors}
    {ck ck' : check.Checker} {induct : U32} {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {first : Usize} {rules : alloc.vec.Vec env.Rule}
    (hp : EnginePhysOK rows ck.en)
    (hrecs : RecursorsWF ck.en.t (arenaLen ck.en.env.names) recs)
    (hargs : ∀ ca ∈ ctorArgs.val,
      (∀ f ∈ ca.1.val, f.val < termLen ck.en.t.scope) ∧
      (∀ entry ∈ ca.2.val, entry.1.val < termLen ck.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope)))
    (hcall : inductive.Recursors.rules recs ck induct ctors ctorArgs first = .ok (rules, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ rl ∈ rules.val, rl.rhs.val < termLen ck'.en.t.scope := by
  sorry

/-- S6.5 `Recursors.declarations`: chains `recursors_rules_spec` with motive/minor/major binders
to emit one `Kind.Recursor` `env.Decl` per former, preserving `EnginePhysOK`. -/
theorem recursors_declarations_spec {recs : inductive.Recursors} {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {infos : Slice inductive.Info}
    {ctors : Slice inductive.Ctor}
    {ctorArgs : Slice (alloc.vec.Vec U32 ×
      alloc.vec.Vec (U32 × Usize × alloc.vec.Vec U32 × alloc.vec.Vec U32))}
    {decls : alloc.vec.Vec env.Decl} {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hrecs : RecursorsWF ck.en.t (arenaLen ck.en.env.names) recs)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind ∧ IndNamesIn (arenaLen ck.en.env.names) ind)
    (hinfos : ∀ info ∈ infos.val, InfoHandlesIn ck.en.t info)
    (hctors : ∀ c ∈ ctors.val, CtorNamesIn (arenaLen ck.en.env.names) c)
    (hargs : ∀ ca ∈ ctorArgs.val,
      (∀ f ∈ ca.1.val, f.val < termLen ck.en.t.scope) ∧
      (∀ entry ∈ ca.2.val, entry.1.val < termLen ck.en.t.scope ∧
        (∀ x ∈ entry.2.2.1.val, x.val < termLen ck.en.t.scope) ∧
        (∀ x ∈ entry.2.2.2.val, x.val < termLen ck.en.t.scope)))
    (hcall : inductive.Recursors.declarations recs ck inds infos ctors ctorArgs = .ok (decls, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    decls.val.length = inds.val.length ∧
    ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d ∧ DeclNamesIn (arenaLen ck'.en.env.names) d := by
  sorry

/-- S6.6 `recursor_declarations`: top-level generator assembling `binder_locals`, `motive_infos`,
`minor_premises`, and `Recursors.declarations` (`GenerateViewsT` equality), preserving
`EnginePhysOK`. -/
theorem recursor_declarations_sim {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {shapes : Slice (alloc.vec.Vec (Option (U32 × Usize)))}
    {recnames recps levels : Slice U32} {kFlag : Bool} {elim : U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    {rows : U32 → Option env.Decl}
    (hp : EnginePhysOK rows ck.en)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn ck.en.t ind ∧ IndNamesIn (arenaLen ck.en.env.names) ind)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn ck.en.t c ∧ CtorNamesIn (arenaLen ck.en.env.names) c)
    (hsh : ∀ sh ∈ shapes.val, ∀ o ∈ sh.val, ∀ e n, o = some (e, n) → e.val < termLen ck.en.t.scope)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen ck.en.env.names)
    (hrecp : ∀ p ∈ recps.val, p.val < arenaLen ck.en.env.names)
    (hls : ∀ l ∈ levels.val, l.val < arenaLen ck.en.t.u.levels)
    (helim : elim.val < arenaLen ck.en.t.u.levels)
    (hcall : inductive.recursor_declarations ck inds ctors shapes recnames recps levels kFlag elim =
      .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env ∧
    ∀ decls, r = .Ok decls →
      decls.val.length = inds.val.length ∧
      ∀ d ∈ decls.val, DeclHandlesIn ck'.en.t d ∧ DeclNamesIn (arenaLen ck'.en.env.names) d := by
  sorry

/-- S6.7 `without_rules`: strips `rules` from each recursor declaration without altering `name`,
`params`, `ty`, `unsafe_`, or `partial`. -/
theorem without_rules_spec {recs : Slice env.Decl} {out : alloc.vec.Vec env.Decl}
    (hcall : inductive.without_rules recs = .ok out) :
    out.val.length = recs.val.length ∧
    ∀ (i : Nat) (d d' : env.Decl),
      recs.val[i]? = some d → out.val[i]? = some d' →
      d'.«name» = d.«name» ∧ d'.params = d.params ∧ d'.ty = d.ty ∧
      d'.unsafe_ = d.unsafe_ ∧ d'.«partial» = d.«partial» := by
  sorry

/-- S6.8a `RecursorApp.check_rule`: verifies one computation rule's RHS type preservation in `ck`,
requiring `RecursorAppWF` and in-range `rule.rhs` (`inductive.rs:2078, 2090-2096`), preserving
`EnginePhysOK` and `TermsPrefix`. -/
theorem recursor_app_check_rule_phys_frame {rows : U32 → Option env.Decl}
    {app : inductive.RecursorApp} {ck ck' : check.Checker} {rule : env.Rule}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (happ : RecursorAppWF ck.en.t (arenaLen ck.en.env.names) app)
    (hrhs : rule.rhs.val < termLen ck.en.t.scope ∧ rule.ctor.val < arenaLen ck.en.env.names)
    (hcall : inductive.RecursorApp.check_rule app ck rule = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.8b `recursor_rules_preserve_types`: opens the recursor's parameters/motives/minors and
checks every rule via `recursor_app_check_rule_phys_frame`, requiring both `DeclHandlesIn` and
`DeclNamesIn` (`inductive.rs:2011, 2036, 2093`), preserving `EnginePhysOK`. -/
theorem recursor_rules_preserve_types_phys_frame {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {d : env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : EnginePhysOK rows ck.en)
    (hd : DeclHandlesIn ck.en.t d ∧ DeclNamesIn (arenaLen ck.en.env.names) d)
    (hcall : inductive.recursor_rules_preserve_types ck d = .ok (r, ck')) :
    EnginePhysOK rows ck'.en ∧ TermsPrefix ck.en.t ck'.en.t ∧ ck'.en.env = ck.en.env := by
  sorry

/-- S6.8c `check_recursor_rules`: stages `checks` via `stage_store` (`inductive.rs:1986`) and
runs `recursor_rules_preserve_types_phys_frame` on one recursor, preserving `RepPhysFailed`,
`ArenasExtend`, `StorePhysOK`, and (when `HolderOK` holds on `checks` and `s.base_verdicts`)
`HolderOK` on `checks'`. -/
theorem check_recursor_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {d : env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hd : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_recursor_rules s checks d = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

/-- S6.8 `check_computation_rules`: iterates `check_recursor_rules_phys_frame` across every
recursor in `recs`, preserving `RepPhysFailed`, `ArenasExtend`, `StorePhysOK`, and `HolderOK`. -/
theorem check_computation_rules_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_computation_rules s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

section

open Leap.Refinement.Fixpoint

private theorem replaceDeclsFlat {inp inp' : parse.Input} {d : env.Decl}
    (h : inductive.replace inp d = Result.ok inp') (flat : inp.env.decls.flat = none) :
    inp'.env.decls.flat = none := by
  unfold inductive.replace at h
  simp only [lift, alloc.sync.Arc.new, bind_ok] at h
  obtain ⟨evOut, put, h⟩ := bind_eq_ok h
  cases Result.ok_injective h
  unfold env.Environment.put at put
  split at put
  · obtain ⟨⟨map, back⟩, take, put⟩ := bind_eq_ok put
    obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨map', insert, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    obtain ⟨hm, restored, -⟩ := decls_mut_back take map'
    rw [restored, map_insert_flat insert, hm]
    exact flat
  · obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨⟨map, back⟩, take, put⟩ := bind_eq_ok put
    obtain ⟨_, _, put⟩ := bind_eq_ok put
    obtain ⟨map', insert, put⟩ := bind_eq_ok put
    cases Result.ok_injective put
    obtain ⟨hm, restored, -⟩ := decls_mut_back take map'
    rw [restored, map_insert_flat insert, hm]
    exact flat

/-- A row replacement keeps the term and name arenas and the physical bounds on their uses. -/
private theorem replacePhys {inp inp' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (hp : RepPhysFailed inp rows)
    (hd : DeclHandlesIn inp.t d) (hn : DeclNamesIn (arenaLen inp.env.names) d)
    (hq : ∀ str, d.kind ≠ .Quot str)
    (hrep : inductive.replace inp d = Result.ok inp') :
    RepPhysFailed inp' (Function.update rows d.name (some d)) ∧ inp'.t = inp.t ∧
      inp'.env.names = inp.env.names ∧ inp'.env.name_keys = inp.env.name_keys := by
  obtain ⟨envRows, names, nameMap, nameKeys, intern, terms⟩ := replace_rows hp.envRows hrep
  obtain ⟨holders, ledger, undo, compact⟩ := replace_env_fields hrep
  have deps : inp'.dependencies = inp.dependencies := by
    have h := hrep
    unfold inductive.replace at h
    simp only [lift, alloc.sync.Arc.new, bind_ok] at h
    obtain ⟨_, _, h⟩ := bind_eq_ok h
    cases Result.ok_injective h
    rfl
  refine ⟨⟨envRows, Layered.Session.NameKeysOK.congr_names hp.keys names nameMap nameKeys intern, terms.symm ▸ hp.terms, ?_, ?_, ?_, ?_, ?_,
    terms.symm ▸ hp.freshBase, compact.symm ▸ hp.compactNone, ?_, deps.symm ▸ hp.depsTail⟩, terms, names, nameKeys⟩
  · rw [terms, names]
    exact hp.termNames
  · rw [names]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hn
    · rw [Function.update_of_ne atNew] at hit
      exact hp.envNames n raw hit
  · rw [terms]
    intro n raw hit
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact hd
    · rw [Function.update_of_ne atNew] at hit
      exact hp.envHandles n raw hit
  · intro n raw str hit kind
    by_cases atNew : n = d.name
    · subst n
      rw [Function.update_self] at hit
      cases Option.some.inj hit
      exact (hq str kind).elim
    · rw [Function.update_of_ne atNew] at hit
      exact hp.quotValid n raw str hit kind
  · have unpacked := hp.unpacked
    unfold InputUnpacked at unpacked ⊢
    simp only [terms, names, nameKeys, nameMap, intern]
    obtain ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, n⟩ := unpacked
    exact ⟨a, b, c, d, e, f, g, h, i, j, k, l, m, replaceDeclsFlat hrep n⟩
  · simpa only [Unleased, terms, names, nameKeys, holders, ledger, undo] using hp.unleased

private theorem installRulesLoopFrame :
    ∀ (iter : core.slice.iter.Iter env.Decl) (inp out : parse.Input),
      inductive.install_rules_loop iter inp = Result.ok out →
      ∀ rows, RepPhysFailed inp rows →
      (∀ d ∈ sliceRest iter, DeclHandlesIn inp.t d ∧ DeclNamesIn (arenaLen inp.env.names) d ∧
        ∀ str, d.kind ≠ .Quot str) →
      ∃ rows', ArenasExtend inp out ∧ out.t = inp.t ∧ RepPhysFailed out rows' ∧
        ∀ n d, rows n = some d → n ∉ (sliceRest iter).map (·.name) → rows' n = some d := by
  partial_induct inductive.install_rules_loop
  intro loop ih iter inp out run rows hp hrows
  obtain ⟨⟨o, next⟩, step, run⟩ := bind_eq_ok run
  obtain ⟨head, tail⟩ := slice_next_rest step
  cases o with
  | none =>
    cases Result.ok_injective run
    exact ⟨rows, ArenasExtend.refl inp, rfl, hp, fun _ _ hit _ => hit⟩
  | some d =>
    have remaining : sliceRest iter = d :: sliceRest next := by
      cases hrest : sliceRest iter with
      | nil => simp [hrest] at head
      | cons x xs =>
        rw [hrest] at head tail
        cases Option.some.inj head
        exact congrArg (List.cons d) tail.symm
    obtain ⟨clone, copied, run⟩ := bind_eq_ok run
    have eq := decl_clone_eq copied
    subst clone
    obtain ⟨inp1, replaced, run⟩ := bind_eq_ok run
    obtain ⟨hd, hn, hq⟩ := hrows d (by simp [remaining])
    obtain ⟨hp1, terms1, names1, keys1⟩ := replacePhys hp hd hn hq replaced
    have hx : ArenasExtend inp inp1 := arenasExtend_of_prefix_wf hp hp1
      (terms1.symm ▸ Check.TermsPrefix.refl inp.t) ⟨by rw [names1],
        by rw [keys1]⟩
    obtain ⟨rows', tailExtends, termsOut, physOut, keepsRows⟩ := ih next inp1 out run _ hp1 (by
      intro row mem
      rw [terms1, names1]
      exact hrows row (remaining.symm ▸ List.mem_cons_of_mem _ mem))
    refine ⟨rows', hx.trans tailExtends, termsOut.trans terms1, physOut, fun n raw hit fresh => ?_⟩
    simp only [remaining, List.map_cons, List.mem_cons, not_or] at fresh
    apply keepsRows n raw _ fresh.2
    rw [Function.update_of_ne fresh.1]
    exact hit

/-- S6.9 `install_rules`: replaces rule-free recursor rows by rule-bearing `recs` and resets
`checks` keeping native verdicts, preserving `RepPhysFailed` and `ArenasExtend`.

Route: `replace_rows` in the loop, then the physical and store-reset fields. -/
theorem install_rules_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl} {recs : Slice env.Decl}
    (hp : RepPhysFailed s rows) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d ∧
      ∀ str, d.kind ≠ .Quot str)
    (hcall : inductive.install_rules s checks recs = .ok (s', checks')) :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ recs.val.map (·.«name») → rows' n = some d) ∧
      StorePhysOK checks' s'.t.scope s'.env.names ∧
      checks'.native = checks.native ∧ checks'.verdict_known = checks.verdict_known := by
  unfold inductive.install_rules at hcall
  peel hcall as ⟨iter, hiter⟩
  peel hcall as ⟨out, run⟩
  peel hcall as ⟨store, reset⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  unfold SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter at hiter
  cases Result.ok_injective hiter
  obtain ⟨rows', hx, terms, phys, kept⟩ := installRulesLoopFrame _ _ _ run rows hp
    (fun d hd => hrecs d (by simpa [sliceRest] using hd))
  obtain ⟨fresh, _, eq⟩ := (reset_keeping_verdicts_spec reset).1
  exact ⟨rows', hx, terms, phys, fun n d hit keep => kept n d hit (by simpa [sliceRest] using keep),
    storePhysOK_reset_keeping_verdicts reset, by rw [eq], by rw [eq]⟩

end

/-! ### §2.2 N1–N3: Nested discovery, group order, auxiliary generation, and restoration -/

/-- `copy_levels`: substitutes universe parameter handles `ps ↦ ls` in `e`, preserving
`TermsPhysOK` and `TermsPrefix` (name-blind; full `TermNamesIn` when `e` and `ls` use only
in-range names). -/
theorem copy_levels_phys_frame {t t' : term.Terms} {e : U32} {ps ls : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsPhysOK t) (he : e.val < termLen t.scope)
    (hls : ∀ l ∈ ls.val, l.val < arenaLen t.u.levels)
    (hcall : inductive.copy_levels t e ps ls = .ok (r, t')) :
    TermsPhysOK t' ∧ TermsPrefix t t' ∧
    ∀ e', r = .Ok e' → e'.val < termLen t'.scope := by
  sorry

/-- N1.1 `Nested.new`: opens the block's global parameter locals, preserving `RepPhysFailed`,
`ArenasExtend`, `s'.env = s.env`, and establishing `NestedWF` on `.Ok`. -/
theorem nested_new_sim {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {r : core.result.Result inductive.Nested (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.new s checks inds ctors = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) ∧
    ∀ nst, r = .Ok nst → NestedWF nst s' := by
  sorry

/-- N1.2a `Nested.add_auxiliary_ctor` (non-template `local_names = none`): instantiates one
container constructor's parameters/levels and pushes the specialized auxiliary constructor,
preserving `RepPhysFailed` and `NestedWF`. -/
theorem nested_add_auxiliary_ctor_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j aux cn : U32} {idx : Usize} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (haux : aux.val < arenaLen s.env.names)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary_ctor nst s j aux idx cn us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ an, r = .Ok an → an.val < arenaLen s'.env.names := by
  sorry

/-- N1.2b `Nested.replace_uncached` (non-template `local_names = none`): top-down nested
occurrence rewriter (hits outer container first, calls `add_auxiliary` on new occurrences),
preserving `ArenasExtend`, `RepPhysFailed`, and `NestedWF`. -/
theorem nested_replace_uncached_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {e : U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s) (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.replace_uncached nst s e = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N1.2 `Nested.add_auxiliary` (non-template `local_names = none`): specializes one container
inductive family via `nested_add_auxiliary_ctor_sim` and appends `(aux, nested)` to `mapping`. -/
theorem nested_add_auxiliary_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {j : U32} {us params : Slice U32}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hus : ∀ l ∈ us.val, l.val < arenaLen s.t.u.levels)
    (hps : ∀ p ∈ params.val, p.val < termLen s.t.scope)
    (hcall : inductive.Nested.add_auxiliary nst s j us params = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' ∧
    ∀ aux, r = .Ok aux → aux.val < arenaLen s'.env.names := by
  sorry

/-- N1.3 `Nested.replace_ctors` (non-template `local_names = none`): top-down discovery loop
(`ReplaceQueueAt`) replacing nested container applications with auxiliary formers and never
rewriting `Node.Proj` owners (`no_priv_in_proj_owner`). -/
theorem nested_replace_ctors_sim {nst nst' : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.replace_ctors nst s = .ok (r, nst', s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧ NestedWF nst' s' := by
  sorry

/-- N2.1 `Nested.group_order`: read-only Kahn topological sort over ordinary nested groups,
refusing own-prefix parameter applications and inter-group cycles (`GroupOrderOK`). -/
theorem nested_group_order_sim {nst : inductive.Nested} {s : parse.Input}
    {rows : U32 → Option env.Decl} {order : alloc.vec.Vec Usize}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hcall : inductive.Nested.group_order nst s = .ok (.Ok order)) :
    order.val.Nodup ∧ ∀ g ∈ order.val, g.val < nst.groups.val.length := by
  sorry

/-- N2.2 `Nested.recursor_names`: allocates fresh auxiliary recursor names (`T₀.rec_k`) and builds
`recmap`, preserving `RepPhysFailed` and `ArenasExtend` with in-range output names. -/
theorem nested_recursor_names_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {inds : Slice inductive.Ind} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec U32 × alloc.vec.Vec (U32 × U32))
      (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hinds : ∀ ind ∈ inds.val, IndNamesIn (arenaLen s.env.names) ind)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hcall : inductive.Nested.recursor_names nst s inds recnames = .ok (r, s')) :
    ArenasExtend s s' ∧ RepPhysFailed s' rows ∧
    ∀ auxrec recmap, r = .Ok (auxrec, recmap) →
      (∀ n ∈ auxrec.val, n.val < arenaLen s'.env.names) ∧
      (∀ p ∈ recmap.val, p.1.val < arenaLen s'.env.names ∧ p.2.val < arenaLen s'.env.names) := by
  sorry

/-- N3.1 `Nested.check_container_levels`: checks container universe-level constraints (allocating
substituted level terms in `s.t`), leaving all non-`t` fields unchanged and preserving
`TermsOnlyPhys` and `ArenasExtend` (works identically inside and outside `with_saved_decls`). -/
theorem nested_check_container_levels_sim {nst : inductive.Nested} {s s' : parse.Input}
    {rows : U32 → Option env.Decl} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hrows : EnvRows s.env rows)
    (henvH : EnvHandlesIn s.t rows) (henvN : EnvNamesIn rows (arenaLen s.env.names))
    (hnst : NestedWF nst s)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.Nested.check_container_levels nst s result indexLevels = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' := by
  sorry

/-- N3.2a `Nested.restore_all`: maps `nested_restore_term_sim` across a slice of expressions,
leaving all non-`t` fields unchanged and preserving `ArenasExtend` and `TermsOnlyPhys` (usable
both inside and outside `with_saved_decls`). -/
theorem nested_restore_all_sim {nst : inductive.Nested} {s s' : parse.Input}
    {es : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec U32) (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hes : ∀ e ∈ es.val, e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_all nst s es recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ out, r = .Ok out → out.val.length = es.val.length ∧
      ∀ e ∈ out.val, e.val < termLen s'.t.scope := by
  sorry

/-- N3.2 `Nested.restore`: replaces auxiliary type, constructor, and recursor heads by their
nested occurrences via `Nested.bind` + `Terms::subst`, leaving all non-`t` fields unchanged and
preserving `TermsOnlyPhys` and `ArenasExtend` (usable both inside and outside `with_saved_decls`). -/
theorem nested_restore_term_sim {nst : inductive.Nested} {s s' : parse.Input}
    {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore nst s e recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N3.3 `Nested.restore_binders`: restores binder domains and body of a recursor type or rule RHS,
leaving all non-`t` fields unchanged and preserving `TermsOnlyPhys` and `ArenasExtend`. -/
theorem nested_restore_binders_sim {nst : inductive.Nested} {s s' : parse.Input}
    {e : U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result U32 (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (he : e.val < termLen s.t.scope)
    (hcall : inductive.Nested.restore_binders nst s e recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ e', r = .Ok e' → e'.val < termLen s'.t.scope := by
  sorry

/-- N3.4 `Nested.restore_recursor`: restores one generated recursor (`name`, `ty`, each `Rule.ctor`
via `ctor_mapping`, each `Rule.rhs` via `restore_binders`, and `induct` head), leaving all non-`t`
fields unchanged and preserving `TermsOnlyPhys` and `ArenasExtend`. -/
theorem nested_restore_recursor_sim {nst : inductive.Nested} {s s' : parse.Input}
    {d : env.Decl} {recmap : Slice (U32 × U32)}
    {r : core.result.Result env.Decl (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hd : DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hcall : inductive.Nested.restore_recursor nst s d recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ d', r = .Ok d' → DeclHandlesIn s'.t d' ∧ DeclNamesIn (arenaLen s'.env.names) d' := by
  sorry

/-- N3.5 `Nested.restore_recursors`: restores the full generated recursor package (`RestoreViewsT`),
leaving all non-`t` fields unchanged and preserving `TermsOnlyPhys` and `ArenasExtend`. -/
theorem nested_restore_recursors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {generated : alloc.vec.Vec env.Decl}
    {recmap : Slice (U32 × U32)}
    {r : core.result.Result (alloc.vec.Vec env.Decl) (error_ast.Error error.Diagnostic)}
    (ht : TermsOnlyPhys s) (hnst : NestedWF nst s)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names)
    (hgen : ∀ d ∈ generated.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hcall : inductive.Nested.restore_recursors nst s generated recmap = .ok (r, s')) :
    s' = { s with t := s'.t } ∧ ArenasExtend s s' ∧ TermsOnlyPhys s' ∧
    ∀ rest, r = .Ok rest → rest.val.length = generated.val.length ∧
      ∀ d ∈ rest.val, DeclHandlesIn s'.t d ∧ DeclNamesIn (arenaLen s'.env.names) d := by
  sorry

/-- N3.6 `generate_auxiliary` (run inside `with_saved_decls` under `SavedDeclsActive`, pure source
via `HasTransfer`): executes S2–S6 on the expanded block, checks container levels, and restores all
recursors while preserving `IndFailCoreDuringSave`, `ContextWellFormed`, and `StorePhysOK` on both
`save_decls` paths. -/
theorem generate_auxiliary_sim {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {auxrecnames : Slice U32} {recmap : Slice (U32 × U32)}
    {r : core.result.Result (Bool × Bool × U32 × alloc.vec.Vec U32 × alloc.vec.Vec env.Decl)
      (error_ast.Error error.Diagnostic)}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₁)
    (hctx : ContextWellFormed s₁)
    (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (hnst : NestedWF nst s₁) (hwf : BlockInputsWF s₁ inds.val ctors.val)
    (haux : ∀ n ∈ auxrecnames.val, n.val < arenaLen s₁.env.names)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s₁.env.names ∧ p.2.val < arenaLen s₁.env.names)
    (hfresh : (∀ ind ∈ nst.inds.val, FreshOfAccepted k s₁ ind.d.«name») ∧
      (∀ c ∈ nst.ctors.val, FreshOfAccepted k s₁ c.d.«name») ∧
      (∀ n ∈ auxrecnames.val, FreshOfAccepted k s₁ n))
    (hcall : inductive.generate_auxiliary s₁ checks nst inds ctors auxrecnames recmap =
      .ok (r, s₂, checks')) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂ ∧
    ContextWellFormed s₂ ∧
    StorePhysOK checks' s₂.t.scope s₂.env.names ∧
    ∀ rec refl res idx rest, r = .Ok (rec, refl, res, idx, rest) →
      res.val < arenaLen s₂.t.u.levels ∧
      (∀ lv ∈ idx.val, lv.val < arenaLen s₂.t.u.levels) ∧
      (∀ d ∈ rest.val, DeclHandlesIn s₂.t d ∧ DeclNamesIn (arenaLen s₂.env.names) d) := by
  sorry

/-! ### §2.2 N5–N6 & S7: Public constructors, occurrences, restored checks, metadata, validation -/

/-- N5.1 `Nested.check_original_ctors`: checks the original submitted constructors under
`Fields.Restored` (`PubCtorEv`), preserving `RepPhysFailed`, `ArenasExtend`, and `StorePhysOK`. -/
theorem check_original_ctors_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {result : U32} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hwf : BlockInputsWF s inds.val ctors.val) (hres : result.val < arenaLen s.t.u.levels)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_original_ctors nst s checks inds ctors result =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

/-- N5.2 `Nested.check_occurrences`: infers every nested occurrence in `mapping` at the block's
parameters (`EntryEv`), preserving `RepPhysFailed`, `ArenasExtend`, and `StorePhysOK`. -/
theorem check_occurrences_sim {nst : inductive.Nested} {s s' : parse.Input}
    {checks checks' : nbe.Store} {rows : U32 → Option env.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows) (hnst : NestedWF nst s)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.Nested.check_occurrences nst s checks = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

/-- N6 `check_all_restored`: stages `checks` via `stage_store` (`inductive.rs:3572`) and checks
restored recursor types/rules, preserving `RepPhysFailed`, `ArenasExtend`, `StorePhysOK`, and
(when `HolderOK` holds on `checks` and `s.base_verdicts`) `HolderOK` on `checks'`. -/
theorem check_all_restored_phys_frame {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {recs : Slice env.Decl} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hcall : inductive.check_all_restored s checks recs = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧
    RepPhysFailed s' rows ∧
    StorePhysOK checks' s'.t.scope s'.env.names ∧
    (HolderOK s.t s.env checks.verdict_known checks.native →
      HolderOK s.t s.env s.base_verdicts.1 s.base_verdicts.2 →
      HolderOK s'.t s'.env checks'.verdict_known checks'.native) := by
  sorry

private theorem replace_phys {s s' : parse.Input} {rows : U32 → Option env.Decl} {d : env.Decl}
    (phys : RepPhysFailed s rows) (names : DeclNamesIn (arenaLen s.env.names) d)
    (handles : DeclHandlesIn s.t d)
    (quot : ∀ str, d.kind = .Quot str → (quotKindOfStr? str).isSome)
    (call : inductive.replace s d = .ok s') :
    ArenasExtend s s' ∧ s'.t = s.t ∧ s'.env.names = s.env.names ∧
      RepPhysFailed s' (Function.update rows d.name (some d)) := by
  obtain ⟨envRows, hn, hm, hk, hi, ht⟩ := replace_rows phys.envRows call
  obtain ⟨holders, ledger, undo, compact⟩ := replace_env_fields call
  have ⟨declsFlat, deps⟩ :
      s'.env.decls.flat = s.env.decls.flat ∧ s'.dependencies = s.dependencies := by
    unfold inductive.replace at call
    simp only [lift, alloc.sync.Arc.new, bind_ok] at call
    obtain ⟨ev, put, done⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    cases Result.ok_injective done
    exact ⟨env_put_decls_flat put, rfl⟩
  have update (P : env.Decl → Prop) (hd : P d)
      (hp : ∀ n old, rows n = some old → P old) :
      ∀ n old, Function.update rows d.name (some d) n = some old → P old := by
    intro n old present
    by_cases same : n = d.name
    · subst n
      simp only [Function.update_self, Option.some.injEq] at present
      exact present ▸ hd
    · rw [Function.update_of_ne same] at present
      exact hp n old present
  have phys' : RepPhysFailed s' (Function.update rows d.name (some d)) := by
    refine ⟨envRows, Layered.Session.NameKeysOK.congr_names phys.keys hn hm hk hi, ht ▸ phys.terms, ?_, ?_, ?_,
      ?_, ?_, ht ▸ phys.freshBase, compact ▸ phys.compactNone, ?_,
      deps ▸ phys.depsTail⟩
    · rw [ht, hn]; exact phys.termNames
    · rw [hn]; exact update _ names phys.envNames
    · rw [ht]; exact update _ handles phys.envHandles
    · intro n row str present
      exact update (fun r => ∀ tag, r.kind = .Quot tag → (quotKindOfStr? tag).isSome)
        quot (fun key old known tag => phys.quotValid key old tag known) n row present str
    · unfold InputUnpacked at *
      rw [ht, hn, hk, hm, hi, declsFlat]
      exact phys.unpacked
    · unfold Unleased at *
      rw [ht, holders, ledger, hn, hk, undo]
      exact phys.unleased
  have termsPrefix : TermsPrefix s.t s'.t := ht.symm ▸ Layered.Check.TermsPrefix.refl _
  have namesPrefix : NamesPrefix s.env s'.env := by
    unfold NamesPrefix
    rw [hn, hk]
    exact NamesPrefix.refl _
  exact ⟨arenasExtend_of_prefix_wf phys phys' termsPrefix namesPrefix, ht, hn, phys'⟩

private theorem install_metadata_loop_phys (recursive reflexive : Bool) (nested : Usize)
    (result : U32) :
    ∀ (iter : core.iter.adapters.zip.Zip (core.slice.iter.Iter inductive.Ind) (core.slice.iter.Iter U32))
      (s s' : parse.Input),
      inductive.install_inductive_metadata_loop iter s recursive reflexive nested result = .ok s' →
      ∀ rows, RepPhysFailed s rows →
      (∀ i ∈ sliceRest iter.fst, IndHandlesIn s.t i ∧ IndNamesIn (arenaLen s.env.names) i) →
      result.val < arenaLen s.t.u.levels →
      (∀ l ∈ sliceRest iter.snd, l.val < arenaLen s.t.u.levels) →
      ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
        (∀ n d, rows n = some d → n ∉ (sliceRest iter.fst).map (·.d.name) → rows' n = some d) := by
  partial_induct inductive.install_inductive_metadata_loop
  intro loop ih iter s s' call rows phys hinds hresult hidx
  obtain ⟨⟨o, iter'⟩, next, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
  rcases zip_slice_next next with ⟨rfl, _⟩ | ⟨ind, idx, rfl, hfst, hsnd⟩
  · cases Result.ok_injective call
    exact ⟨rows, ArenasExtend.refl _, rfl, phys, fun _ _ h _ => h⟩
  · obtain ⟨d, clone, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨ctors, hctors, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨allNames, hall, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨_, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨ident, _, call⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    obtain ⟨s₁, replace, rest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok call
    have same := decl_clone_eq clone
    subst d
    rw [vec_clone_ok (fun _ => rfl)] at hctors hall
    cases Result.ok_injective hctors
    cases Result.ok_injective hall
    rw [hfst] at hinds
    rw [hsnd] at hidx
    obtain ⟨handles, names⟩ := hinds ind List.mem_cons_self
    have idxBound := hidx idx List.mem_cons_self
    let row : env.Decl := { ind.d with
      kind := .Inductive ind.params ind.indices ind.ctors recursive reflexive nested ind.all result idx,
      identity := some ident }
    have hreplace : inductive.replace s row = .ok s₁ := replace
    have hnames : DeclNamesIn (arenaLen s.env.names) row :=
      ⟨names.1.1, names.1.2.1, names.2⟩
    have hhandles : DeclHandlesIn s.t row := ⟨handles.1, hresult, idxBound⟩
    obtain ⟨extend, ht, hn, phys₁⟩ := replace_phys phys hnames hhandles
      (by intro tag h; cases h) hreplace
    obtain ⟨rows', tail, ht', phys', keep⟩ := ih iter' s₁ s' rest _ phys₁
      (fun i hi => by rw [ht, hn]; exact hinds i (List.mem_cons_of_mem _ hi))
      (ht.symm ▸ hresult)
      (fun l hl => ht.symm ▸ hidx l (List.mem_cons_of_mem _ hl))
    refine ⟨rows', Layered.Sim.ArenasExtend.trans extend tail, ht'.trans ht, phys', ?_⟩
    intro n raw present fresh
    rw [hfst, List.map_cons, List.mem_cons, not_or] at fresh
    exact keep n raw (by rw [Function.update_of_ne fresh.1]; exact present) fresh.2

/-- S7.1 `install_inductive_metadata`: writes final `recursive`, `reflexive`, `nested`, `result`,
and `index_levels` onto every primary former row, preserving `RepPhysFailed` and `ArenasExtend`. -/
theorem install_inductive_metadata_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {indexLevels : Slice U32}
    (hp : RepPhysFailed s rows)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.install_inductive_metadata s inds recursive reflexive nested result
      indexLevels = .ok s') :
    ∃ rows', ArenasExtend s s' ∧ s'.t = s.t ∧ RepPhysFailed s' rows' ∧
      (∀ n d, rows n = some d → n ∉ inds.val.map (·.d.«name») → rows' n = some d) := by
  unfold inductive.install_inductive_metadata at hcall
  obtain ⟨i, hi, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold core.slice.Slice.iter at hi
  cases Result.ok_injective hi
  obtain ⟨iter, hiter, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  simp only [core.iter.traits.iterator.Iterator.zip.trait_default,
    core.iter.traits.iterator.Iterator.zip.default,
    SharedSlice.Insts.CoreIterTraitsCollectIntoIteratorSharedIter.into_iter, bind_ok] at hiter
  cases Result.ok_injective hiter
  simpa only [sliceRest, Nat.zero_eq, List.drop_zero] using
    install_metadata_loop_phys recursive reflexive nested result _ s s' hcall rows hp
      (by simpa [sliceRest] using hinds) hres (by simpa [sliceRest] using hidx)

/-- S7.2 `validate_all`: runs dependency marking (`DepUndoOK`) and `builtins::validate`
(`ReservedOK`), preserving `RepPhysFailed`, `ArenasExtend`, and `s'.env = s.env`. -/
theorem validate_all_frame {s s' : parse.Input} {rows : U32 → Option env.Decl}
    {used : std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hp : RepPhysFailed s rows)
    (hused : ∀ n, (used.map.contents.lookup n).isSome → n.val < arenaLen s.env.names)
    (hcall : inductive.validate_all s used = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.env = s.env ∧ RepPhysFailed s' rows := by
  sorry

/-! ### §2.3 Fast-path routing (`may_have_nested`) -/

/-- Block-head occurrence predicate matching `may_have_nested` (`inductive.rs:3675-3744`):
a subterm reachable from `roots` mentions a name in `blockNames` as a `Const` head, a `Proj`
owner, or (when `natLit`/`strLit` holds) a `Nat`/`Str` literal. -/
def HasBlockOcc (sc : scope_backend.Storage) (blockNames : List U32) (natLit strLit : Bool)
    (roots : List U32) : Prop :=
  ∃ r ∈ roots, ∃ e, ZeroRankNodeReaches sc r e ∧ match termCell sc e.val with
    | some (.Const n _) => n ∈ blockNames
    | some (.Proj n _ _) => n ∈ blockNames
    | some (.Nat _) => natLit = true
    | some (.Str _) => strLit = true
    | _ => False

/-- No subterm reachable from `root` in `s.t.scope` is a `nested_container_hit` (`inductive.rs:3617`,
`np > 0`, `args.length ≥ np`) whose container parameter prefix has a block occurrence. -/
def NoNestedContainerHit (s : parse.Input) (rows : U32 → Option env.Decl)
    (blockNames : List U32) (natLit strLit : Bool) (root : U32) : Prop :=
  ∀ e hd args container ls cd np ix cs rec refl nst all res lv,
    ZeroRankNodeReaches s.t.scope root e →
    SpineOf s.t.scope e hd args →
    termCell s.t.scope hd.val = some (.Const container ls) →
    rows container = some cd →
    cd.kind = .Inductive np ix cs rec refl nst all res lv →
    0 < np.val → np.val ≤ args.length →
    ¬ HasBlockOcc s.t.scope blockNames natLit strLit (args.take np.val)

/-- §2.3 `inductive.may_have_nested` (`.Generated` route): pure read-only check. Returning `false`
guarantees that the first former and every constructor peel `np` leading `Pi`s and that no
constructor body below those `np` binders contains a nested container hit mentioning the block
(the exact premise needed for `ReplaceQueueAt ... [] syn.seeds syn.seeds []`). -/
theorem may_have_nested_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    (hp : RepPhysFailed s rows) (hwf : BlockInputsWF s inds.val ctors.val)
    (hne : 0 < inds.val.length)
    (hcall : inductive.may_have_nested s inds ctors .Generated = .ok false) :
    let np := (inds.val[0]'hne).params.val
    let blockNames := inds.val.map (·.d.«name»)
    ∃ (natLit strLit : Bool) (namesS : Slice U32),
      namesS.val = blockNames ∧
      inductive.literal_has_occ s.env (Array.to_slice term.NAT_LITERAL_NAMES) namesS = .ok natLit ∧
      inductive.literal_has_occ s.env (Array.to_slice term.STRING_LITERAL_NAMES) namesS = .ok strLit ∧
      (∃ fBody, PeelsPis s.t.scope np (inds.val[0]'hne).d.ty fBody) ∧
      (∀ c ∈ ctors.val, ∃ body,
        PeelsPis s.t.scope np c.d.ty body ∧
        NoNestedContainerHit s rows blockNames natLit strLit body) := by
  sorry

/-! ### The invariant between the stages of an accepted safe block check (`stateful-layer-m3-inductive.md` §2.4)

Stated on the accepted path only: refusals go through the frames and `IndFailCore`. The witness of §2.1 stays
outside the invariant; each stage lemma concludes its own clauses about the values it produces. -/

/-- The former row `declare_checked_inductives` inserts for `i` (`inductive.rs:1436-1471`): `i.d` with the inductive
kind (the block's parameter count from the first former `i₀`, the block's names, its recursion flag, result level and
`i`'s index level) and the inductive identity. -/
def blockFormerRow (i₀ i : inductive.Ind) (names : alloc.vec.Vec U32) (recursive : Bool) (result index : U32) :
    env.Decl :=
  { i.d with
    kind := .Inductive i₀.params i.indices i.ctors recursive i.reflexive i.nested names result index
    identity := some (alloc.sync.Arc.new
      (.Inductive i.params i.indices i.ctors i.all i.nested i.recursive i.reflexive i.d.unsafe_)) }

/-- The constructor row `declare_constructors` inserts for `c` (`inductive.rs:3875`): `c.d` with the constructor
kind; its identity stays as lowered (`none`). -/
def blockCtorRow (np : Usize) (c : inductive.Ctor) : env.Decl :=
  { c.d with kind := .Constructor c.induct np c.fields }

/-- The rows after inserting `ds` in order into `rows` (`insert_decl` writes each row at its name). -/
def rowsAfter (rows : U32 → Option env.Decl) (ds : List env.Decl) : U32 → Option env.Decl :=
  ds.foldl (fun r d => Function.update r d.name (some d)) rows

/-- m3-inductive §2.4: the fields of the input a block check may change between its entry `s` and a stage `cur`: the
terms, the environment, the cached context and its generation counter, the package verdicts, the string-package flag,
the dependency, level-parameter and parameter-mask memos with their work lists and undo log, and the transaction flag.
Every other field (the jobs, the store pool, the fingerprints, the views, the parser maps, the base verdicts, the
transaction, …) is `s`'s, so the positive clauses of `Rep` that read only those transport from the entry `Rep`. S0 and the routes carry it
beside the stage invariant (`BlockFrontOut.frame`, `BlockRouteOk`). -/
def BlockInputFrame (s cur : parse.Input) : Prop :=
  cur = { s with
    t := cur.t, env := cur.env, context := cur.context, generations := cur.generations,
    package_verdicts := cur.package_verdicts, string_package := cur.string_package,
    dependencies := cur.dependencies, dep_todo := cur.dep_todo, level_param_ids := cur.level_param_ids,
    level_masks := cur.level_masks, param_mask_table := cur.param_mask_table, param_mask_ids := cur.param_mask_ids,
    expr_param_ok := cur.expr_param_ok, param_todo := cur.param_todo, dependency_undo := cur.dependency_undo,
    transaction_failed := cur.transaction_failed }

/-- m3-inductive §2.4: after a stage of an accepted run on a safe block from `s`, the input `cur` has grown from `s`,
its rows are the ghost's rows with the fresh stage rows `ds` inserted (S0 freshness), every stage row is in range and
closed (`DeclFacts`, the semantic handoff to the next stage), the failed-level core
(physical part, forward rows, marks, caches) holds at those rows so that a refusing stage hands `IndFailCore` to the
frames (`BlockStageInv.failCore`), the checker store `checks` is the `stage_store` one or one a checker left over the
same terms (physically, and as a `StoreInv` at the world and ghost of the checker that left it, a world the input's
static world extends while the store's generation is unset or is the context's, `nbe.Store.for_context`'s keep
condition;
`BlockStageInv.stage_store_inv` is the handoff: when a spelling insertion refreshed the context, the next
`stage_store` resets the store to `Ghost.init`; the base verdicts' holder is `caches.baseHolder`), the cached context is well formed and has progressed from `s`'s, and the
input is not poisoned. -/
structure BlockStageInv (s : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (ds : List env.Decl)
    (cur : parse.Input) (checks : nbe.Store) : Prop where
  arenas : ArenasExtend s cur
  phys : RepPhysFailed cur (rowsAfter g.rows ds)
  rowsForward : RepRowsForward cur k { g with rows := rowsAfter g.rows ds }
  marks : RepMarks cur k { g with rows := rowsAfter g.rows ds } ctr
  caches : RepCachesFailed cur
  fresh : ∀ d ∈ ds, g.rows d.name = none
  stageRows : ∀ d ∈ ds, DeclNamesIn (arenaLen cur.env.names) d ∧ DeclHandlesIn cur.t d
  stageFacts : ∀ d ∈ ds, Check.DeclFacts cur.t cur.env d
  store : StorePhysOK checks cur.t.scope cur.env.names
  holder : HolderOK cur.t cur.env checks.verdict_known checks.native
  storeInv : ∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
    Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
    ((checks.generation = none ∨ checks.generation = some cur.context.generation) →
      ∀ kn, nbe.Known.new cur.env cur.context = .ok kn →
        Layered.Nbe.WorldExtends W (staticWorld cur.t cur.env cur.context kn))
  context : CachedContextOK cur
  progress : ContextProgress cur s
  unpoisoned : cur.transaction_failed = false

/-- m3-inductive §1.6 at a stage: the stage invariant gives the failed core every refusing stage hands to the
frames. -/
theorem BlockStageInv.failCore {s cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks : nbe.Store} (h : BlockStageInv s k g ctr ds cur checks) :
    IndFailCore s k g ctr cur :=
  ⟨h.unpoisoned, h.arenas, rowsAfter g.rows ds, h.phys, h.rowsForward, h.marks, h.caches⟩

/-- m3-inductive §2.4 with §1.5: inside `with_saved_decls` (N3), entered at `s₁` from a stage of the block started at
`s₀`, the stage invariant of the expanded block's rows with the save held in the mode the declaration-map borrow chose
(the during-save physical core carries `SavedDeclsMode`; `EnvJournaledDuringSave`), with the same semantic handoff as
`BlockStageInv`; the physical core is the during-save one, since `Unleased` does not hold while the save is held. The
cached context stays well formed; its progress from the block's entry and `transaction_failed` are left out
deliberately: `guarded` sets the flag and a row inserted at a spelling may refresh the context inside the save (§1.5). -/
structure BlockStageInvDuringSave (s₀ s : parse.Input) (saved : env.SavedDecls) (k : Model.K) (g : RepGhost)
    (ctr : Nat) (s₁ : parse.Input) (ds : List env.Decl) (cur : parse.Input) (checks : nbe.Store) : Prop where
  arenas₀ : ArenasExtend s₀ cur
  arenas₁ : ArenasExtend s₁ cur
  outer : OuterMarksUntouched s₁ cur
  phys : RepPhysFailedDuringSave s saved cur (rowsAfter g.rows ds)
  rowsForward : RepRowsForward cur k { g with rows := rowsAfter g.rows ds }
  journal : EnvJournaledDuringSave s saved g cur.env
  caches : RepCachesFailed cur
  stageRows : ∀ d ∈ ds, DeclNamesIn (arenaLen cur.env.names) d ∧ DeclHandlesIn cur.t d
  stageFacts : ∀ d ∈ ds, Check.DeclFacts cur.t cur.env d
  store : StorePhysOK checks cur.t.scope cur.env.names
  holder : HolderOK cur.t cur.env checks.verdict_known checks.native
  storeInv : ∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
    Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
    ((checks.generation = none ∨ checks.generation = some cur.context.generation) →
      ∀ kn, nbe.Known.new cur.env cur.context = .ok kn →
        Layered.Nbe.WorldExtends W (staticWorld cur.t cur.env cur.context kn))
  context : CachedContextOK cur

/-- m3-inductive §1.5 at an N3 stage: the during-save invariant gives the during-save failed core. -/
theorem BlockStageInvDuringSave.failCore {s₀ s s₁ cur : parse.Input} {saved : env.SavedDecls} {k : Model.K}
    {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks : nbe.Store}
    (h : BlockStageInvDuringSave s₀ s saved k g ctr s₁ ds cur checks) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ cur :=
  ⟨h.arenas₀, h.arenas₁, h.outer, rowsAfter g.rows ds, h.phys, h.rowsForward, h.journal, h.caches⟩

/-- m3-inductive §1.4 and §2.4: `stage_store` over a store that is a `StoreInv` at a world `W` which the target
world extends whenever the store's generation is kept, gives a `StoreInv` at the target world, keeping the ghost and
local context at a kept generation and starting from `Ghost.init` at a new one. -/
theorem storeInv_stage_store {W' : Layered.Nbe.World} {ev : env.Environment} {ctx : synthetic.Context}
    {inp : parse.Input} {checks st' rest : nbe.Store}
    (h : ∃ (W : Layered.Nbe.World) (G : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks ev ∧
      ((checks.generation = none ∨ checks.generation = some ctx.generation) → Layered.Nbe.WorldExtends W W'))
    (hsel : parse.Input.stage_store inp checks ctx = .ok (st', rest))
    (native : Layered.Nbe.Physical.NativeOK W' ⟨st', ev⟩)
    (nativeOld : synthetic.Context.impl.known ctx = .ok checks.verdict_known →
      Layered.Nbe.Physical.NativeOK W' ⟨checks, ev⟩) :
    ∃ (W : Layered.Nbe.World) (G G' : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks ev ∧ Layered.Nbe.Physical.StoreInv W' G' st' ev ∧
      ((G' = G ∧ st'.context = checks.context) ∨
        (G' = Layered.Nbe.Physical.Ghost.init ∧ st'.context = 0#u32)) := by
  obtain ⟨W, G, hs, hX⟩ := h
  by_cases kept : checks.generation = none ∨ checks.generation = some ctx.generation
  · obtain ⟨G', hinv, hcase⟩ := stage_store_inv (hX kept) hs hsel native nativeOld
    exact ⟨W, G, G', hs, hinv, hcase⟩
  · cases hg : checks.generation with
    | none => exact (kept (.inl hg)).elim
    | some g₀ =>
      have hne : g₀ ≠ ctx.generation := fun e => kept (.inr (e ▸ hg))
      obtain ⟨hinv, hzero⟩ := stage_store_inv_reset hg hne hsel native nativeOld
      exact ⟨W, G, _, hs, hinv, .inr ⟨rfl, hzero⟩⟩

/-- m3-inductive §2.4: the handoff of the stage invariant's checker store to the next stage's `stage_store`, at the
static world of the current input. -/
theorem BlockStageInv.stage_store_inv {s cur inp : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks st' rest : nbe.Store} {kn : nbe.Known}
    (h : BlockStageInv s k g ctr ds cur checks)
    (hkn : nbe.Known.new cur.env cur.context = .ok kn)
    (hsel : parse.Input.stage_store inp checks cur.context = .ok (st', rest))
    (native : Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨st', cur.env⟩)
    (nativeOld : synthetic.Context.impl.known cur.context = .ok checks.verdict_known →
      Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨checks, cur.env⟩) :
    ∃ (W : Layered.Nbe.World) (G G' : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
      Layered.Nbe.Physical.StoreInv (staticWorld cur.t cur.env cur.context kn) G' st' cur.env ∧
      ((G' = G ∧ st'.context = checks.context) ∨
        (G' = Layered.Nbe.Physical.Ghost.init ∧ st'.context = 0#u32)) := by
  obtain ⟨W, G, hs, hX⟩ := h.storeInv
  exact storeInv_stage_store ⟨W, G, hs, fun kept => hX kept kn hkn⟩ hsel native nativeOld

/-- m3-inductive §2.4 with §1.5: the same handoff inside `with_saved_decls`. -/
theorem BlockStageInvDuringSave.stage_store_inv {s₀ s s₁ cur inp : parse.Input} {saved : env.SavedDecls}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {checks st' rest : nbe.Store} {kn : nbe.Known}
    (h : BlockStageInvDuringSave s₀ s saved k g ctr s₁ ds cur checks)
    (hkn : nbe.Known.new cur.env cur.context = .ok kn)
    (hsel : parse.Input.stage_store inp checks cur.context = .ok (st', rest))
    (native : Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨st', cur.env⟩)
    (nativeOld : synthetic.Context.impl.known cur.context = .ok checks.verdict_known →
      Layered.Nbe.Physical.NativeOK (staticWorld cur.t cur.env cur.context kn) ⟨checks, cur.env⟩) :
    ∃ (W : Layered.Nbe.World) (G G' : Layered.Nbe.Physical.Ghost),
      Layered.Nbe.Physical.StoreInv W G checks cur.env ∧
      Layered.Nbe.Physical.StoreInv (staticWorld cur.t cur.env cur.context kn) G' st' cur.env ∧
      ((G' = G ∧ st'.context = checks.context) ∨
        (G' = Layered.Nbe.Physical.Ghost.init ∧ st'.context = 0#u32)) := by
  obtain ⟨W, G, hs, hX⟩ := h.storeInv
  exact storeInv_stage_store ⟨W, G, hs, fun kept => hX kept kn hkn⟩ hsel native nativeOld

/-- m3-inductive §2.4, N4: between `Nested::new_template` and the rewind at `inductive.rs:2513`, template constants
carry names counted down from `u32::MAX`, so only the name-blind half holds: the terms grew from `cur₀`'s by a
prefix and are physically well formed, the scratch store reads only those terms, and nothing but the term store
changed. Private to the proof of `check_zero_rank_restores_stage`. -/
private structure BlockTemplateWindow (cur₀ cur : parse.Input) (scratch : nbe.Store) : Prop where
  termsPrefix : TermsPrefix cur₀.t cur.t
  metaKept : TermsMetaKept cur₀.t cur.t
  terms : TermsPhysOK cur.t
  storeTerms : StoreTermsIn scratch cur.t.scope
  rest : cur = { cur₀ with t := cur.t }

/-- m3-inductive §2.4, N4: `check_zero_rank` takes a checkpoint, runs the template groups in the name-blind window
and rewinds the term store to the checkpoint on `Ok` and on `Err`: only the term store differs, its arenas are those
of the input in both directions, and the stage invariant of the input holds again (its physical baseline is the
stage's row map at N4 entry; the checker store's holder is restored against the rewound terms). The nested state's
terms, the distinct mapping keys and the result level come from N1–N3. -/
theorem check_zero_rank_restores_stage {s cur cur' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {ds : List env.Decl} {checks : nbe.Store} {nst : inductive.Nested} {result : U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (h : BlockStageInv s k g ctr ds cur checks)
    (hnst : NestedTermsWF nst cur.t) (hnd : (nst.mapping.val.map Prod.fst).Nodup)
    (hres : result.val < arenaLen cur.t.u.levels)
    (hcall : inductive.Nested.check_zero_rank nst cur result = .ok (r, cur')) :
    cur' = { cur with t := cur'.t } ∧ ArenasExtend cur cur' ∧ ArenasExtend cur' cur ∧
      BlockStageInv s k g ctr ds cur' checks := by
  sorry

/-! ### Flat/nested generation and the body-level `save_decls` chain (§§2.4–2.6) -/

/-- S7.3a `declare_inductives`: installs the checked inductive formers into `s.env` while
preserving `ArenasExtend` and `IndFailCore`.

Route: induct through the insertion loop with `env_insert_rows`/`env_insert_err`, carrying `IndFailCore` on both
verdicts. -/
theorem declare_inductives_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {recursive : Bool} {result : U32} {indexLevels : Slice U32}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hinds : ∀ ind ∈ inds.val, IndHandlesIn s.t ind ∧ IndNamesIn (arenaLen s.env.names) ind ∧
      FreshOfAccepted k s ind.d.«name»)
    (hres : result.val < arenaLen s.t.u.levels)
    (hidx : ∀ l ∈ indexLevels.val, l.val < arenaLen s.t.u.levels)
    (hcall : inductive.declare_inductives s inds recursive result indexLevels = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- S7.3a `declare_constructors`: installs the checked constructors into `s.env` while
preserving `ArenasExtend` and `IndFailCore`.

Route: induct through the insertion loop with `env_insert_rows`/`env_insert_err`, carrying `IndFailCore` on both
verdicts. -/
theorem declare_constructors_frame {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {ctors : Slice inductive.Ctor} {np : Usize}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s)
    (hctors : ∀ c ∈ ctors.val, CtorHandlesIn s.t c ∧ CtorNamesIn (arenaLen s.env.names) c ∧
      FreshOfAccepted k s c.d.«name»)
    (hcall : inductive.declare_constructors s ctors np = .ok (r, s')) :
    ArenasExtend s s' ∧ s'.t = s.t ∧ IndFailCore s₀ k g ctr s' := by
  sorry

/-- S7.3b `generate_inner`: chains S2–S6 (`check_type_formers`, `declare_checked_inductives`,
`check_ctors`, `eliminates_only_into_prop`, `recursor_declarations`) for an ordinary block. -/
theorem generate_inner_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : ∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name»)
    (hcall : inductive.generate_inner s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    ∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels := by
  sorry

/-- Flat recursor generation (`inductive.generate`, S2–S6, pure source via `HasTransfer`): wraps
`generate_inner_phys_frame`, `declare_constructors_frame`, `without_rules_spec`,
`check_computation_rules_phys_frame`, and `install_rules_frame`, preserving `ArenasExtend` and
`IndFailCore`. -/
theorem inductive_generate_phys_frame {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hcore : IndFailCore s₀ k g ctr s) (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s n))
    (hcall : inductive.generate s checks inds ctors recnames = .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- During-save variant of `generate_inner_phys_frame` under `SavedDeclsActive` (reused by
`generate_auxiliary_sim` inside `with_saved_decls`). -/
theorem generate_inner_during_save_phys_frame {s₀ s s₁ s₂ : parse.Input} {saved : env.SavedDecls}
    {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result (alloc.vec.Vec env.Decl × Bool × Bool × U32 × alloc.vec.Vec U32)
      (error_ast.Error error.Diagnostic)}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₁)
    (hctx : ContextWellFormed s₁)
    (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (hwf : BlockInputsWF s₁ inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s₁.env.names)
    (hfresh : ∀ ind ∈ inds.val, FreshOfAccepted k s₁ ind.d.«name»)
    (hcall : inductive.generate_inner s₁ checks inds ctors recnames = .ok (r, s₂, checks')) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂ ∧
    ContextWellFormed s₂ ∧
    StorePhysOK checks' s₂.t.scope s₂.env.names ∧
    ∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s₂.env.names) d ∧ DeclHandlesIn s₂.t d) ∧
      res.val < arenaLen s₂.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s₂.t.u.levels := by
  sorry

/-- During-save variant of `inductive_generate_phys_frame` under `SavedDeclsActive` (reused by
`generate_auxiliary_sim` inside `with_saved_decls`). -/
theorem inductive_generate_during_save_phys_frame {s₀ s s₁ s₂ : parse.Input}
    {saved : env.SavedDecls} {checks checks' : nbe.Store} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    (hact : SavedDeclsActive s saved s₁)
    (hcore : IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₁)
    (hctx : ContextWellFormed s₁)
    (hstore : StorePhysOK checks s₁.t.scope s₁.env.names)
    (hwf : BlockInputsWF s₁ inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s₁.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s₁ ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s₁ c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s₁ n))
    (hcall : inductive.generate s₁ checks inds ctors recnames = .ok (r, s₂, checks')) :
    IndFailCoreDuringSave s₀ s saved k g ctr s₁ s₂ ∧
    ContextWellFormed s₂ ∧
    StorePhysOK checks' s₂.t.scope s₂.env.names ∧
    (∀ recs rec refl res idx, r = .Ok (recs, rec, refl, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s₂.env.names) d ∧ DeclHandlesIn s₂.t d) ∧
      res.val < arenaLen s₂.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s₂.t.u.levels) := by
  sorry

/-- Verbatim body-level extraction of `inductive.generate_nested` (`Funs.lean:79961-80150`) with
only the single `with_saved_decls` call replaced by `withSavedDeclsGenAuxReply (reply input3.env)`,
so `generate_nested_eq_deviceReply` holds directly by unfolding and `with_saved_decls_gen_aux_eq_deviceReply`. -/
def generateNestedReply (reply : env.Environment → DeclMapReply) (input : parse.Input)
    (checks : nbe.Store) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : Slice Std.U32) (records : inductive.BlockRecords) :
    Result ((core.result.Result ((alloc.vec.Vec env.Decl) × Bool × Bool ×
      Std.Usize × Std.U32 × (alloc.vec.Vec Std.U32)) (error_ast.Error
      error.Diagnostic)) × parse.Input × nbe.Store) := do
  let b ← inductive.may_have_nested input inds ctors records
  if b
  then
    let (r, input1, checks1) ← inductive.Nested.new input checks inds ctors
    match r with
    | core.result.Result.Ok val =>
      let (r1, val1, input2) ← inductive.Nested.replace_ctors val input1
      match r1 with
      | core.result.Result.Ok _ =>
        let r2 ← inductive.Nested.group_order val1 input2
        match r2 with
        | core.result.Result.Ok _ =>
          let nnested := alloc.vec.Vec.len val1.mapping
          let s : _root_.Sum _ ((core.result.Result ((alloc.vec.Vec env.Decl) ×
            Bool × Bool × Std.Usize × Std.U32 × (alloc.vec.Vec Std.U32))
            (error_ast.Error error.Diagnostic)) × _ × _) ←
            match records with
            | inductive.BlockRecords.Generated => Result.ok (Sum.inl checks1)
            | inductive.BlockRecords.Export _ =>
              do
              let i ← core.slice.Slice.iter inds
              let (b1, _) ←
                core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
                  inductive.generate_nested.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
                  i nnested
              if b1
              then
                let e ←
                  core.convert.IntoFrom.into
                    error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                    (toStr "nested inductive count mismatch")
                Result.ok (Sum.inr (core.result.Result.Err e, input2, checks1))
              else Result.ok (Sum.inl checks1)
          match s with
          | Sum.inl checks2 =>
            if nnested = 0#usize
            then
              let e ←
                core.convert.IntoFrom.into
                  error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                  (toStr "nested inductive block had no nested occurrences")
              Result.ok (core.result.Result.Err e, input2, checks2)
            else
              let nested ← inductive.Nested.set_nested_count val1 nnested
              let (r3, input3) ←
                inductive.Nested.recursor_names nested input2 inds recnames
              match r3 with
              | core.result.Result.Ok val2 =>
                let (auxrecnames, recmap) := val2
                let (r4, input4, c) ←
                  withSavedDeclsGenAuxReply (reply input3.env) input3
                    (checks2, nested, inds, ctors, auxrecnames, recmap)
                match r4 with
                | core.result.Result.Ok val3 =>
                  let (recursive, reflexive, result, index_levels, restored) :=
                    val3
                  let (r5, input5) ←
                    inductive.Nested.check_zero_rank nested input4 result
                  match r5 with
                  | core.result.Result.Ok _ =>
                    let (checks3, _, _, _, _, _) := c
                    let checks4 ← nbe.Store.reset_keeping_verdicts checks3
                    let s1 := alloc.vec.Vec.deref index_levels
                    let (r6, input6) ←
                      inductive.declare_inductives input5 inds recursive result
                        s1
                    let r7 ←
                      core.result.Result.map_err
                        inductive.generate_nested.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                        r6 (input6, inds, ctors, restored)
                    match r7 with
                    | core.result.Result.Ok _ =>
                      let (r8, input7, checks5) ←
                        inductive.Nested.check_original_ctors nested input6
                          checks4 inds ctors result
                      let r9 ←
                        core.result.Result.map_err
                          inductive.generate_nested.closure_3.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                          r8 (input7, inds, ctors, restored)
                      match r9 with
                      | core.result.Result.Ok _ =>
                        let (r10, input8, checks6) ←
                          inductive.Nested.check_occurrences nested input7
                            checks5
                        let r11 ←
                          core.result.Result.map_err
                            inductive.generate_nested.closure_4.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                            r10 (input8, inds, ctors, restored)
                        match r11 with
                        | core.result.Result.Ok _ =>
                          let i ← Slice.index_usize inds 0#usize
                          let (r12, input9) ←
                            inductive.declare_constructors input8 ctors
                              i.params
                          let r13 ←
                            core.result.Result.map_err
                              inductive.generate_nested.closure_5.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                              r12 (input9, inds, ctors, restored)
                          match r13 with
                          | core.result.Result.Ok _ =>
                            let a ← parse.views.Input.context input9
                            let c1 ← lift (alloc.sync.Arc.deref a)
                            let known ← synthetic.Context.impl.known c1
                            let s2 := alloc.vec.Vec.deref restored
                            let r14 ←
                              inductive.dependencies.check input9 known inds
                                ctors s2
                            let r15 ←
                              core.result.Result.map_err
                                inductive.generate_nested.closure_6.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                r14 (input9, inds, ctors, restored)
                            match r15 with
                            | core.result.Result.Ok _ =>
                              let s3 := alloc.vec.Vec.deref restored
                              let v ← inductive.without_rules s3
                              let s4 := alloc.vec.Vec.deref v
                              let (r16, input10) ← inductive.declare input9 s4
                              let r17 ←
                                core.result.Result.map_err
                                  inductive.generate_nested.closure_7.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                  r16 (input10, inds, ctors, restored)
                              match r17 with
                              | core.result.Result.Ok _ =>
                                let s5 := alloc.vec.Vec.deref restored
                                let (r18, input11, checks7) ←
                                  inductive.check_all_restored input10 checks6
                                    s5
                                let r19 ←
                                  core.result.Result.map_err
                                    inductive.generate_nested.closure_8.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                    r18 (input11, inds, ctors, restored)
                                match r19 with
                                | core.result.Result.Ok _ =>
                                  let s6 := alloc.vec.Vec.deref restored
                                  let (r20, input12, checks8) ←
                                    inductive.check_computation_rules input11
                                      checks7 s6
                                  let r21 ←
                                    core.result.Result.map_err
                                      inductive.generate_nested.closure_9.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                                      r20 (input12, inds, ctors, restored)
                                  match r21 with
                                  | core.result.Result.Ok _ =>
                                    let s7 := alloc.vec.Vec.deref restored
                                    let (input13, checks9) ←
                                      inductive.install_rules input12 checks8
                                        s7
                                    Result.ok (core.result.Result.Ok (restored,
                                      recursive, reflexive, nnested, result,
                                      index_levels), input13, checks9)
                                  | core.result.Result.Err e =>
                                    Result.ok (core.result.Result.Err e, input12,
                                      checks8)
                                | core.result.Result.Err e =>
                                  Result.ok (core.result.Result.Err e, input11,
                                    checks7)
                              | core.result.Result.Err e =>
                                Result.ok (core.result.Result.Err e, input10, checks6)
                            | core.result.Result.Err e =>
                              Result.ok (core.result.Result.Err e, input9, checks6)
                          | core.result.Result.Err e =>
                            Result.ok (core.result.Result.Err e, input9, checks6)
                        | core.result.Result.Err e =>
                          Result.ok (core.result.Result.Err e, input8, checks6)
                      | core.result.Result.Err e =>
                        Result.ok (core.result.Result.Err e, input7, checks5)
                    | core.result.Result.Err e =>
                      Result.ok (core.result.Result.Err e, input6, checks4)
                  | core.result.Result.Err e =>
                    let (checks3, _, _, _, _, _) := c
                    Result.ok (core.result.Result.Err e, input5, checks3)
                | core.result.Result.Err e =>
                  let (checks3, _, _, _, _, _) := c
                  Result.ok (core.result.Result.Err e, input4, checks3)
              | core.result.Result.Err e =>
                Result.ok (core.result.Result.Err e, input3, checks2)
          | Sum.inr t => Result.ok t
        | core.result.Result.Err e =>
          Result.ok (core.result.Result.Err e, input2, checks1)
      | core.result.Result.Err e =>
        Result.ok (core.result.Result.Err e, input2, checks1)
    | core.result.Result.Err e =>
      Result.ok (core.result.Result.Err e, input1, checks1)
  else
    let (r, input1, checks1) ←
      inductive.generate input checks inds ctors recnames
    match r with
    | core.result.Result.Ok val =>
      let (generated, recursive, reflexive, result, index_levels) := val
      Result.ok (core.result.Result.Ok (generated, recursive, reflexive, 0#usize,
        result, index_levels), input1, checks1)
    | core.result.Result.Err e =>
      Result.ok (core.result.Result.Err e, input1, checks1)

/-- Extraction pin: at `deviceReply`, `generateNestedReply` equals `inductive.generate_nested`
verbatim for every `records : inductive.BlockRecords` (by unfolding and
`with_saved_decls_gen_aux_eq_deviceReply`). -/
theorem generate_nested_eq_deviceReply
    (input : parse.Input) (checks : nbe.Store) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (recnames : Slice Std.U32)
    (records : inductive.BlockRecords) :
    generateNestedReply deviceReply input checks inds ctors recnames records =
      inductive.generate_nested input checks inds ctors recnames records := by
  sorry

/-- Body-level `generate_nested` (`.Generated` route, both `Arc::get_mut` branches under
`ArcReplyOK`): runs auxiliary generation under `withSavedDeclsGenAuxReply` and `check_zero_rank`,
preserving `ArenasExtend` and `IndFailCore` on both `Ok` and `Err`. -/
theorem inductive_generate_nested_body_frame {reply : env.Environment → DeclMapReply}
    {s₀ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {r : core.result.Result
      ((alloc.vec.Vec env.Decl) × Bool × Bool × Usize × U32 × (alloc.vec.Vec U32))
      (error_ast.Error error.Diagnostic)}
    {ds : List env.Decl} (hinv : BlockStageInv s₀ k g ctr ds s checks)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hfresh : (∀ ind ∈ inds.val, FreshOfAccepted k s ind.d.«name») ∧
      (∀ c ∈ ctors.val, FreshOfAccepted k s c.d.«name») ∧
      (∀ n ∈ recnames.val, FreshOfAccepted k s n))
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : generateNestedReply reply s checks inds ctors recnames .Generated =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names ∧
    (∀ recs rec refl nst res idx, r = .Ok (recs, rec, refl, nst, res, idx) →
      (∀ d ∈ recs.val, DeclNamesIn (arenaLen s'.env.names) d ∧ DeclHandlesIn s'.t d) ∧
      res.val < arenaLen s'.t.u.levels ∧
      ∀ lv ∈ idx.val, lv.val < arenaLen s'.t.u.levels) := by
  sorry

/-- Verbatim body-level extraction of `inductive.check_block_with_store` (`Funs.lean:83424-83580`)
with only `inductive.generate_nested` replaced by `generateNestedReply reply`. -/
def checkBlockWithStoreReply (reply : env.Environment → DeclMapReply) (input : parse.Input)
    (checks : nbe.Store) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
    (header : inductive.BlockHeader) (recursors : inductive.BlockRecords) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input × nbe.Store) := do
  let s := alloc.vec.Vec.deref inds
  let s1 := alloc.vec.Vec.deref ctors
  let r ← inductive.check_block_closed input s s1 recursors
  match r with
  | core.result.Result.Ok _ =>
    let s2 := alloc.vec.Vec.deref inds
    let s3 := alloc.vec.Vec.deref ctors
    let (r1, input1) ← inductive.check_block_literals input s2 s3 recursors
    match r1 with
    | core.result.Result.Ok _ =>
      let s4 : _root_.Sum (_ × inductive.BlockRecords × _) ((core.result.Result
        Unit (error_ast.Error error.Diagnostic)) × _ × _) ←
        match recursors with
        | inductive.BlockRecords.Generated =>
          do
          let s5 := alloc.vec.Vec.deref inds
          let s6 := alloc.vec.Vec.deref ctors
          let s7 ← lift (Array.to_slice (Std.Array.empty inductive.Rec))
          let r2 ← inductive.reserve_names input1 s5 s6 s7
          match r2 with
          | core.result.Result.Ok val =>
            Result.ok (Sum.inl (input1, inductive.BlockRecords.Generated, val))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e, input1, checks))
        | inductive.BlockRecords.Export recs =>
          do
          let s5 := alloc.vec.Vec.deref inds
          let s6 := alloc.vec.Vec.deref ctors
          let s7 := alloc.vec.Vec.deref recs
          let r2 ← inductive.reserve_names input1 s5 s6 s7
          match r2 with
          | core.result.Result.Ok val => Result.ok (Sum.inl (input1, recursors, val))
          | core.result.Result.Err e =>
            Result.ok (Sum.inr (core.result.Result.Err e, input1, checks))
      match s4 with
      | Sum.inl t =>
        let (input2, recursors1, used) := t
        let i ←
          alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice
            inductive.Ind) inds 0#usize
        let s5 := alloc.vec.Vec.deref inds
        let s6 := alloc.vec.Vec.deref header.ps
        let s7 := alloc.vec.Vec.deref header.names
        let r2 ← inductive.check_ind_metadata s5 header.np s6 s7 i.d.unsafe_
        match r2 with
        | core.result.Result.Ok _ =>
          let s8 := alloc.vec.Vec.deref ctors
          let s9 := alloc.vec.Vec.deref header.ps
          let s10 := alloc.vec.Vec.deref header.names
          let s11 := alloc.vec.Vec.deref header.levels
          let r3 ←
            inductive.check_ctor_params input2 s8 s9 header.np s10 s11
              i.d.unsafe_
          match r3 with
          | core.result.Result.Ok _ =>
            let s12 := alloc.vec.Vec.deref inds
            let s13 := alloc.vec.Vec.deref ctors
            let r4 ← inductive.reject_block_nested_names input2 s12 s13
            match r4 with
            | core.result.Result.Ok _ =>
              let s14 := alloc.vec.Vec.deref header.names
              let (recnames, input3) ←
                inductive.reserved_recursor_names input2 s14
              let s15 := alloc.vec.Vec.deref recnames
              let s16 := alloc.vec.Vec.deref header.names
              let s17 := alloc.vec.Vec.deref ctors
              let r5 ← inductive.check_recursor_names input3 s15 s16 s17
              match r5 with
              | core.result.Result.Ok _ =>
                let s18 := alloc.vec.Vec.deref inds
                let s19 := alloc.vec.Vec.deref ctors
                let s20 := alloc.vec.Vec.deref recnames
                let (r6, input4, checks1) ←
                  generateNestedReply reply input3 checks s18 s19 s20
                    recursors1
                match r6 with
                | core.result.Result.Ok val =>
                  let (generated, recursive, reflexive, nested, result,
                    index_levels) :=
                    val
                  match recursors1 with
                  | inductive.BlockRecords.Generated =>
                    let iter ←
                      SharedAVec.Insts.CoreIterTraitsCollectIntoIteratorSharedATIter.into_iter
                        alloc.alloc.Global generated
                    let used1 ← inductive.check_block_with_store_loop iter used
                    let s21 := alloc.vec.Vec.deref inds
                    let s22 := alloc.vec.Vec.deref index_levels
                    let input5 ←
                      inductive.install_inductive_metadata input4 s21 recursive
                        reflexive nested result s22
                    let (r7, input6) ← inductive.validate_all input5 used1
                    let r8 ←
                      core.result.Result.map_err
                        inductive.check_block_with_store.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                        r7 (input6, inds, ctors, generated)
                    Result.ok (r8, input6, checks1)
                  | inductive.BlockRecords.Export recs =>
                    let s21 := alloc.vec.Vec.deref inds
                    let i1 ← core.slice.Slice.iter s21
                    let (b, _) ←
                      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
                        inductive.check_block_with_store.closure.Insts.CoreOpsFunctionFnMutTupleShared0IndBool
                        i1 (recursive, reflexive)
                    if b
                    then
                      let s22 := alloc.vec.Vec.deref inds
                      let s23 := alloc.vec.Vec.deref ctors
                      let s24 := alloc.vec.Vec.deref generated
                      let e ←
                        core.convert.IntoFrom.into
                          error_ast.ErrorDiagnostic.Insts.CoreConvertFromShared0Str
                          (toStr "recursion metadata mismatch")
                      let e1 ← inductive.package_error input4 s22 s23 s24 e
                      Result.ok (core.result.Result.Err e1, input4, checks1)
                    else
                      let s22 := alloc.vec.Vec.deref recs
                      let s23 := alloc.vec.Vec.deref generated
                      let s24 := alloc.vec.Vec.deref header.names
                      let (r7, input5) ←
                        inductive.verify_recs input4 s22 s23 s24
                      let r8 ←
                        core.result.Result.map_err
                          inductive.check_block_with_store.closure_1.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                          r7 (input5, inds, ctors, generated)
                      match r8 with
                      | core.result.Result.Ok _ =>
                        let s25 := alloc.vec.Vec.deref inds
                        let s26 := alloc.vec.Vec.deref index_levels
                        let input6 ←
                          inductive.install_inductive_metadata input5 s25
                            recursive reflexive nested result s26
                        let (r9, input7) ← inductive.validate_all input6 used
                        let r10 ←
                          core.result.Result.map_err
                            inductive.check_block_with_store.closure_2.Insts.CoreOpsFunctionFnOnceTupleErrorDiagnosticErrorDiagnostic
                            r9 (input7, inds, ctors, generated)
                        Result.ok (r10, input7, checks1)
                      | core.result.Result.Err _ => Result.ok (r8, input5, checks1)
                | core.result.Result.Err e =>
                  Result.ok (core.result.Result.Err e, input4, checks1)
              | core.result.Result.Err _ => Result.ok (r5, input3, checks)
            | core.result.Result.Err _ => Result.ok (r4, input2, checks)
          | core.result.Result.Err _ => Result.ok (r3, input2, checks)
        | core.result.Result.Err _ => Result.ok (r2, input2, checks)
      | Sum.inr t => Result.ok t
    | core.result.Result.Err _ => Result.ok (r1, input1, checks)
  | core.result.Result.Err _ => Result.ok (r, input, checks)

/-- Extraction pin: at `deviceReply`, `checkBlockWithStoreReply` equals
`inductive.check_block_with_store` verbatim for every `recursors : inductive.BlockRecords`
(by unfolding and `generate_nested_eq_deviceReply`). -/
theorem check_block_with_store_eq_deviceReply
    (input : parse.Input) (checks : nbe.Store) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (recursors : inductive.BlockRecords) :
    checkBlockWithStoreReply deviceReply input checks inds ctors header recursors =
      inductive.check_block_with_store input checks inds ctors header recursors := by
  sorry

/-- Verbatim body-level extraction of `inductive.check_block` (`Funs.lean:83582-83593`) with only
`inductive.check_block_with_store` replaced by `checkBlockWithStoreReply reply`. -/
def checkBlockReply (reply : env.Environment → DeclMapReply) (input : parse.Input)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
    (header : inductive.BlockHeader) (recursors : inductive.BlockRecords) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) × parse.Input) := do
  let (checks, input1) ← parse.Input.take_package_store input
  let (result, input2, checks1) ←
    checkBlockWithStoreReply reply input1 checks inds ctors header recursors
  let input3 ← parse.Input.return_package_verdicts input2 checks1
  Result.ok (result, input3)

/-- Extraction pin: at `deviceReply`, `checkBlockReply` equals `inductive.check_block` verbatim
for every `recursors : inductive.BlockRecords` (by unfolding and
`check_block_with_store_eq_deviceReply`). -/
theorem check_block_eq_deviceReply
    (input : parse.Input) (inds : alloc.vec.Vec inductive.Ind)
    (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (recursors : inductive.BlockRecords) :
    checkBlockReply deviceReply input inds ctors header recursors =
      inductive.check_block input inds ctors header recursors := by
  sorry

/-- Body-level `check_block_with_store` (`.Generated` route, both `Arc::get_mut` branches), m3 §1.6: from the
package store taken from a represented input, S0 either refuses with the failed core or is accepted and establishes the §2.4 stage invariant,
from which `inductive_generate_nested_body_frame`, `install_inductive_metadata_frame` and `validate_all_frame`
preserve `ArenasExtend`, `IndFailCore` and `StorePhysOK` on every result. -/
theorem check_block_with_store_body_frame {reply : env.Environment → DeclMapReply}
    {s₀ s₁ s s' : parse.Input} {checks checks' : nbe.Store}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hext₀ : ArenasExtend s₀ s₁) (hrep : Rep s₁ k g ctr)
    (htake : parse.Input.take_package_store s₁ = .ok (checks, s))
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : checkBlockWithStoreReply reply s checks inds ctors header .Generated =
      .ok (r, s', checks')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' ∧ StorePhysOK checks' s'.t.scope s'.env.names := by
  sorry

/-- Body-level `check_block` (`.Generated` route, both `Arc::get_mut` branches): wraps
`check_block_with_store_body_frame` with `take_package_store_frame` and
`return_package_verdicts_frame`. -/
theorem inductive_check_block_body_frame {reply : env.Environment → DeclMapReply}
    {s₀ s s' : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hext₀ : ArenasExtend s₀ s) (hrep : Rep s k g ctr)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : checkBlockReply reply s inds ctors header .Generated = .ok (r, s')) :
    ArenasExtend s s' ∧ IndFailCore s₀ k g ctr s' := by
  unfold checkBlockReply at hcall
  obtain ⟨⟨checks, taken⟩, htake, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨result, checked, checks'⟩, hcheck, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨returned, hreturn, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hcall)
  have hcore := IndFailCore.of_rep_extend hext₀ hrep
  obtain ⟨hext, _, henv, hcore₁, _⟩ := take_package_store_frame hcore htake
  obtain ⟨_, hphys, _, _, _⟩ := hcore.2.2
  obtain ⟨_, hphys₁, _, _, _⟩ := hcore₁.2.2
  have termsLe : termLen s.t.scope ≤ termLen taken.t.scope :=
    arenaLen_le_of_extends hphys.terms.store.terms.store.packed
      hphys₁.terms.store.terms.store.packed hext.2.2.1.packed
  have levelsLe : arenaLen s.t.u.levels ≤ arenaLen taken.t.u.levels :=
    arenaLen_le_of_extends hphys.terms.levels.mem hphys₁.terms.levels.mem hext.2.2.2.1
  have handles (d : env.Decl) (hd : DeclHandlesIn s.t d) : DeclHandlesIn taken.t d := by
    refine ⟨Nat.lt_of_lt_of_le hd.1 termsLe, ?_⟩
    have hk := hd.2
    cases hknd : d.kind <;> simp only [hknd] at hk ⊢
    all_goals first
      | exact True.intro
      | exact Nat.lt_of_lt_of_le hk termsLe
      | exact ⟨Nat.lt_of_lt_of_le hk.1 levelsLe, Nat.lt_of_lt_of_le hk.2 levelsLe⟩
      | exact fun rule mem => Nat.lt_of_lt_of_le (hk rule mem) termsLe
  have hwf₁ : BlockInputsWF taken inds.val ctors.val := by
    refine ⟨fun ind mem => ?_, fun ctor mem => ?_⟩
    · obtain ⟨handle, bound⟩ := hwf.1 ind mem
      exact ⟨handles ind.d handle, by simpa only [henv] using bound⟩
    · obtain ⟨handle, bound⟩ := hwf.2 ctor mem
      exact ⟨handles ctor.d handle, by simpa only [henv] using bound⟩
  have hhdr₁ : BlockHeaderWF taken header := by
    refine ⟨?_, ?_, fun lv mem => Nat.lt_of_lt_of_le (hhdr.2.2 lv mem) levelsLe⟩
    · simpa only [henv] using hhdr.1
    · simpa only [henv] using hhdr.2.1
  obtain ⟨hext₁, hcore₂, _⟩ :=
    check_block_with_store_body_frame hext₀ hrep htake hwf₁ hhdr₁ hreply hcheck
  obtain ⟨rfl, hcore₃⟩ := return_package_verdicts_frame hcore₂ hreturn
  exact ⟨Layered.Sim.ArenasExtend.trans hext hext₁, hcore₃⟩

/-- §2.6 body-level unsafe inductive blocks (`.Generated` route, both `Arc::get_mut` branches):
produces `Model.RowsOf` (via `BlockUnsafeLayout`, with `ReservedOK`, row flags, `nst`, and
recursor names `T.rec` / `T₀.rec_{a+1}`) and vacuous `Model.Checks` without constructing `BlockSyn`. -/
theorem inductive_unsafe_block_body_sim {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hunsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = false)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-! ### §2.9 `RefsInCone` decomposition for safe inductive blocks (`stateful-layer-m3-inductive.md`) -/

/-- A name is cone-reachable from `d.mentions ++ sp` in `logical before`, or is a stage row of the
block (`blockHeads`) or a private auxiliary head (`privHeads`). -/
def ConeReachable (before : List Model.Entry) (d : Model.Decl) (sp : List Model.Name)
    (blockHeads privHeads : List Model.Name) (n : Model.Name) : Prop :=
  n ∈ blockHeads ∨ n ∈ privHeads ∨ n ∈ d.mentions ∨ n ∈ sp ∨
    ∃ r ∈ Model.cone sp before d List.nil, r.name = n

/-- All 14 optional name slots of `nbe.Known` (`Types.lean:337-351`). -/
def Known.slots (known : nbe.Known) : List (Option U32) :=
  [known.nat, known.nat_zero, known.nat_succ, known.string, known.string_of_list,
   known.char_, known.char_of_nat, known.list, known.list_nil, known.list_cons,
   known.bool_true, known.bool_false, known.eager_reduce, known.and]

/-- Every populated slot of `known : nbe.Known` denotes a `ConeReachable` name. -/
def KnownConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (known : nbe.Known) : Prop :=
  ∀ opt ∈ Known.slots known, ∀ h, opt = some h →
    ∃ nm, DenotesName s h nm ∧ ConeReachable before d sp blockHeads privHeads nm

/-- Every populated slot of `ctx.known` and `ctx.names` denotes a `ConeReachable` name. -/
def ContextConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (ctx : synthetic.Context) : Prop :=
  KnownConeClosed s before d sp blockHeads privHeads ctx.known ∧
  ∀ opt ∈ ctx.names.val, ∀ h, opt = some h →
    ∃ nm, DenotesName s h nm ∧ ConeReachable before d sp blockHeads privHeads nm

/-- Shared row-table cone closure (matching every `Row.refs` edge the engine or `dependencies::check`
reads: `raw.ty`, safe `.Definition` values, `.Inductive` `ctors`/`all`, `.Constructor` `parent`,
and `.Recursor` `ind`/`rule.ctor`/`rule.rhs`). -/
def RowsConeClosed (s : parse.Input) (rows : U32 → Option env.Decl)
    (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) : Prop :=
  ∀ n raw nm, rows n = some raw → DenotesName s n nm →
    ConeReachable before d sp blockHeads privHeads nm →
    (∀ tm, DenotesTerm s raw.ty tm →
      ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ val h, raw.kind = .Definition val h → raw.unsafe_ = false → raw.«partial» = false →
      ∀ tm, DenotesTerm s val tm →
        ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ ps ix ctors rec refl nst all res idx,
      raw.kind = .Inductive ps ix ctors rec refl nst all res idx →
      (∀ c ∈ ctors.val, ∃ m, DenotesName s c m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
      (∀ a ∈ all.val, ∃ m, DenotesName s a m ∧ ConeReachable before d sp blockHeads privHeads m)) ∧
    (∀ parent ps flds, raw.kind = .Constructor parent ps flds →
      ∃ m, DenotesName s parent m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
    (∀ ps ix mt mn rules rk ind, raw.kind = .Recursor ps ix mt mn rules rk ind →
      (∃ m, DenotesName s ind m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
      ∀ rl ∈ rules.val,
        (∃ m, DenotesName s rl.ctor m ∧ ConeReachable before d sp blockHeads privHeads m) ∧
        ∀ tm, DenotesTerm s rl.rhs tm →
          ∀ m ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads m)

/-- Value-level and local-let cone closure inside `nbe::Store`:
- every `Name` and `Expr` stored in `st.vals` (neutral `Const`/`Proj` heads, both `dom` and `body`
  of `Lam`/`Pi`, `body` of `LamType`, and the `Expr` of `Str`) mentions only `ConeReachable` names;
- every raw let-value `loc.value = some val` in `st.locals` (`nbe.rs:510-516, 4081-4085`) mentions
  only `ConeReachable` names.
(`Slot.whnf_or_domain` and `Slot.red` are `V` indices pointing back into `st.vals`; `Sort` carries
a level and `Nat` indexes `st.nats`.) -/
def StoreConeClosed (s : parse.Input) (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (st : nbe.Store) : Prop :=
  (∀ (i : Nat) (slot : nbe.Slot), st.vals.val[i]? = some slot → match slot.val with
    | .Neutral (.Const n _ _) _ | .Neutral (.Proj n _ _) _ =>
      ∃ nm, DenotesName s n nm ∧ ConeReachable before d sp blockHeads privHeads nm
    | .Lam dom _ body | .Pi dom _ body =>
      (∀ tm, DenotesTerm s dom tm →
        ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
      (∀ tm, DenotesTerm s body tm →
        ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm)
    | .LamType _ _ body | .Str body =>
      ∀ tm, DenotesTerm s body tm →
        ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm
    | _ => True) ∧
  (∀ loc ∈ st.locals.val, ∀ val, loc.value = some val →
    ∀ tm, DenotesTerm s val tm →
      ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm)

/-- Active engine context (`en.env = s.env`, `en.locals`, `RowsConeClosed`, `en.known`,
`en.context`, and resolved spellings in `sp`) stays within `ConeReachable` so unfolding
definitions, locals, projections (`projection_type`/`k_constructor`/`reducible_structure`),
ι-rules, or literal/native names never escapes the cone. -/
def EngineConeClosed (s : parse.Input) (rows : U32 → Option env.Decl)
    (before : List Model.Entry) (d : Model.Decl)
    (sp blockHeads privHeads : List Model.Name) (en : nbe.Engine) : Prop :=
  en.env = s.env ∧
  en.context.live = false ∧
  (∀ loc ∈ en.locals.val, ∀ tm, DenotesTerm { s with t := en.t } loc.1 tm →
    ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
  (∀ loc ∈ en.locals.val, ∀ val, loc.2 = some val → ∀ tm, DenotesTerm { s with t := en.t } val tm →
    ∀ nm ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads nm) ∧
  RowsConeClosed { s with t := en.t } rows before d sp blockHeads privHeads ∧
  KnownConeClosed s before d sp blockHeads privHeads en.known ∧
  ContextConeClosed s before d sp blockHeads privHeads en.context ∧
  (∀ n nm, DenotesName s n nm →
    (∃ r, rows n = some r ∧ nm ∈ Model.spelledNames) →
    nm ∈ sp ∨ nm ∈ blockHeads ∨ nm ∈ privHeads)

/-- §2.9 item 2a (`Proof.Core.induct`): core `Engine` evaluation preserves `StoreConeClosed`
whenever every constant in the input term, active `en.locals`, active `rows`, `en.known`,
`en.context`, and resolved context spellings `sp` is `ConeReachable` (valid both outside and inside
`with_saved_decls`, requiring no `Rep`). -/
theorem core_preserves_storeConeClosed {s : parse.Input} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {envId : nbe.EnvId} {e : U32} {tm : Model.Term}
    {r : core.result.Result nbe.V nbe.Fail}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows en)
    (hden : DenotesTerm { s with t := en.t } e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads en)
    (hst : StoreConeClosed { s with t := en.t } before d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.eval en envId e = .ok (r, en')) :
    StoreConeClosed { s with t := en'.t } before d sp blockHeads privHeads en'.s := by
  sorry

/-- §2.9 item 2b (`Proof.Quote` induct): quoting any value from a `StoreConeClosed` store emits
a term whose constant mentions all satisfy `ConeReachable`. -/
theorem quote_preserves_coneReachable {s : parse.Input} {rows : U32 → Option env.Decl}
    {en en' : nbe.Engine} {v : nbe.V} {out : U32} {outTm : Model.Term}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows en)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads en)
    (hst : StoreConeClosed { s with t := en.t } before d sp blockHeads privHeads en.s)
    (hcall : nbe.Engine.quote en v = .ok (.Ok out, en'))
    (hden : DenotesTerm { s with t := en'.t } out outTm) :
    ∀ n ∈ outTm.mentions, ConeReachable before d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2c (`check.Checker.whnf` footprint): WHNF preserves `StoreConeClosed` and emits a
term whose constant mentions all stay inside `ConeReachable`. -/
theorem checker_whnf_cone_reachable {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e out : U32} {tm outTm : Model.Term}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows ck.en)
    (hden : DenotesTerm { s with t := ck.en.t } e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads ck.en)
    (hst : StoreConeClosed { s with t := ck.en.t } before d sp blockHeads privHeads ck.en.s)
    (hcall : check.Checker.whnf ck e = .ok (.Ok out, ck'))
    (hout : DenotesTerm { s with t := ck'.en.t } out outTm) :
    StoreConeClosed { s with t := ck'.en.t } before d sp blockHeads privHeads ck'.en.s ∧
    ∀ n ∈ outTm.mentions, ConeReachable before d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2d (`check.Checker.infer` footprint): type inference preserves `StoreConeClosed` and
emits a type whose constant mentions all stay inside `ConeReachable`. -/
theorem checker_infer_cone_reachable {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {e out : U32} {chk : Bool} {tm outTm : Model.Term}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (hp : EnginePhysOK rows ck.en)
    (hden : DenotesTerm { s with t := ck.en.t } e tm)
    (hin : ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hen : EngineConeClosed s rows before d sp blockHeads privHeads ck.en)
    (hst : StoreConeClosed { s with t := ck.en.t } before d sp blockHeads privHeads ck.en.s)
    (hcall : check.Checker.infer ck e chk = .ok (.Ok out, ck'))
    (hout : DenotesTerm { s with t := ck'.en.t } out outTm) :
    StoreConeClosed { s with t := ck'.en.t } before d sp blockHeads privHeads ck'.en.s ∧
    ∀ n ∈ outTm.mentions, ConeReachable before d sp blockHeads privHeads n := by
  sorry

/-- §2.9 item 2 (set-level glue): any output whose mentions fall in `sp`, an input term, or the
cone stays in `ConeReachable`. -/
theorem engine_output_cone_reachable {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    {inputs : List Model.Term} {out : Model.Term}
    (_hrep : Rep s k g ctr)
    (hin : ∀ t ∈ inputs, ∀ n ∈ t.mentions, ConeReachable k.entries d sp blockHeads privHeads n)
    (hfoot : ∀ n ∈ out.mentions, n ∈ sp ∨ (∃ t ∈ inputs, n ∈ t.mentions) ∨
      ∃ r ∈ Model.cone sp k.entries d List.nil, r.name = n) :
    ∀ n ∈ out.mentions, ConeReachable k.entries d sp blockHeads privHeads n := by
  intro n hn
  rcases hfoot n hn with hsp | ⟨t, ht, hnt⟩ | hcone
  · exact Or.inr (Or.inr (Or.inr (Or.inl hsp)))
  · exact hin t ht n hnt
  · exact Or.inr (Or.inr (Or.inr (Or.inr hcone)))

/-- §2.9 item 4: every container former and constructor head recorded for a nested occurrence is
reached along `Row.refs` from the constructor type after `expose_head`, so its former, constructors,
and expanded roots stay inside `ConeReachable`. -/
theorem nested_container_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {cFormer : Model.Name} {rF : Model.Row}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (hc : ConeReachable before d sp blockHeads privHeads cFormer)
    (hmem : rF ∈ Model.logical before) (hname : rF.name = cFormer) :
    ∀ n ∈ rF.refs, ConeReachable before d sp blockHeads privHeads n := by
  have hrF : rF ∈ Model.cone sp before d List.nil := by
    have ⟨hnb, hnp⟩ := hdisj rF hmem
    rcases hc with hb | hp | hm | hsp | ⟨r, hr, hrn⟩
    · exact absurd (hname ▸ hb) hnb
    · exact absurd (hname ▸ hp) hnp
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hm])
    · exact Model.mem_cone_of_seed hmem (by simp [hname, hsp])
    · obtain ⟨_, hrS⟩ := Model.mem_cone_iff.mp hr
      exact Model.mem_cone_iff.mpr ⟨hmem, by rw [hname, ← hrn]; exact hrS⟩
  intro n hn
  obtain ⟨r', hr'mem, hr'n⟩ := hclosed rF hmem n hn
  have hr'cone : r' ∈ Model.cone sp before d List.nil :=
    Model.cone_closed_refs hrF (by rw [hr'n]; exact hn) hr'mem
  exact Or.inr (Or.inr (Or.inr (Or.inr ⟨r', hr'cone, hr'n⟩)))

/-- §2.9 item 3 (set-level glue): one step whose new mentions come from `r.refs` of a row named in
`t` preserves `ConeReachable`. -/
theorem expose_head_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp blockHeads privHeads : List Model.Name} {t t' : Model.Term}
    (hdisj : ∀ r ∈ Model.logical before, r.name ∉ blockHeads ∧ r.name ∉ privHeads)
    (hclosed : ∀ r ∈ Model.logical before, ∀ n ∈ r.refs, ∃ r' ∈ Model.logical before, r'.name = n)
    (ht : ∀ n ∈ t.mentions, ConeReachable before d sp blockHeads privHeads n)
    (hstep : ∀ n ∈ t'.mentions, n ∈ t.mentions ∨
      ∃ r ∈ Model.logical before, r.name ∈ t.mentions ∧ n ∈ r.refs) :
    ∀ n ∈ t'.mentions, ConeReachable before d sp blockHeads privHeads n := by
  intro n hn
  rcases hstep n hn with hm | ⟨r, hrmem, hrt, hrn⟩
  · exact ht n hm
  · exact nested_container_cone_reachable hdisj hclosed (ht r.name hrt) hrmem rfl n hrn

/-- §2.9 item 3a (`inductive.expose_head` kernel footprint): unfolding a safe non-partial
definition head introduces only names from that definition row's `refs` (valid inside
`check_ctors` and `with_saved_decls`, requiring no `Rep`). -/
theorem expose_head_footprint {s : parse.Input} {k : Model.K}
    {rows : U32 → Option env.Decl} {ck ck' : check.Checker}
    {e e' : U32} {t t' : Model.Term}
    (hp : EnginePhysOK rows ck.en)
    (henv : ck.en.env = s.env)
    (hrows : ∀ n raw val hints, rows n = some raw → raw.kind = .Definition val hints →
      raw.unsafe_ = false → raw.«partial» = false →
      ∃ r ∈ Model.logical k.entries, DenotesRow { s with t := ck.en.t } raw r)
    (hden : DenotesTerm { s with t := ck.en.t } e t)
    (hcall : inductive.expose_head ck e = .ok (some e', ck'))
    (hden' : DenotesTerm { s with t := ck'.en.t } e' t') :
    ∀ n ∈ t'.mentions, n ∈ t.mentions ∨
      ∃ r ∈ Model.logical k.entries, r.name ∈ t.mentions ∧ n ∈ r.refs := by
  sorry

/-- §2.9 item 3b (`inductive.unannotated` kernel footprint): stripping unary/binary gadget
applications returns a subterm of `ty`, introducing no new constant names. -/
theorem unannotated_footprint {s : parse.Input} {rows : U32 → Option env.Decl}
    {ck ck' : check.Checker} {ty e' : U32} {t t' : Model.Term}
    (hp : EnginePhysOK rows ck.en)
    (hden : DenotesTerm { s with t := ck.en.t } ty t)
    (hcall : inductive.unannotated ck ty = .ok (e', ck'))
    (hden' : DenotesTerm { s with t := ck'.en.t } e' t') :
    ∀ n ∈ t'.mentions, n ∈ t.mentions := by
  sorry

/-- §2.9 item 3c (`term.Terms.subst` kernel footprint): substituting `val` for bound 0 mentions
only constants already in `e` or `val`. -/
theorem subst_footprint {s : parse.Input} {t' : term.Terms} {e val out : U32}
    {tm valTm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm) (hv : DenotesTerm s val valTm)
    (hcall : term.Terms.subst s.t e val = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions ∨ n ∈ valTm.mentions := by
  sorry

/-- §2.9 item 3d (`term.Terms.instantiate_levels` kernel footprint): universe-level instantiation
does not alter constant names. -/
theorem instantiate_levels_footprint {s : parse.Input} {t' : term.Terms}
    {e out : U32} {ps us : Slice U32} {tm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm)
    (hcall : term.Terms.instantiate_levels s.t e ps us = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions := by
  sorry

/-- §2.9 item 3e (`term.Terms.abstract_free` kernel footprint): abstracting a free variable does
not introduce any constant name. -/
theorem abstract_free_footprint {s : parse.Input} {t' : term.Terms}
    {e var depth out : U32} {tm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm)
    (hcall : term.Terms.abstract_free s.t e var depth = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions := by
  sorry

/-- §2.9 item 3f (`term.Terms.abstract_range` kernel footprint): abstracting a free-variable range
does not introduce any constant name. -/
theorem abstract_range_footprint {s : parse.Input} {t' : term.Terms}
    {e lo hi out : U32} {tm outTm : Model.Term}
    (ht : TermsPhysOK s.t)
    (he : DenotesTerm s e tm)
    (hcall : term.Terms.abstract_range s.t e lo hi = .ok (out, t'))
    (hout : DenotesTerm { s with t := t' } out outTm) :
    ∀ n ∈ outTm.mentions, n ∈ tm.mentions := by
  sorry

/-- §2.9 item 5a (`inductive.generate_inner` kernel footprint, works both on the flat path and
inside `with_saved_decls` without `Unleased`): recursors generated for a block mention only names
in `ConeReachable` (block heads, private auxiliary heads when running on an expanded block,
`d.mentions`, `sp`, or `Model.cone`), and `StoreConeClosed` is preserved on `checks'`. -/
theorem generate_inner_cone_reachable {s s' : parse.Input} {checks checks' : nbe.Store}
    {rows : U32 → Option env.Decl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {recnames : Slice U32}
    {recs : alloc.vec.Vec env.Decl} {rec refl : Bool} {res : U32} {idx : alloc.vec.Vec U32}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (ht : TermsPhysOK s.t) (htn : TermNamesIn s.t s.env.names)
    (hrows : EnvRows s.env rows) (hen : EnvNamesIn rows (arenaLen s.env.names))
    (heh : EnvHandlesIn s.t rows) (hkeys : NameKeysOK s.env)
    (hctxNames : ContextNamesIn s.context s.env.names)
    (hctxDead : s.context.live = false)
    (hctxCone : ContextConeClosed s before d sp blockHeads privHeads s.context)
    (hstore : StorePhysOK checks s.t.scope s.env.names)
    (hstoreCone : StoreConeClosed s before d sp blockHeads privHeads checks)
    (hrowsCone : RowsConeClosed s rows before d sp blockHeads privHeads)
    (hsp : ∀ n nm, DenotesName s n nm →
      (∃ r, rows n = some r ∧ nm ∈ Model.spelledNames) →
      nm ∈ sp ∨ nm ∈ blockHeads ∨ nm ∈ privHeads)
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecn : ∀ n ∈ recnames.val, n.val < arenaLen s.env.names)
    (hindsReach : ∀ ind ∈ inds.val,
      (∃ nm, DenotesName s ind.d.«name» nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
      (∀ tm, DenotesTerm s ind.d.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n))
    (hctorsReach : ∀ c ∈ ctors.val,
      (∃ nm, DenotesName s c.d.«name» nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
      (∀ tm, DenotesTerm s c.d.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n))
    (hrecnReach : ∀ n ∈ recnames.val,
      ∃ nm, DenotesName s n nm ∧ ConeReachable before d sp blockHeads privHeads nm)
    (hcall : inductive.generate_inner s checks inds ctors recnames =
      .ok (.Ok (recs, rec, refl, res, idx), s', checks')) :
    StoreConeClosed s' before d sp blockHeads privHeads checks' ∧
    ∀ rd ∈ recs.val,
      (∀ tm, DenotesTerm s' rd.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        (∃ nm, DenotesName s' ind nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
        ∀ rl ∈ rules.val,
          (∃ nm, DenotesName s' rl.ctor nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
          ∀ tm, DenotesTerm s' rl.rhs tm →
            ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n) := by
  sorry

/-- §2.9 item 5b (`inductive.Nested.restore_recursors` kernel footprint): restoring auxiliary
recursors replaces every private auxiliary head via `nst.mapping`, `nst.ctor_mapping`, and `recmap`
with `ConeReachable` (with `privHeads = []`) targets and introduces no constant outside
`ConeReachable`. -/
theorem restore_recursors_cone_reachable {nst : inductive.Nested} {s s' : parse.Input}
    {generated restored : alloc.vec.Vec env.Decl}
    {recmap : Slice (U32 × U32)}
    {before : List Model.Entry} {d : Model.Decl} {sp blockHeads privHeads : List Model.Name}
    (ht : TermsPhysOK s.t) (htn : TermNamesIn s.t s.env.names) (hkeys : NameKeysOK s.env)
    (hnst : NestedWF nst s)
    (hmapReach : ∀ p ∈ nst.mapping.val,
      ∀ tm, DenotesTerm s p.2 tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads List.nil n)
    (hctorMapReach : ∀ p ∈ nst.ctor_mapping.val,
      ∃ nm, DenotesName s p.2.1 nm ∧ ConeReachable before d sp blockHeads List.nil nm)
    (hrm : ∀ p ∈ recmap.val, p.1.val < arenaLen s.env.names ∧ p.2.val < arenaLen s.env.names ∧
      ∃ nm, DenotesName s p.2 nm ∧ ConeReachable before d sp blockHeads List.nil nm)
    (hprivCovered : ∀ nm ∈ privHeads,
      (∃ p ∈ nst.mapping.val, DenotesName s p.1 nm) ∨
      (∃ p ∈ nst.ctor_mapping.val, DenotesName s p.1 nm) ∨
      (∃ p ∈ recmap.val, DenotesName s p.1 nm))
    (hgen : ∀ rd ∈ generated.val,
      DeclHandlesIn s.t rd ∧ DeclNamesIn (arenaLen s.env.names) rd ∧
      (∀ tm, DenotesTerm s rd.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        (∃ nm, DenotesName s ind nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
        ∀ rl ∈ rules.val,
          (∃ nm, DenotesName s rl.ctor nm ∧ ConeReachable before d sp blockHeads privHeads nm) ∧
          ∀ tm, DenotesTerm s rl.rhs tm →
            ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads privHeads n))
    (hcall : inductive.Nested.restore_recursors nst s generated recmap = .ok (.Ok restored, s')) :
    ∀ rd ∈ restored.val,
      (∀ tm, DenotesTerm s' rd.ty tm →
        ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads List.nil n) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        (∃ nm, DenotesName s' ind nm ∧ ConeReachable before d sp blockHeads List.nil nm) ∧
        ∀ rl ∈ rules.val,
          (∃ nm, DenotesName s' rl.ctor nm ∧ ConeReachable before d sp blockHeads List.nil nm) ∧
          ∀ tm, DenotesTerm s' rl.rhs tm →
            ∀ n ∈ tm.mentions, ConeReachable before d sp blockHeads List.nil n) := by
  sorry

/-- §2.9 item 5 (set-level glue): recursor rows whose `refs` stay in `ConeReachable` (with empty
`privHeads`) satisfy `Model.RefsInCone`. -/
theorem generate_restore_cone_reachable {before : List Model.Entry} {d : Model.Decl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hreach : ∀ r ∈ rs, ∀ n ∈ r.refs,
      ConeReachable before d sp (rs.map (·.name)) List.nil n) :
    Model.RefsInCone sp before d rs := by
  intro r hr n hn
  rcases hreach r hr n hn with hb | hp | hm | hsp | hcone
  · exact Or.inl hb
  · cases hp
  · exact Or.inr (Or.inl hm)
  · exact Or.inr (Or.inr (Or.inl hsp))
  · exact Or.inr (Or.inr (Or.inr hcone))

/-- §2.9 item 1 (`inductive.dependencies.check`, `inductive/dependencies.rs:220-310`): refuses
unless every constant name mentioned by `rd.ty` and every `rl.rhs` of every generated recursor
`rd ∈ recs` is a native/literal result name from `known` (in `sp`), a recursor name in `recs`, a
former or constructor name in `inds`/`ctors`, or reachable along `Row.refs` from `inds`/`ctors`
in `Model.cone`. -/
theorem inductive_dependencies_check_sound {s : parse.Input} {rows : U32 → Option env.Decl}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {known : nbe.Known} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recs : Slice env.Decl} {b : Model.BlockDecl} {sp blockHeads : List Model.Name}
    (hp : RepPhysFailed s rows) (hinv : Model.Inv k)
    (hdisj : ∀ r ∈ Model.logical k.entries, r.name ∉ blockHeads)
    (hrows : ∀ n raw, rows n = some raw →
      (∃ r ∈ Model.logical k.entries, DenotesRow s raw r) ∨
      (∃ ind ∈ inds.val, ind.d.«name» = n ∧ raw.ty = ind.d.ty ∧
        (raw.kind = .Axiom ∨
          ∃ ps ix cs rec refl nr all n1 n2, raw.kind = .Inductive ps ix cs rec refl nr all n1 n2 ∧
            cs.val = ind.ctors.val ∧ all.val = ind.all.val)) ∨
      (∃ c ∈ ctors.val, c.d.«name» = n ∧ raw.ty = c.d.ty ∧
        (raw.kind = .Axiom ∨ ∃ np nf, raw.kind = .Constructor c.induct np nf)))
    (hwf : BlockInputsWF s inds.val ctors.val)
    (hrecs : ∀ d ∈ recs.val, DeclHandlesIn s.t d ∧ DeclNamesIn (arenaLen s.env.names) d)
    (hheads : (∀ ind ∈ inds.val,
        (∃ nm, DenotesName s ind.d.«name» nm ∧ nm ∈ blockHeads) ∧
        (∀ h ∈ ind.ctors.val, ∃ c ∈ ctors.val, c.d.«name» = h) ∧
        (∀ h ∈ ind.all.val, ∃ ind' ∈ inds.val, ind'.d.«name» = h)) ∧
      (∀ c ∈ ctors.val,
        (∃ nm, DenotesName s c.d.«name» nm ∧ nm ∈ blockHeads) ∧
        (∃ ind ∈ inds.val, ind.d.«name» = c.induct)) ∧
      (∀ rd ∈ recs.val, ∃ nm, DenotesName s rd.«name» nm ∧ nm ∈ blockHeads))
    (hknown : ∀ opt ∈ ([known.nat, known.nat_zero, known.nat_succ, known.bool_true,
        known.bool_false, known.string_of_list, known.list_nil, known.char_,
        known.list_cons, known.char_of_nat] : List (Option U32)),
      ∀ h, opt = some h → ∃ nm, DenotesName s h nm ∧ (nm ∈ sp ∨ nm ∈ blockHeads))
    (hsp : ∀ n nm, DenotesName s n nm →
      (∃ r, rows n = some r ∧ nm ∈ Model.spelledNames) → nm ∈ sp ∨ nm ∈ blockHeads)
    (hquotPrereq : ∀ n qk raw, rows n = some raw → raw.kind = .Quot qk →
      (∀ pre h, strToUTF8? pre = some "Eq" →
        quotient.prerequisite_of s pre = .ok (some h) →
        ∃ nm, DenotesName s h nm ∧
          ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm) ∧
      (qk = "lift" ∨ qk = "ind" →
        ∀ pre h, strToUTF8? pre = some "Quot.mk" →
          quotient.prerequisite_of s pre = .ok (some h) →
          ∃ nm, DenotesName s h nm ∧
            ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm))
    (hblockMentions : (∀ ind ∈ inds.val, ∀ tm, DenotesTerm s ind.d.ty tm →
        ∀ nm ∈ tm.mentions, nm ∈ (Model.Decl.inductive b.params b.types).mentions) ∧
      (∀ c ∈ ctors.val, ∀ tm, DenotesTerm s c.d.ty tm →
        ∀ nm ∈ tm.mentions, nm ∈ (Model.Decl.inductive b.params b.types).mentions))
    (hcall : inductive.dependencies.check s known inds ctors recs = .ok (.Ok ())) :
    ∀ rd ∈ recs.val,
      (∀ tm, DenotesTerm s rd.ty tm →
        ∀ nm ∈ tm.mentions,
          ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm) ∧
      (∀ ps ix mt mn rules rk ind, rd.kind = .Recursor ps ix mt mn rules rk ind →
        ∀ rl ∈ rules.val, ∀ tm, DenotesTerm s rl.rhs tm →
          ∀ nm ∈ tm.mentions,
            ConeReachable k.entries (.inductive b.params b.types) sp blockHeads List.nil nm) := by
  sorry

/-- §2.9 full theorem: chains `inductive_dependencies_check_sound`, `core_preserves_storeConeClosed`,
`quote_preserves_coneReachable`, `checker_whnf_cone_reachable`, `checker_infer_cone_reachable`,
`expose_head_footprint`, `unannotated_footprint`, `subst_footprint`, `instantiate_levels_footprint`,
`abstract_free_footprint`, `abstract_range_footprint`, `generate_inner_cone_reachable`,
`restore_recursors_cone_reachable`, `nested_container_cone_reachable`, and
`generate_restore_cone_reachable` to establish `Model.RefsInCone sp k.entries d rs` for a safe
inductive block accepted by `checkBlockReply`.

Its `hchecks : Model.Checks sp k.entries (.inductive b.params b.types) rs` hypothesis is supplied
from the same `checkBlockReply` run by the safe-block simulation theorem (assembled once 1c's
`BlockRows` lands on this branch), and together with `add_typed_refs_in_cone` discharges
`inductive_add_typed_body_ok` in `Layered/Stateful/Declare.lean`. -/
theorem add_typed_refs_in_cone {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    {sp : List Model.Name} {rs : List Model.Row}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s'))
    (hrows : Model.RowsOf k.entries (.inductive b.params b.types) rs)
    (hsp : ∀ nm, nm ∈ Model.spelledNames →
      (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp)
    (hchecks : Model.Checks sp k.entries (.inductive b.params b.types) rs) :
    Model.RefsInCone sp k.entries (.inductive b.params b.types) rs := by
  sorry

/-! ### §3 Top of the 11-function `save_decls` body-level chain (`add_typed` → `declare_inner` → `declare`)

Single body-level formulation of the entire `save_decls` chain (`host-interface.md:225`):
1. `saveDeclsReply` (`env.Environment.save_decls`)
2. `withSavedDeclsGenAuxReply` (`parse.Input.with_saved_decls0Tuple...`)
3. `generateNestedReply` (`inductive.generate_nested`)
4. `checkBlockWithStoreReply` (`inductive.check_block_with_store`)
5. `checkBlockReply` (`inductive.check_block`)
6. `addTypedLoop0Reply` (`inductive.add_typed_loop0`)
7. `addTypedReply` (`inductive.add_typed`)
8. `declareInnerReply` (`declaration.Input.declare_inner`)
9. `declareClosure1Reply` (`declaration.Input.declare.closure_1::call_once`)
10. `declareAndThenReply` (`core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1`)
11. `declareReply` (`declaration.Input.declare`)

Every definition is a verbatim transcription of `Kernel/Funs.lean` with only the single chain
callee replaced, so every `*_eq_deviceReply` extraction pin holds unconditionally by unfolding.
This is the single body-level chain for M3/M5: W3's `Host/Transfer/Chains.lean` bridges
`BodyImplementation Generated.sourceCall (declaration.Input.declare inp decl)` under `CursorContractsOK q` directly to
`declareReply reply inp decl` for an `ArcReplyOK` oracle `reply`, rather than maintaining a parallel
`InputLogicalEq` chain.
-/

/-- Verbatim body-level extraction of `inductive.add_typed_loop0` (`Funs.lean:84375-84446`) with
only `inductive.check_block` replaced by `checkBlockReply reply`. -/
def addTypedLoop0Reply (reply : env.Environment → DeclMapReply)
    (iter : alloc.vec.into_iter.IntoIter declaration.Inductive)
    (input : parse.Input) (i : Std.U32) (names : alloc.vec.Vec Std.U32)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let (o, iter1) ← alloc.vec.into_iter.IteratorIntoIter.next iter
  match o with
  | none =>
    let s := alloc.vec.Vec.deref inds
    let (r, input1) ← inductive.block_header input s
    match r with
    | core.result.Result.Ok val =>
      let s1 := alloc.vec.Vec.deref inds
      let r1 ← inductive.ordered_ctors s1 ctors
      match r1 with
      | core.result.Result.Ok val1 =>
        checkBlockReply reply input1 inds val1 val
          inductive.BlockRecords.Generated
      | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input1)
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input1)
  | some i1 =>
    let s := alloc.vec.Vec.deref i1.constructors
    let i2 ← core.slice.Slice.iter s
    let m ←
      core.iter.traits.iterator.Iterator.map.default
        (core.iter.traits.iterator.IteratorSliceIter declaration.Constructor)
        inductive.add_typed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ConstructorU32
        i2 ()
    let ctor_names ←
      core.iter.traits.iterator.Iterator.collect.default
        (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
        (core.iter.traits.iterator.IteratorSliceIter declaration.Constructor)
        inductive.add_typed.closure_1.Insts.CoreOpsFunctionFnMutTupleShared0ConstructorU32)
        (core.iter.traits.collect.FromIteratorVec Std.U32) m
    let r ←
      declaration.Signature.into_decl i1.signature input env.Kind.Axiom
        i1.unsafe_ false
    match r with
    | core.result.Result.Ok val =>
      let i3 ← lift (UScalar.cast .Usize i)
      let i4 ← lift (UScalar.cast .Usize i1.indices)
      let v ← alloc.vec.CloneVec.clone core.clone.CloneU32 names
      let inds1 ←
        alloc.vec.Vec.push inds
          ({
             d := val,
             params := i3,
             indices := i4,
             ctors := ctor_names,
             nested := 0#usize,
             recursive := false,
             reflexive := false,
             all := v
           } : inductive.Ind)
      let ii ← alloc.vec.IntoIteratorVec.into_iter i1.constructors
      let iter2 ←
        core.iter.traits.iterator.Iterator.enumerate.trait_default
          (core.iter.traits.iterator.IteratorVecIntoIter
          declaration.Constructor) ii
      let s1 : _root_.Sum (alloc.vec.Vec inductive.Ctor) (core.result.Result
        Unit (error_ast.Error error.Diagnostic)) ←
        inductive.add_typed_loop0_loop0 iter2 input i names inds1 ctors iter1
          i1.indices i1.unsafe_ i1.signature.name
      match s1 with
      | Sum.inl v1 => addTypedLoop0Reply reply iter1 input i names inds1 v1
      | Sum.inr r1 => Result.ok (r1, input)
    | core.result.Result.Err e => Result.ok (core.result.Result.Err e, input)
partial_fixpoint

/-- Verbatim body-level extraction of `inductive.add_typed` (`Funs.lean:84448-84468`) with only
`inductive.add_typed_loop0` replaced by `addTypedLoop0Reply reply`. -/
def addTypedReply (reply : env.Environment → DeclMapReply)
    (input : parse.Input) (block : declaration.InductiveBlock) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let s := alloc.vec.Vec.deref block.types
  let i ← core.slice.Slice.iter s
  let m ←
    core.iter.traits.iterator.Iterator.map.default
      (core.iter.traits.iterator.IteratorSliceIter declaration.Inductive)
      inductive.add_typed.closure.Insts.CoreOpsFunctionFnMutTupleShared0InductiveU32
      i ()
  let names ←
    core.iter.traits.iterator.Iterator.collect.default
      (core.iter.adapters.map.Map.Insts.CoreIterTraitsIteratorIterator
      (core.iter.traits.iterator.IteratorSliceIter declaration.Inductive)
      inductive.add_typed.closure.Insts.CoreOpsFunctionFnMutTupleShared0InductiveU32)
      (core.iter.traits.collect.FromIteratorVec Std.U32) m
  let iter ← alloc.vec.IntoIteratorVec.into_iter block.types
  addTypedLoop0Reply reply iter input block.params names (alloc.vec.Vec.new
    inductive.Ind) (alloc.vec.Vec.new inductive.Ctor)

/-- Extraction pin: at `deviceReply`, `addTypedLoop0Reply` equals `inductive.add_typed_loop0`. -/
theorem add_typed_loop0_eq_deviceReply
    (iter : alloc.vec.into_iter.IntoIter declaration.Inductive)
    (input : parse.Input) (i : Std.U32) (names : alloc.vec.Vec Std.U32)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) :
    addTypedLoop0Reply deviceReply iter input i names inds ctors =
      inductive.add_typed_loop0 iter input i names inds ctors := by
  sorry

/-- Extraction pin: at `deviceReply`, `addTypedReply` equals `inductive.add_typed`. -/
theorem inductive_add_typed_eq_deviceReply
    (input : parse.Input) (block : declaration.InductiveBlock) :
    addTypedReply deviceReply input block = inductive.add_typed input block := by
  sorry

/-! ### Clauses of the accepted block stages (m3-inductive §2.2, §2.4–2.5) -/

section BlockStages

open Model
open Leap.SessionTheory (SessionHead DExpr ContainerAt ReplaceQueueAt sessionLitSupport
  FormerEv CtorEv PubCtorEv EntryEv SupportEv SupportTyped Qualifies teleTake teleAt closedTele
  supportField supportThin)
open Metalean

/-- All stage equations use the cached context returned by the extracted getter. -/
private theorem blockStage_context (s : parse.Input) :
    parse.views.Input.context s = .ok s.context := rfl

/-- The expanded roots established by discovery (N1), or read directly from the submitted block
on the flat route (S1). The natural indices are family-major on either route. -/
structure BlockExpandedRoots (b : BlockDecl) (reg : Registry) where
  outss : List (List (DExpr SessionHead))
  arity : Nat → Nat
  former : Fin (memberCountT b reg) → OpenTerm
  root : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT outss j.val) → OpenTerm

/-- The opened trees of the positive constructor check (S4). -/
structure BlockOpenedCtors {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg) where
  params : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → List OpenBinderT
  fields : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → List OpenBinderT
  unannotated : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → List OpenTerm
  ret : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → OpenTerm
  exits : (j : Fin (memberCountT b reg)) → (c : Fin (ctorsOfT roots.outss j.val)) →
    Fin (fields j c).length → FieldExitT b.types.length reg.length
  args : (j : Fin (memberCountT b reg)) → (c : Fin (ctorsOfT roots.outss j.val)) →
    Fin (fields j c).length → List OpenBinderT
  tails : (j : Fin (memberCountT b reg)) → (c : Fin (ctorsOfT roots.outss j.val)) →
    Fin (fields j c).length → OpenTerm

/-- The public constructor telescope opened on the submitted block. -/
structure BlockPublicCtors (b : BlockDecl) where
  root : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → Model.Term
  params : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → List OpenBinderT
  fields : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → List OpenBinderT
  ret : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → OpenTerm

/-- The flat and saved-declarations forms of the same accepted stage handoff. -/
private inductive BlockStageMode where
  | outer
  | saved (before entry : parse.Input) (save : env.SavedDecls)

private def BlockStageAt (mode : BlockStageMode) (s : parse.Input) (k : Model.K)
    (g : RepGhost) (ctr : Nat) (ds : List env.Decl) (cur : parse.Input) (checks : nbe.Store) : Prop :=
  match mode with
  | .outer => BlockStageInv s k g ctr ds cur checks
  | .saved before entry save => BlockStageInvDuringSave s before save k g ctr entry ds cur checks

private def blockFormerRows (first : inductive.Ind) (inds : Slice inductive.Ind)
    (names : alloc.vec.Vec U32) (rec : Bool) (res : U32) (idx : alloc.vec.Vec U32) : List env.Decl :=
  (inds.val.zip idx.val).map fun (ind, index) => blockFormerRow first ind names rec res index

private def blockCtorRows (first : inductive.Ind) (ctors : Slice inductive.Ctor) : List env.Decl :=
  ctors.val.map (blockCtorRow first.params)

/-- The host assumptions of §2.5, indexed by the final row list and the spells from S0. -/
private def BlockAtHosts (k : Model.K) (b : BlockDecl) (sp : List Model.Name) (rs : List Model.Row)
    (Evidence : Pred → Renaming → Prop) : Prop :=
  let C := cone sp k.entries (.inductive b.params b.types) rs
  RowRefsClosed C → ∀ (P : Pred) (ν : Renaming), Hosts P ν C → RecStable ν rs →
    (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) → Evidence P ν

private def BlockStageSpells (k : Model.K) (sp : List Model.Name) : Prop :=
  sp ⊆ spelledNames ∧
  ∀ n ∈ spelledNames, (∃ r ∈ logical k.entries, r.name = n) → n ∈ sp

private def BlockStageSafeInputs (cur : parse.Input) (inds : Slice inductive.Ind)
    (ctors : Slice inductive.Ctor) (first : inductive.Ind) : Prop :=
  BlockInputsWF cur inds.val ctors.val ∧ inds.val[0]? = some first ∧
  (∀ i ∈ inds.val, i.d.unsafe_ = false ∧ i.d.«partial» = false) ∧
  (∀ c ∈ ctors.val, c.d.unsafe_ = false ∧ c.d.«partial» = false ∧ c.d.identity = none)

private def BlockStageFresh (g : RepGhost) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (recnames : List U32) : Prop :=
  let names := inds.val.map (·.d.name) ++ ctors.val.map (·.d.name) ++ recnames
  names.Nodup ∧ ∀ n ∈ names, g.rows n = none

private def BlockStageRootsDenote {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg)
    (cur : parse.Input) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (priv : Nat → Model.Name) : Prop :=
  inds.val.length = memberCountT b reg ∧
  (∀ j, ∃ i, inds.val[j.val]? = some i ∧ i.indices.val = roots.arity j.val ∧
    DenotesTerm cur i.d.ty ((roots.former j).close priv) ∧
    ∃ head, memberHeadT b reg j.val = some head ∧ DenotesName cur i.d.name (Model.SessionHead.close priv head)) ∧
  (∀ j : Fin (memberCountT b reg), ∃ i : inductive.Ind, inds.val[j.val]? = some i ∧
    (ctors.val.filter (·.induct == i.d.name)).length = ctorsOfT roots.outss j.val) ∧
  ∀ j c, ∃ i ctor, inds.val[j.val]? = some i ∧
    (ctors.val.filter (·.induct == i.d.name))[c.val]? = some ctor ∧
    DenotesTerm cur ctor.d.ty ((roots.root j c).close priv)

private def BlockPrimaryFormersDenote (cur : parse.Input) (inds : Slice inductive.Ind)
    (b : BlockDecl) : Prop :=
  List.Forall₂ (fun (i : inductive.Ind) (d : Model.IndDecl) =>
    DenotesSig cur i.d d.sig ∧ i.params.val = b.params ∧ i.indices.val = d.indices ∧
    List.Forall₂ (DenotesName cur) i.ctors.val (d.ctors.map (·.sig.name)))
    (inds.val.take b.types.length) b.types

private def BlockPrimaryRecNames (cur : parse.Input) (recnames : Slice U32) (b : BlockDecl) : Prop :=
  recnames.val.length = b.types.length ∧
  ∀ j : Fin b.types.length, ∃ n, recnames.val[j.val]? = some n ∧
    DenotesName cur n (.str (b.types[j]).sig.name "rec")

private def BlockPrimaryRoots {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg) : Prop :=
  ∀ j : Fin b.types.length, roots.former (Fin.castAdd reg.length j) = (b.types[j]).sig.type.toOpen

private def BlockStageLevels (cur : parse.Input) (levels : alloc.vec.Vec U32)
    (ps : List Model.Name) : Prop :=
  List.Forall₂ (DenotesLevel cur) levels.val (ps.map ULevel.param)

private def BlockStageGadgets (cur : parse.Input) (unary binary : List Model.Name) : Prop :=
  ∃ g, inductive.Gadgets.find cur.t cur.env cur.context = .ok g ∧
    List.Forall₂ (DenotesName cur) (g.unary.val.filterMap id) unary ∧
    List.Forall₂ (DenotesName cur) (g.binary.val.filterMap id) binary

private def BlockStageParams (cur : parse.Input) (priv : Nat → Model.Name)
    (params : alloc.vec.Vec U32) (locals : alloc.vec.Vec (U32 × Option U32))
    (P : List OpenBinderT) : Prop :=
  List.Forall₂ (fun id (p : OpenBinderT) =>
    DenotesTerm cur id (.free p.1) ∧
    ∃ ty, locals.val[p.1]? = some (ty, none) ∧ DenotesTerm cur ty (OpenTerm.close priv p.2)) params.val P

/-- At a retained generation the store belongs to the previous checker's ghost in the grown
environment. The world extension transports that checker's local interpretations. -/
private def BlockRetainedChecker (prev : check.Checker) (G : Layered.Nbe.Physical.Ghost)
    (cur : parse.Input) : Prop :=
  (prev.en.s.generation = none ∨ prev.en.s.generation = some cur.context.generation) →
    Layered.Nbe.Physical.StoreInv (engineWorld prev.en) G prev.en.s cur.env ∧
    ∀ kn, nbe.Known.new cur.env cur.context = .ok kn →
      Layered.Nbe.WorldExtends (engineWorld prev.en) (staticWorld cur.t cur.env cur.context kn)

private def BlockSeeds (b : BlockDecl) (seeds : List (List (DExpr SessionHead))) : Prop :=
  List.Forall₂ (fun (i : Model.IndDecl) (ss : List (DExpr SessionHead)) =>
    List.Forall₂ (fun (c : Model.CtorDecl) (seed : DExpr SessionHead) =>
      (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed)
      i.ctors ss) b.types seeds

private def BlockSeedRefs (rows : List Model.Row) (b : BlockDecl)
    (seeds : List (List (DExpr SessionHead))) : Prop :=
  ∀ n ∈ seeds.flatten.flatMap DExpr.constNames, n ∉ b.types.map (·.sig.name) →
    ∃ r ∈ rows, r.name = n ∧ r.unsafeFlag = false ∧ r.partialFlag = false

/-- The primary and expanded role names used by the same host's two family-axiom worlds. -/
private def blockHostNames (b : BlockDecl) (r : Nat) (ν : Renaming) (priv : Nat → Model.Name) :
    Fin (b.types.length + r) → Model.Name :=
  Fin.append (fun j => ν.f (primNamesFn b j)) (fun a => priv a.val)

private def BlockFormerReadings (P : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg)
    (priv : Nat → Model.Name) (result : ULevel) (hps : ps.Nodup)
    (fe : FormerEv P.E ps.length (memberCountT b reg)) : Prop :=
  fe.np = b.params ∧ (∀ j, fe.nidx j = roots.arity j.val) ∧
  (∀ j, CertReads P.E P.ρ ps hps .nil (fun _ => none)
    ((roots.former j).rename ν |>.close priv) (fe.A j)) ∧
  ULevel.Denotes ps result fe.level

/-- The telescope readings for the terms opened by the checker or by the fresh generator.
The caller uses the generator's binders for FormerReadsT. -/
private def BlockFormerBinderReadings (P : Pred) (ν : Renaming) (ps : List Model.Name)
    (hps : ps.Nodup) {p r : Nat} (priv : Nat → Model.Name)
    (fe : FormerEv P.E ps.length (p + r)) (params : List (OpenBinderH GenHead))
    (indices : Fin (p + r) → List (OpenBinderH GenHead)) : Prop :=
  (∃ hP : params.length = fe.np, ∀ i : Fin fe.np, ∃ D u,
    CertReads P.E P.ρ ps hps (LocalTele.ofCtx (teleTake (closedTele fe.params) i i.isLt.le))
      (localMapT ((params.take i.val).map Prod.fst) (0 + i.val))
      (GenTerm.close priv (GenTerm.rename ν (params[i.val]'(by rw [hP]; exact i.isLt)).2)) D ∧
    (P.E[teleTake (closedTele fe.params) i i.isLt.le] ⊢
      D ≡ teleAt (closedTele fe.params) i : .sort u)) ∧
  ∀ j, ∃ hI : (indices j).length = fe.nidx j, ∀ i : Fin (fe.nidx j), ∃ D u,
    CertReads P.E P.ρ ps hps
      (LocalTele.ofCtx (fe.params ++ teleTake (fe.indices j) i i.isLt.le))
      (localMapT (params.map Prod.fst ++ ((indices j).take i.val).map Prod.fst) (fe.np + i.val))
      (GenTerm.close priv (GenTerm.rename ν ((indices j)[i.val]'(by rw [hI]; exact i.isLt)).2)) D ∧
    (P.E[fe.params ++ teleTake (fe.indices j) i i.isLt.le] ⊢
      D ≡ teleAt (fe.indices j) i : .sort u)

private def BlockOpenedCtorsLayout (rows : List Model.Row) (ps unary binary : List Model.Name)
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (params : List OpenBinderT) (trees : BlockOpenedCtors roots) : Prop :=
  (∀ j c, OpenedCtorT unary binary (roots.root j c) params
    (trees.params j c) (trees.fields j c) (trees.unannotated j c) (trees.ret j c)) ∧
  (∀ j c g, FieldWalkAtT rows unary binary b reg (ps.map ULevel.param) params roots.arity
    (((trees.fields j c).take g.val).map Prod.fst)
    (recIdsBeforeT (trees.fields j c) (trees.exits j c) g.val)
    ((trees.fields j c)[g]).2 (trees.args j c g) (trees.tails j c g) (trees.exits j c g)) ∧
  ∀ j c,
    let active := (b.types.map fun t => SessionHead.name t.sig.name) ++
      List.ofFn (fun a : Fin reg.length => SessionHead.priv a.val)
    ∃ hd idx, memberHeadT b reg j.val = some hd ∧
      (trees.ret j c).spine = (.const hd (ps.map ULevel.param), OpenTermH.vars params ++ idx) ∧
      idx.length = roots.arity j.val ∧
      ∀ i ∈ idx, OpenTerm.mentions active i = false ∧
        ∀ y ∈ recIdsBeforeT (trees.fields j c) (trees.exits j c) (trees.fields j c).length,
          i.freeIn y = false

private def BlockPublicCtorsLayout {b : BlockDecl} (params : List OpenBinderT)
    (pub : BlockPublicCtors b) : Prop :=
  (∀ j c, pub.root j c = (b.types[j]).ctors[c].sig.type) ∧
  ∀ j c, (pub.params j c).map Prod.fst = params.map Prod.fst ∧
    (pub.root j c).toOpen =
      OpenTermH.bindRaw false (pub.params j c) (OpenTermH.bindRaw false (pub.fields j c) (pub.ret j c)) ∧
    (b.types[j]).ctors[c].fields = (pub.fields j c).length ∧
    (params.map Prod.fst ++ (pub.fields j c).map Prod.fst).Nodup ∧
    (∀ p ∈ pub.params j c, p.2.ClosedAt 0) ∧
    (∀ f ∈ pub.fields j c, f.2.ClosedAt 0) ∧ (pub.ret j c).ClosedAt 0

private def BlockExpandedReadings (P : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (params : List OpenBinderT) (trees : BlockOpenedCtors roots)
    (priv : Nat → Model.Name) (hps : ps.Nodup)
    (fe : FormerEv P.E ps.length (memberCountT b reg))
    (hi : Function.Injective (blockHostNames b reg.length ν priv))
    (hf : ∀ j, P.ρ.coord (blockHostNames b reg.length ν priv j) = none)
    (ctor : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (trees.fields j c).length) : Prop :=
  let ρexp := axRoles P.ρ fe.A (blockHostNames b reg.length ν priv) hi hf
    (b.types.length + reg.length) (Nat.le_refl _)
  (∀ j c, CertReads fe.expEnv ρexp ps hps .nil (fun _ => none)
    ((roots.root j c).rename ν |>.close priv) (ctor j c).ty) ∧
  (∀ j c (g : Fin (trees.fields j c).length),
     let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
     let xs := params.map Prod.fst ++ ((trees.fields j c).take g.val).map Prod.fst
     let Γ := fe.paramsUp (b.types.length + reg.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le
     CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ) (localMapT xs (fe.np + g.val))
       (OpenTerm.close priv (OpenTerm.rename ν ((trees.fields j c)[g]).2)) ((ctor j c).Φw gc) ∧
     ∃ hu : g.val < (trees.unannotated j c).length,
       CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ) (localMapT xs (fe.np + g.val))
         (OpenTerm.close priv (((trees.unannotated j c)[g.val]'hu).rename ν)) (teleAt (ctor j c).Φ gc)) ∧
  (∀ j c (g : Fin (trees.fields j c).length),
     let gc : Fin (ctor j c).nf := ⟨g.val, by rw [dims]; exact g.isLt⟩
     let xs := params.map Prod.fst ++ ((trees.fields j c).take g.val).map Prod.fst
     let args := trees.args j c g
     let Γ := fe.paramsUp (b.types.length + reg.length) ++ teleTake (ctor j c).Φ gc gc.isLt.le
     match trees.exits j c g, (ctor j c).exit gc with
     | .ordinary, .ordinary O _ =>
         CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ) (localMapT xs (fe.np + g.val))
           (OpenTerm.close priv (OpenTerm.rename ν (OpenTermH.bindRaw false args (trees.tails j c g)))) O
     | .recursive t idx, .recursive arity Δ t' κ _ _ =>
         args.length = arity ∧
         (match t with | .inl s => s.val | .inr a => b.types.length + a.val) = t'.val ∧
         (∀ (i : Fin arity) (hi : i.val < args.length),
           let Γi := Γ ++ teleTake Δ i.val i.isLt.le
           CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γi)
             (localMapT (xs ++ (args.take i.val).map Prod.fst) (fe.np + g.val + i.val))
             (OpenTerm.close priv (OpenTerm.rename ν (args[i.val]'hi).2)) (teleAt Δ i)) ∧
         (∀ (i : Fin (fe.nidx t')) (hi : i.val < idx.length),
           CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx (Γ ++ Δ))
             (localMapT (xs ++ args.map Prod.fst) (fe.np + g.val + arity))
             (OpenTerm.close priv ((idx[i.val]'hi).rename ν)) (κ i))
     | _, _ => False) ∧
  ∀ j c (i : Fin (fe.nidx j)),
    ∃ hi : i.val < ((trees.ret j c).spine.2.drop b.params).length,
      let Γ := fe.paramsUp (b.types.length + reg.length) ++ (ctor j c).Φ
      CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ)
        (localMapT (params.map Prod.fst ++ (trees.fields j c).map Prod.fst) (fe.np + (ctor j c).nf))
        (OpenTerm.close priv (OpenTerm.rename ν (((trees.ret j c).spine.2.drop b.params)[i.val]'hi))) ((ctor j c).is i)

private def BlockStageGroupOrder (rows : List Model.Row) {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (nst : inductive.Nested) (order : alloc.vec.Vec Usize) : Prop :=
  ∃ (gp : GroupPartition rows reg) (pos : Fin gp.ngroups → Nat),
    gp.ngroups = nst.groups.val.length ∧
    (∀ a, let g := (gp.groupOf a).val
      ∃ start, nst.groups.val[g]? = some start ∧ start.val ≤ a.val ∧
        a.val < ((nst.groups.val[g + 1]?).map (·.val)).getD reg.length) ∧
    (∀ g, gp.groupNested g = 0 → ∃ slot, order.val[pos g]? = some slot ∧ slot.val = g.val) ∧
    (∀ g : Fin gp.ngroups, gp.groupNested g = 0 →
      ∀ param ∈ gp.groupParams g,
        match param.spine with
        | (.const (.name sib) _, pfx) =>
            sib ∈ gp.groupSibs g → pfx.length < (gp.groupParams g).length →
            pfx ≠ (gp.groupParams g).take pfx.length
        | _ => True) ∧
    (∀ (a₁ a₂ : Fin reg.length),
      gp.groupNested (gp.groupOf a₁) = 0 → gp.groupNested (gp.groupOf a₂) = 0 →
      gp.groupOf a₁ ≠ gp.groupOf a₂ →
      MentionsPriv roots.outss b.types.length a₁.val a₂.val →
      pos (gp.groupOf a₂) < pos (gp.groupOf a₁))

private def BlockGeneratorInput {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (ps unary binary : List Model.Name) (params : List OpenBinderT) (trees : BlockOpenedCtors roots)
    (genP : List (OpenBinderH GenHead)) (sorts : Fin (memberCountT b reg) → GenSortT (memberCountT b reg)) :
    Prop :=
  let memberHead := fun j => ((memberHeadT b reg j).map Model.SessionHead.toGen).map
    (OpenTermH.const · (ps.map ULevel.param))
  let recHead := fun j => if h : j < b.types.length then some (GenHead.name (.str (b.types[j]).sig.name "rec"))
    else if j - b.types.length < reg.length then some (.privRec (j - b.types.length)) else none
  let ctorHead := fun j c => if h : j < b.types.length then
      ((b.types[j]).ctors[c]?).map (fun d => GenHead.name d.sig.name)
    else if j - b.types.length < reg.length then some (.privCtor (j - b.types.length) c) else none
  (∀ j : Fin (memberCountT b reg),
      some (sorts j).family = (memberHeadT b reg j.val).map Model.SessionHead.toGen ∧
      some (sorts j).recName = recHead j.val ∧
      GenSortOfT (j.val == 0) genP (roots.former j) (sorts j) ∧
      (sorts j).ctors.length = ctorsOfT roots.outss j.val ∧
      ∀ (c : Fin (ctorsOfT roots.outss j.val)) (gc : GenCtorT (memberCountT b reg)),
        (sorts j).ctors[c.val]? = some gc →
        some gc.name = ctorHead j.val c.val ∧
        GenCtorOfT unary binary genP (roots.root j c) memberHead
          (List.ofFn (trees.exits j c))
          (List.ofFn fun g => match trees.exits j c g with
            | .recursive t indices =>
                (memberHead (match t with | .inl s => s.val | .inr a => b.types.length + a.val)).map
                  fun hd =>
                    recShapeT (params.map OpenBinderT.toGen)
                      (((trees.fields j c).take g.val).map OpenBinderT.toGen)
                      ((trees.args j c g).map OpenBinderT.toGen) hd (indices.map OpenTerm.toGen)
            | .ordinary => none)
          j.val gc) ∧
    GenInputWFT genP sorts (fun j => roots.arity j.val) (fun j c g =>
      if hc : c.val < ctorsOfT roots.outss j.val then
        if hg : g.val < (trees.fields j ⟨c.val, hc⟩).length then
          match trees.exits j ⟨c.val, hc⟩ ⟨g.val, hg⟩ with
          | .recursive _ _ => some (trees.args j ⟨c.val, hc⟩ ⟨g.val, hg⟩).length
          | .ordinary => none
        else none
      else none)

private def blockPublicNames (b : BlockDecl) (ν : Renaming) : Fin b.types.length → Model.Name :=
  fun i => ν.f (primNamesFn b i)

private def BlockPublicReadings (host : Pred) (ν : Renaming) (ps unary binary : List Model.Name)
    {b : BlockDecl} {reg : Registry} (pub : BlockPublicCtors b) (hps : ps.Nodup)
    (priv : Nat → Model.Name) (fe : FormerEv host.E ps.length (memberCountT b reg))
    (hi : Function.Injective (blockPublicNames b ν))
    (hf : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
    (pubCtor : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → PubCtorEv fe j) : Prop :=
  let ρpub := axRoles host.ρ (fun j : Fin b.types.length => fe.A (Fin.castAdd reg.length j))
    (blockPublicNames b ν) hi hf b.types.length (Nat.le_refl _)
  (∀ j c, CertReads fe.pubEnv ρpub ps hps .nil (fun _ => none)
    ((pub.root j c).rename ν) (pubCtor j c).ty) ∧
  ∀ j c, ∃ doms, openPiDoms (b.params + (pubCtor j c).nf) (pub.root j c).toOpen = some doms ∧
    ∀ x : Fin (pubCtor j c).nf, ∃ (hx : b.params + x.val < doms.length) (u : OpenTerm),
      UnannotatesT unary binary (doms[b.params + x.val]'hx) u ∧
      let Γ := fe.paramsUp b.types.length ++ teleTake (pubCtor j c).Wu x x.isLt.le
      CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx Γ) (fun _ => none)
        ((u.rename ν).close priv) (teleAt (pubCtor j c).Wu x)

private def BlockEntryReadings (host : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} (hps : ps.Nodup) (priv : Nat → Model.Name)
    (fe : FormerEv host.E ps.length (memberCountT b reg))
    (hi : Function.Injective (blockPublicNames b ν))
    (hf : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
    (entry : (a : Fin reg.length) → EntryEv fe a) : Prop :=
  let ρpub := axRoles host.ρ (fun j : Fin b.types.length => fe.A (Fin.castAdd reg.length j))
    (blockPublicNames b ν) hi hf b.types.length (Nat.le_refl _)
  ∀ a : Fin reg.length,
    let key := reg[a].key
    let us := key.rawLevels.map ULevel.ofRaw
    let args := key.abstractedParams.map OpenTerm.ofDExpr
    host.ρ.coord (ν.f key.containerOcc) = some (.ind (entry a).η (entry a).sort) ∧
    (∃ h : us.length = (entry a).J.nlevels, ∀ i : Fin (entry a).J.nlevels,
      ULevel.Denotes ps (us[i.val]'(by rw [h]; exact i.isLt)) ((entry a).us i)) ∧
    ∃ h : args.length = (entry a).J.nparams, ∀ i : Fin (entry a).J.nparams,
      CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx (fe.paramsUp b.types.length))
        (fun _ => none) ((args[i.val]'(by rw [h]; exact i.isLt)).rename ν |>.close priv) ((entry a).d i)

private def BlockSupportAt (host : Pred) (ν : Renaming) (ps : List Model.Name)
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} (hps : ps.Nodup)
    (P : List OpenBinderT) (trees : BlockOpenedCtors roots) (pub : BlockPublicCtors b)
    (priv : Nat → Model.Name) (fe : FormerEv host.E ps.length (memberCountT b reg))
    (hiPub : Function.Injective (blockPublicNames b ν))
    (hfPub : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
    (hiExp : Function.Injective (blockHostNames b reg.length ν priv))
    (hfExp : ∀ j, host.ρ.coord (blockHostNames b reg.length ν priv j) = none)
    (ctor : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → CtorEv fe j)
    (pubCtor : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → PubCtorEv fe j)
    (dims : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val)
    (nf : ∀ j c, (pubCtor j c).nf = (ctor (Fin.castAdd reg.length j) (c.cast (dims j))).nf) : Prop :=
  let ρpub := axRoles host.ρ (fun j : Fin b.types.length => fe.A (Fin.castAdd reg.length j))
    (blockPublicNames b ν) hiPub hfPub b.types.length (Nat.le_refl _)
  let ρexp := axRoles host.ρ fe.A (blockHostNames b reg.length ν priv) hiExp hfExp
    (b.types.length + reg.length) (Nat.le_refl _)
  ∀ j c, Qualifies fe (fun j => (b.types[j]).ctors.length) j →
    let jExp := Fin.castAdd reg.length j
    let cExp := c.cast (dims j)
    let L := fun (x : Fin (ctor jExp cExp).nf) => supportFinsT (pub.fields j c) x.val
    ∃ (support : ∀ x, SupportEv fe (ctor jExp cExp) (pubCtor j c) (nf j c) L x)
      (inc : ∀ (x : Fin (ctor jExp cExp).nf) (i : Fin (L x).length),
        Fin (fe.np + (L (supportField fe x ((L x).get i))).length) → Fin (fe.np + i)),
      (∀ x i v, (supportThin (np := fe.np) (L x) i.val i.isLt.le (inc x i v)).val =
        (supportThin (np := fe.np) (L (supportField fe x ((L x).get i))) _ (Nat.le_refl _) v).val) ∧
      (∀ x, Nonempty (SupportTyped fe support inc x)) ∧
      ∀ x,
        let expIds := (L x).filterMap fun i => ((trees.fields jExp cExp)[i.val]?).map Prod.fst
        let pubIds := (L x).filterMap fun i => ((pub.fields j c)[i.val]?).map Prod.fst
        (∃ id dom, (trees.fields jExp cExp)[x.val]? = some (id, dom) ∧
          let Γ := fe.paramsUp (b.types.length + reg.length) ++ Leap.SessionTheory.supportTele fe support inc x
          CertReads fe.expEnv ρexp ps hps (LocalTele.ofCtx Γ)
            (localMapT (P.map Prod.fst ++ expIds) (fe.np + (L x).length))
            ((OpenTerm.rename ν dom).close priv) (support x).dom) ∧
        ∃ id dom, (pub.fields j c)[x.val]? = some (id, dom) ∧
          let Γ := fe.paramsUp b.types.length ++ Leap.SessionTheory.supportTeleW fe support inc x
          CertReads fe.pubEnv ρpub ps hps (LocalTele.ofCtx Γ)
            (localMapT (P.map Prod.fst ++ pubIds) (fe.np + (L x).length))
            ((OpenTerm.rename ν dom).close priv) (support x).domW

private def BlockCtorShapes {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (trees : BlockOpenedCtors roots) (inds : Slice inductive.Ind) (ctors : Slice inductive.Ctor)
    (shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))) : Prop :=
  ∀ j c, ∃ (ind : inductive.Ind) (ctor : inductive.Ctor) (pos : Nat)
      (shape : alloc.vec.Vec (Option (U32 × Usize))),
    inds.val[j.val]? = some ind ∧ ctors.val[pos]? = some ctor ∧ ctor.induct = ind.d.name ∧
    ctor.index.val = c.val ∧ ctor.fields.val = (trees.fields j c).length ∧ shapes.val[pos]? = some shape ∧
    List.Forall₂ (fun actual (x : Fin (trees.fields j c).length) =>
      match trees.exits j c x with
      | .ordinary => actual = none
      | .recursive tgt _ =>
        ∃ (target : U32) (args : Usize), actual = some (target, args) ∧
          args.val = (trees.args j c x).length ∧
          ∃ (i : inductive.Ind), inds.val[(match tgt with | .inl j => j.val | .inr a => b.types.length + a.val)]? =
            some i ∧ target = i.d.name)
      shape.val (List.finRange (trees.fields j c).length)

/-- m3-inductive §2.2 S2. The checker returns its parameter handles and its actual locals
for S4, together with the generation selected by `stage_store`. The telescope readings use
the locals of this check, in the predecessor world. Normalize the extracted context reads
in the checker stages with `blockStage_context`. -/
private theorem block_stage_formers {mode : BlockStageMode} {s cur : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {checks store spare : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} {priv : Nat → Model.Name}
    {ps unary binary sp : List Model.Name} {rs : List Model.Row} {paramLevels idx params : alloc.vec.Vec U32}
    {t : term.Terms} {ck ck' : check.Checker} {res : U32}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr List.nil cur checks) (hinv : Model.Inv k)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hprimary : BlockPrimaryFormersDenote cur inds b)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (hprimaryRoots : BlockPrimaryRoots roots) (hgadgets : BlockStageGadgets cur unary binary)
    (hparams : first.params.val = b.params ∧ List.Forall₂ (DenotesName cur) first.d.params.val ps)
    (hps : ps.Nodup)
    (hlevels : term.Terms.param_levels cur.t (alloc.vec.Vec.deref first.d.params) = .ok (paramLevels, t))
    (hstore : parse.Input.stage_store { cur with t } checks cur.context = .ok (store, spare))
    (hstart : check.Checker.with_safety t cur.env cur.context store first.d.params false = .ok ck)
    (hrun : inductive.check_formers_and_domains ck inds ctors first.params (alloc.vec.Vec.new U32) =
      .ok (.Ok (res, idx), ck', params)) :
    BlockStageAt mode s k g ctr List.nil { cur with t := ck'.en.t } ck'.en.s ∧
    ck'.en.env = cur.env ∧ ck'.en.context = cur.context ∧
    ck'.en.s.generation = some cur.context.generation ∧
    BlockStageLevels { cur with t := ck'.en.t } paramLevels ps ∧
    BlockStageGadgets { cur with t := ck'.en.t } unary binary ∧
    res.val < arenaLen ck'.en.t.u.levels ∧ (∀ lv ∈ idx.val, lv.val < arenaLen ck'.en.t.u.levels) ∧
    (∃ (G : Layered.Nbe.Physical.Ghost) (Δ : Layered.Nbe.Ctx),
      Layered.Nbe.Physical.Inv (engineWorld ck'.en) G Δ ck'.en) ∧
    ∃ (result : ULevel) (indexLevels : List ULevel) (P : List OpenBinderT)
      (indices : Fin (memberCountT b reg) → List OpenBinderT),
      DenotesLevel { cur with t := ck'.en.t } res result ∧
      List.Forall₂ (DenotesLevel { cur with t := ck'.en.t }) (idx.val.take b.types.length) indexLevels ∧
      indexLevels.length = b.types.length ∧ idx.val.length = inds.val.length ∧
      (∀ j : Fin b.types.length,
        roots.arity j.val = (b.types[j]).indices ∧
        roots.former (Fin.castAdd reg.length j) = (b.types[j]).sig.type.toOpen) ∧
      P.length = b.params ∧ (P.map Prod.fst).Nodup ∧
      BlockStageParams { cur with t := ck'.en.t } priv params ck'.en.locals P ∧
      (∀ j, ∃ (ps' : List OpenBinderT) (l : ULevel),
        ps'.map Prod.fst = P.map Prod.fst ∧
        FormerOpensT (roots.former j) (ps' ++ indices j) (.sort l)) ∧
      BlockAtHosts k b sp rs (fun host ν => ∀ privHost, ∃ fe,
        BlockFormerReadings host ν ps roots privHost result hps fe ∧
        BlockFormerBinderReadings host ν ps hps privHost fe (P.map OpenBinderT.toGen)
          (fun j => (indices j).map OpenBinderT.toGen)) := by
  sorry

/-- m3-inductive §2.2 S3. Only the former rows are installed. S4 consumes the recursive scan
and closes the ordinary-exit part of the nonrecursive clause. The checker store keeps its tag
from S2. A spelling insertion advances the generation past that tag, and an insertion at the
same generation transports the store with `StoreInv.env_grow`. Successful insertion proves
freshness in both the unique-Arc and held or journaled declaration-map branches. -/
private theorem block_stage_declare_formers {mode : BlockStageMode}
    {s cur cur' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat} {prev : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {names idx levels : alloc.vec.Vec U32} {res : U32} {recursive : Bool}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} {priv : Nat → Model.Name}
    {G : Layered.Nbe.Physical.Ghost} {Δ : Layered.Nbe.Ctx} {ps unary binary : List Model.Name}
    (hmid : BlockStageAt mode s k g ctr List.nil cur prev.en.s)
    (htag : prev.en.s.generation = some cur.context.generation)
    (hprev : Layered.Nbe.Physical.Inv (engineWorld prev.en) G Δ prev.en)
    (hchecker : prev.en.t = cur.t ∧ prev.en.env = cur.env ∧ prev.en.context = cur.context)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hprimary : BlockPrimaryFormersDenote cur inds b)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (hnames : names.val = inds.val.map (·.d.name))
    (hidx : idx.val.length = inds.val.length)
    (hidxBounds : ∀ lv ∈ idx.val, lv.val < arenaLen cur.t.u.levels)
    (hrec : inductive.has_recursive_ctor cur.t cur.env ctors (alloc.vec.Vec.deref names) = .ok recursive)
    (hrun : inductive.declare_checked_inductives cur inds ctors (alloc.vec.Vec.deref names)
      recursive res (alloc.vec.Vec.deref idx) = .ok (.Ok (), cur')) :
    let ds := blockFormerRows first inds names recursive res idx
    BlockStageAt mode s k g ctr ds cur' prev.en.s ∧ ContextProgress cur' cur ∧ ArenasExtend cur cur' ∧
    (ds.map (·.name)).Nodup ∧ BlockRetainedChecker prev G cur' ∧
    BlockStageLevels cur' levels ps ∧ BlockStageGadgets cur' unary binary ∧
    ∃ (heads : Fin (memberCountT b reg) → SessionHead) (formerRows : List Model.Row),
      (∀ j, memberHeadT b reg j.val = some (heads j)) ∧ List.Forall₂ (DenotesRow cur') ds formerRows ∧
      ∀ j : Fin b.types.length, ∃ r, formerRows[j.val]? = some r ∧ SigEq (b.types[j]).sig r ∧
        ∃ refl nst resL idxL, DenotesLevel cur' res resL ∧
          (∃ h, idx.val[j.val]? = some h ∧ DenotesLevel cur' h idxL) ∧
          r.kind = .former b.params (roots.arity j.val) ((b.types[j]).ctors.map (·.sig.name))
            recursive refl nst
            (List.ofFn fun j => Model.SessionHead.close priv (heads j)) resL idxL := by
  sorry

/-- m3-inductive §2.2 S4. Continue S2's checker, open the positive constructor telescopes and
install the constructor rows. Use `stage_store_fields` and `store_for_context_inv` to select the
previous checker's ghost at a retained generation or `Ghost.init` after a refresh. In the retained
case the previous checker's invariant supplies the interpretation of its locals. The checker
returned by positivity supplies S5's locals and keeps the pre-insertion generation. -/
private theorem block_stage_ctors {mode : BlockStageMode}
    {s cur cur' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {prev ck ck' : check.Checker} {store spare : nbe.Store}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {names idx params levels : alloc.vec.Vec U32} {res : U32} {recursive reflexive : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg} {priv : Nat → Model.Name}
    {ps unary binary sp : List Model.Name} {rs : List Model.Row} {P : List OpenBinderT} {result : ULevel}
    {G : Layered.Nbe.Physical.Ghost} {Δ : Layered.Nbe.Ctx}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr (blockFormerRows first inds names recursive res idx) cur prev.en.s)
    (hprevTag : prev.en.s.generation = some prev.en.context.generation)
    (hprev : Layered.Nbe.Physical.Inv (engineWorld prev.en) G Δ prev.en)
    (hinv : Model.Inv k) (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (hformerNames : ((blockFormerRows first inds names recursive res idx).map (·.name)).Nodup)
    (hretained : BlockRetainedChecker prev G cur)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hrec : inductive.has_recursive_ctor prev.en.t prev.en.env ctors (alloc.vec.Vec.deref names) = .ok recursive)
    (hflat : reg = List.nil →
      ∀ j c, ((b.types[j.val]?).bind (·.ctors[c.val]?)).map (·.sig.type.toOpen) = some (roots.root j c))
    (hparams : BlockStageParams cur priv params prev.en.locals P)
    (hparamDims : P.length = b.params ∧ (P.map Prod.fst).Nodup)
    (hparamCount : first.params.val = b.params)
    (hunivs : List.Forall₂ (DenotesName cur) first.d.params.val ps)
    (hres : DenotesLevel cur res result) (hps : ps.Nodup)
    (hstore : parse.Input.stage_store cur prev.en.s cur.context = .ok (store, spare))
    (hstart : check.Checker.continuing cur.t cur.env cur.context store first.d.params false
      prev.en.locals prev.en.local_binders = .ok ck)
    (hrun : inductive.check_ctors ck ctors inds (alloc.vec.Vec.deref params) (alloc.vec.Vec.deref levels)
      res (alloc.vec.Vec.deref names) .Positive = .ok (.Ok (reflexive, shapes), ck'))
    (hdeclare : inductive.declare_constructors { cur with t := ck'.en.t } ctors first.params = .ok (.Ok (), cur')) :
    BlockStageAt mode s k g ctr
      (blockFormerRows first inds names recursive res idx ++ blockCtorRows first ctors) cur' ck'.en.s ∧
    ck'.en.env = cur.env ∧ ck'.en.context = cur.context ∧
    ck'.en.s.generation = some cur.context.generation ∧
    (∃ (G : Layered.Nbe.Physical.Ghost) (Δ : Layered.Nbe.Ctx),
      Layered.Nbe.Physical.Inv (engineWorld ck'.en) G Δ ck'.en ∧ BlockRetainedChecker ck' G cur') ∧
    ContextProgress cur' cur ∧
    BlockStageLevels cur' levels ps ∧ BlockStageGadgets cur' unary binary ∧
    BlockStageParams cur' priv params ck'.en.locals P ∧
    (reg = List.nil → ∀ seeds, BlockSeeds b seeds → BlockSeedRefs (logical k.entries) b seeds) ∧
    ∃ trees : BlockOpenedCtors roots,
      BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees ∧
      (recursive = false → ∀ j c x, trees.exits j c x = .ordinary) ∧
      BlockCtorShapes trees inds ctors shapes ∧
      BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
        BlockFormerReadings host ν ps roots privHost result hps fe →
        ∀ (hi : Function.Injective (blockHostNames b reg.length ν privHost))
          (hf : ∀ j, host.ρ.coord (blockHostNames b reg.length ν privHost j) = none),
          ∃ ctor dims, BlockExpandedReadings host ν ps P trees privHost hps fe hi hf ctor dims) ∧
      (reg = List.nil →
        ∃ (pub : BlockPublicCtors b)
          (dims : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val),
          BlockPublicCtorsLayout P pub ∧
          (∀ j c, pub.params j c = trees.params (Fin.castAdd reg.length j) (c.cast (dims j)) ∧
            pub.fields j c = trees.fields (Fin.castAdd reg.length j) (c.cast (dims j)) ∧
            pub.ret j c = trees.ret (Fin.castAdd reg.length j) (c.cast (dims j))) ∧
          BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
            BlockFormerReadings host ν ps roots privHost result hps fe →
            ∀ (hi : Function.Injective (blockPublicNames b ν))
              (hf : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none),
              ∃ pubCtor, (∀ j c, (pubCtor j c).nf = (pub.fields j c).length) ∧
                BlockPublicReadings host ν ps unary binary pub hps privHost fe hi hf pubCtor)) := by
  sorry

private def BlockEliminationAt {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (trees : BlockOpenedCtors roots) (onlyProp : Bool) {P : Pred} {ps : List Model.Name}
    (fe : FormerEv P.E ps.length (memberCountT b reg))
    (ctor : (j : Fin (memberCountT b reg)) → Fin (ctorsOfT roots.outss j.val) → CtorEv fe j)
    (dims : ∀ j c, (ctor j c).nf = (trees.fields j c).length) : Prop :=
  onlyProp = false →
    (1 < memberCountT b reg → Metalean.Level.one ≤ fe.level) ∧
    (memberCountT b reg = 1 → Metalean.Level.one ≤ fe.level ∨
      (∀ j : Fin (memberCountT b reg), ctorsOfT roots.outss j.val = 0) ∨
      ∃ (j : Fin (memberCountT b reg)) (c : Fin (ctorsOfT roots.outss j.val)),
        ctorsOfT roots.outss j.val = 1 ∧ ∀ x : Fin (trees.fields j c).length,
          OpenTermH.free ((trees.fields j c)[x]).1 ∈ (trees.ret j c).spine.2.drop b.params ∨
          (ctor j c).u ⟨x.val, by rw [dims]; exact x.isLt⟩ = .zero)

private def BlockKFlag {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    (trees : BlockOpenedCtors roots) (result : ULevel) (kFlag : Bool) : Prop :=
  kFlag = true ↔ memberCountT b reg = 1 ∧ (∀ φ, result.eval φ = 0) ∧
    ∃ j c, ctorsOfT roots.outss j.val = 1 ∧ trees.fields j c = List.nil

/-- m3-inductive §2.2 S5. Continue S4's checker for the elimination test, take its store,
and prepare the recursor universe before starting the fresh S6 checker. As in S4, the generation
test determines which store ghost is available when the checker continues its locals. -/
private theorem block_stage_elimination {mode : BlockStageMode} {s cur : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {ds : List env.Decl} {prev ck ck' : check.Checker}
    {store spare : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {first : inductive.Ind} {params levels recps : alloc.vec.Vec U32} {res elim : U32}
    {t : term.Terms} {ev : env.Environment} {onlyProp kFlag : Bool}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {trees : BlockOpenedCtors roots} {P : List OpenBinderT} {priv : Nat → Model.Name}
    {ps unary binary sp : List Model.Name} {rs : List Model.Row} {result : ULevel}
    {G : Layered.Nbe.Physical.Ghost} {Δ : Layered.Nbe.Ctx}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr ds cur prev.en.s) (hinv : Model.Inv k)
    (hprevTag : prev.en.s.generation = some prev.en.context.generation)
    (hprev : Layered.Nbe.Physical.Inv (engineWorld prev.en) G Δ prev.en)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (htrees : BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees)
    (hparams : BlockStageParams cur priv params prev.en.locals P)
    (hretained : BlockRetainedChecker prev G cur)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hunivs : List.Forall₂ (DenotesName cur) first.d.params.val ps) (hps : ps.Nodup)
    (hres : DenotesLevel cur res result)
    (hstore : parse.Input.stage_store cur prev.en.s cur.context = .ok (store, spare))
    (hstart : check.Checker.continuing cur.t cur.env cur.context store first.d.params false
      prev.en.locals prev.en.local_binders = .ok ck)
    (hrun : inductive.eliminates_only_into_prop ck inds ctors (alloc.vec.Vec.deref params) res =
      .ok (.Ok onlyProp, ck'))
    (hk : (if Slice.len inds = 1#usize then do
          let isZero ← universe.Terms.level_eq ck'.en.t res 0#u32
          if isZero then
            if Slice.len ctors = 1#usize then do
              let c ← Slice.index_usize ctors 0#usize
              Result.ok (decide (c.fields = 0#usize))
            else Result.ok false
          else Result.ok false
        else Result.ok false) = .ok kFlag)
    (huniv : (if onlyProp then Result.ok (ck'.en.t, cur.env, first.d.params, 0#u32) else do
          let (n, env') ← inductive.fresh_universe cur.env (alloc.vec.Vec.deref first.d.params)
          let recps' ← alloc.vec.Vec.insert first.d.params 0#usize n
          let (elim', t') ← term.Terms.level ck'.en.t (.Param n)
          Result.ok (t', env', recps', elim')) = .ok (t, ev, recps, elim)) :
    let out := { cur with t, env := ev }
    BlockStageAt mode s k g ctr ds out ck'.en.s ∧
    ck'.en.s.generation = some out.context.generation ∧
    BlockStageLevels out levels ps ∧ BlockStageGadgets out unary binary ∧
    BlockKFlag trees result kFlag ∧
    (∃ (recUniverses : List Model.Name) (elimLevel : ULevel),
      List.Forall₂ (DenotesName out) recps.val recUniverses ∧ DenotesLevel out elim elimLevel ∧
      (if onlyProp then recUniverses = ps ∧ elimLevel = .zero
       else ∃ n, recUniverses = n :: ps ∧ n ∉ ps ∧ elimLevel = .param n)) ∧
    BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
      BlockFormerReadings host ν ps roots privHost result hps fe →
      ∀ hi hf ctor dims, BlockExpandedReadings host ν ps P trees privHost hps fe hi hf ctor dims →
        BlockEliminationAt (P := host) (ps := ps) trees onlyProp fe ctor dims ∧
        (reg = List.nil → ∀ (pub : BlockPublicCtors b)
          (hcounts : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val),
          (∀ j c, pub.fields j c = trees.fields (Fin.castAdd reg.length j) (c.cast (hcounts j))) →
          ∀ hiPub hfPub pubCtor,
            BlockPublicReadings host ν ps unary binary pub hps privHost fe hiPub hfPub pubCtor →
            ∀ hnf, BlockSupportAt host ν ps hps P trees pub privHost fe hiPub hfPub hi hf ctor pubCtor
              hcounts hnf)) := by
  sorry

private def BlockPackageLevels (pkg : GeneratedPackageT) : Prop :=
  ∀ m ∈ pkg, m.type.LevelsIn m.universes ∧
    ∀ rule ∈ m.rules, rule.rhs.LevelsIn m.universes ∧
      ∀ n ls, rule.rhs.HasConst n ls → n ∈ pkg.map (·.name) → ls = m.universes.map ULevel.param

private def DenotesGeneratedMember (cur : parse.Input) (resolve : GenHead → Model.Name)
    (raw : env.Decl) (m : GeneratedMemberG) : Prop :=
  let named := fun t : GenTerm => GenTerm.toTerm? (t.mapHead (GenHead.name ∘ resolve))
  DenotesName cur raw.name (resolve m.name) ∧
  List.Forall₂ (DenotesName cur) raw.params.val m.universes ∧
  (∃ tm, named m.type = some tm ∧ DenotesTerm cur raw.ty tm) ∧
  raw.unsafe_ = false ∧ raw.«partial» = false ∧
  ∃ (rules : alloc.vec.Vec env.Rule) (owner : U32) (np ni nm nmin : Usize),
    raw.kind = .Recursor np ni nm nmin rules m.k owner ∧ DenotesName cur owner (resolve m.owner) ∧
    np.val = m.nparams ∧ ni.val = m.nindices ∧ nm.val = m.nmotives ∧ nmin.val = m.nminors ∧
    List.Forall₂ (fun (r : env.Rule) (rule : GenHead × Nat × GenTerm) =>
      DenotesName cur r.ctor (resolve rule.1) ∧ r.nfields.val = rule.2.1 ∧
      ∃ tm, named rule.2.2 = some tm ∧ DenotesTerm cur r.rhs tm) rules.val m.rules

private theorem genTerm_close_map_toTerm {e : GenTerm} {t : Model.Term} (priv : Nat → Model.Name)
    (h : e.toTerm? = some t) :
    GenTerm.toTerm? (e.mapHead (GenHead.name ∘ GenHead.close priv)) = some t := by
  induction e generalizing t with
  | bound | free | sort | natLit | strLit => exact h
  | const head us =>
    cases head <;> simp [GenTerm.toTerm?] at h
    simpa [GenTerm.toTerm?, GenHead.close, OpenTermH.mapHead] using h
  | app f a ihf iha | lam f a ihf iha | pi f a ihf iha =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨f', hf, a', ha, he⟩ := h
    simpa [OpenTermH.mapHead, GenTerm.toTerm?, ihf hf, iha ha] using he
  | letE A v b ihA ihv ihb =>
    simp only [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨A', hA, v', hv, b', hb, he⟩ := h
    simpa [OpenTermH.mapHead, GenTerm.toTerm?, ihA hA, ihv hv, ihb hb] using he
  | proj head i s ih =>
    cases head <;> simp [GenTerm.toTerm?, Bind.bind, Option.bind_eq_some_iff, pure] at h
    obtain ⟨s', hs, rfl⟩ := h
    simp [OpenTermH.mapHead, GenTerm.toTerm?, GenHead.close, ih hs]

/-- Successful conversion of a restored member reads only named heads, including in its rules.
Both closing functions therefore read the same names and terms. -/
private theorem restoredMember_close_independent
    {m : GeneratedMemberG} {restored : GeneratedMemberT}
    (h : m.toMemberT? = some restored) (p q : Nat → Model.Name) :
    GenHead.close p m.name = GenHead.close q m.name ∧
    GenHead.close p m.owner = GenHead.close q m.owner ∧
    GenTerm.toTerm? (m.type.mapHead (GenHead.name ∘ GenHead.close p)) =
      GenTerm.toTerm? (m.type.mapHead (GenHead.name ∘ GenHead.close q)) ∧
    ∀ r ∈ m.rules, GenHead.close p r.1 = GenHead.close q r.1 ∧
      GenTerm.toTerm? (r.2.2.mapHead (GenHead.name ∘ GenHead.close p)) =
        GenTerm.toTerm? (r.2.2.mapHead (GenHead.name ∘ GenHead.close q)) := by
  cases hname : m.name <;> simp only [GeneratedMemberG.toMemberT?, hname, reduceCtorEq] at h
  cases howner : m.owner <;> simp only [howner, reduceCtorEq] at h
  simp only [Bind.bind, Option.bind_eq_some_iff, pure] at h
  obtain ⟨ty, hty, rules, hrules, _⟩ := h
  refine ⟨rfl, rfl, (genTerm_close_map_toTerm p hty).trans (genTerm_close_map_toTerm q hty).symm, ?_⟩
  let convert : GenHead × Nat × GenTerm → Option Model.Rule := fun (hd, nf, rhs) => do
    let .name cn := hd | none
    let rhs' ← rhs.toTerm?
    pure ⟨cn, nf, rhs'⟩
  have hall : List.Forall₂ (fun r t => convert r = some t) m.rules rules :=
    List.mapM_eq_some_iff_forall₂.mp hrules
  have success : ∀ {xs ys}, List.Forall₂ (fun r t => convert r = some t) xs ys →
      ∀ r ∈ xs, ∃ t, convert r = some t := by
    intro xs ys rel
    induction rel with
    | nil => simp
    | cons hFirst _ ih =>
      intro r hr
      rcases List.mem_cons.mp hr with rfl | hLater
      · exact ⟨_, hFirst⟩
      · exact ih r hLater
  intro r hr
  obtain ⟨t, hconverted⟩ := success hall r hr
  obtain ⟨hd, nf, rhs⟩ := r
  cases hd <;> simp [convert, Bind.bind, Option.bind_eq_some_iff, pure] at hconverted
  obtain ⟨tm, htm, _⟩ := hconverted
  exact ⟨rfl, (genTerm_close_map_toTerm p htm).trans (genTerm_close_map_toTerm q htm).symm⟩

/-- m3-inductive §2.2 S6. The generator starts with with_safety, which opens a fresh local context.
The side checks install the generated package, and install_rules resets the checking store. -/
private theorem block_stage_generate {mode : BlockStageMode} {s cur declared checked out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks store spare checkedStore outStore : nbe.Store} {ck ck' : check.Checker}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {first : inductive.Ind}
    {recnames : Slice U32} {names idx levels recps : alloc.vec.Vec U32} {res elim : U32} {recursive kFlag : Bool}
    {shapes : alloc.vec.Vec (alloc.vec.Vec (Option (U32 × Usize)))}
    {generated without : alloc.vec.Vec env.Decl} {known : nbe.Known}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {trees : BlockOpenedCtors roots} {P : List OpenBinderT}
    {ps unary binary recUniverses : List Model.Name} {elimLevel : ULevel}
    {priv : Nat → Model.Name} {resolve : GenHead → Model.Name}
    {result : ULevel} {sp : List Model.Name} {rs : List Model.Row}
    (hps : ps.Nodup) (hsp : BlockStageSpells k sp)
    (hmid : BlockStageAt mode s k g ctr
      (blockFormerRows first inds names recursive res idx ++ blockCtorRows first ctors) cur checks)
    (htag : checks.generation = some cur.context.generation)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hroots : BlockStageRootsDenote roots cur inds ctors priv)
    (htrees : BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees)
    (hshapes : BlockCtorShapes trees inds ctors shapes)
    (hlevels : BlockStageLevels cur levels ps) (hgadgets : BlockStageGadgets cur unary binary)
    (hrecps : List.Forall₂ (DenotesName cur) recps.val recUniverses)
    (helim : DenotesLevel cur elim elimLevel)
    (hresolve : (∀ n, resolve (.name n) = n) ∧ (∀ a, resolve (.privFam a) = priv a) ∧
      (∀ j : Fin b.types.length, ∃ n, recnames.val[j.val]? = some n ∧
        DenotesName cur n (.str (b.types[j]).sig.name "rec")) ∧
      (∀ a : Fin reg.length, ∃ n, recnames.val[b.types.length + a.val]? = some n ∧
        DenotesName cur n (resolve (.privRec a.val))) ∧
      (∀ (a : Fin reg.length) (c : Fin (ctorsOfT roots.outss (b.types.length + a.val))),
        ∃ (i : inductive.Ind) (ctor : inductive.Ctor),
        inds.val[b.types.length + a.val]? = some i ∧
        (ctors.val.filter (·.induct == i.d.name))[c.val]? = some ctor ∧
        DenotesName cur ctor.d.name (resolve (.privCtor a.val c.val))))
    (hstore : parse.Input.stage_store cur checks cur.context = .ok (store, spare))
    (hstart : check.Checker.with_safety cur.t cur.env cur.context store recps false = .ok ck)
    (hrun : inductive.recursor_declarations ck inds ctors (alloc.vec.Vec.deref shapes) recnames
      (alloc.vec.Vec.deref recps) (alloc.vec.Vec.deref levels) kFlag elim = .ok (.Ok generated, ck'))
    (hknown : synthetic.Context.impl.known cur.context = .ok known)
    (hdeps : inductive.dependencies.check { cur with t := ck'.en.t } known inds ctors
      (alloc.vec.Vec.deref generated) = .ok (.Ok ()))
    (hwithout : inductive.without_rules (alloc.vec.Vec.deref generated) = .ok without)
    (hdeclare : inductive.declare { cur with t := ck'.en.t } (alloc.vec.Vec.deref without) =
      .ok (.Ok (), declared))
    (hcheck : inductive.check_computation_rules declared ck'.en.s (alloc.vec.Vec.deref generated) =
      .ok (.Ok (), checked, checkedStore))
    (hinstall : inductive.install_rules checked checkedStore (alloc.vec.Vec.deref generated) =
      .ok (out, outStore)) :
    BlockStageAt mode s k g ctr
      (blockFormerRows first inds names recursive res idx ++ blockCtorRows first ctors ++ generated.val)
      out outStore ∧
    ∃ genP sorts,
      let generatedViews := GenerateViewsT genP sorts (ps.map ULevel.param) (recUniverses.map ULevel.param)
        recUniverses elimLevel kFlag
      BlockGeneratorInput ps unary binary P trees genP sorts ∧
      List.Forall₂ (DenotesGeneratedMember out resolve) generated.val generatedViews ∧
      (reg = List.nil → ∃ pkg, generatedViews.mapM GeneratedMemberG.toMemberT? = some pkg ∧
        BlockPackageLevels pkg) ∧
      BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
        BlockFormerReadings host ν ps roots privHost result hps fe →
        BlockFormerBinderReadings host ν ps hps privHost fe genP (fun j => (sorts j).indices)) := by
  sorry

private def BlockDiscoveryLayout (rows : List Model.Row) (b : BlockDecl) (ps : List Model.Name)
    (containers : List (Model.Name × ContainerAt SessionHead Model.Name))
    (seeds : List (List (DExpr SessionHead))) (reg : Registry) (roots : BlockExpandedRoots b reg) : Prop :=
  BlockSeeds b seeds ∧
  ReplaceQueueAt (fun hd => match hd with
    | .name n => (containers.find? (·.1 == n)).map Prod.snd
    | .priv _ => none)
    ((b.types.map (·.sig.name)).map SessionHead.name) SessionHead.priv sessionLitSupport
    b.params (ps.map RawUniv.param) List.nil seeds roots.outss reg ∧
  roots.outss.length = memberCountT b reg ∧
  (∀ a : Fin reg.length,
    ∃ r ∈ rows, r.name = reg[a].key.containerOcc ∧
      ∃ np ni cs rec refl nst all res idx,
        r.kind = .former np ni cs rec refl nst all res idx ∧
        roots.arity (b.types.length + a.val) = ni ∧
        ∃ (fExpr rExpr peeled copied : DExpr SessionHead),
          OpenTerm.toClosedDExpr (roots.former (Fin.natAdd b.types.length a)) = some fExpr ∧
          OpenTerm.toClosedDExpr r.type.toOpen = some rExpr ∧
          DExpr.peelPis np rExpr = some peeled ∧
          DExpr.copyLevels r.params reg[a].key.rawLevels peeled = some copied ∧
          DExpr.peelPis b.params fExpr =
            some (DExpr.instTerms reg[a].key.abstractedParams 0 copied)) ∧
  ∀ j c, ∃ root body, OpenTerm.toClosedDExpr (roots.root j c) = some root ∧
    DExpr.peelPis b.params root = some body ∧ (roots.outss[j.val]?).bind (·[c.val]?) = some body

/-- The order on the registry is the order of the saved occurrence map, with one concrete
kernel name and occurrence handle per auxiliary. -/
private def BlockRegistryDenotes {b : BlockDecl} {reg : Registry} (roots : BlockExpandedRoots b reg)
    (cur : parse.Input) (nst : inductive.Nested) (priv : Nat → Model.Name) : Prop :=
  nst.mapping.val.length = reg.length ∧
  (∀ a : Fin reg.length, ∃ nm occ,
    nst.mapping.val[a.val]? = some (nm, occ) ∧ DenotesName cur nm (priv a.val) ∧
    ∃ i, nst.inds.val[b.types.length + a.val]? = some i ∧ i.d.name = nm ∧
      DenotesTerm cur occ
        (OpenTerm.close priv (OpenTermH.apps
          (.const (.name reg[a].key.containerOcc) (reg[a].key.rawLevels.map ULevel.ofRaw))
          (reg[a].key.abstractedParams.map OpenTerm.ofDExpr |>.map (OpenTermH.openAt
            ((nst.params.val.filterMap fun v =>
              match termCell cur.t.scope v.val with | some (.Free x) => some x.val | _ => none))))))) ∧
  BlockStageRootsDenote roots cur (alloc.vec.Vec.deref nst.inds) (alloc.vec.Vec.deref nst.ctors) priv

private def BlockContainerDimensions (P : Pred) (ν : Renaming) {b : BlockDecl} {reg : Registry}
    (roots : BlockExpandedRoots b reg) (cur : parse.Input) (nst : inductive.Nested) : Prop :=
  (∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val) ∧
  ∀ a : Fin reg.length,
    ∃ (J : Metalean.IndSig) (η : Metalean.Head _ (.inductive J)) (sort : Fin J.nsorts),
      P.ρ.coord (ν.f reg[a].key.containerOcc) = some (.ind η sort) ∧
      J.nctors sort = ctorsOfT roots.outss (b.types.length + a.val) ∧
        ∀ c : Fin (J.nctors sort), ∃ i ctor,
          nst.inds.val[b.types.length + a.val]? = some i ∧
          (nst.ctors.val.filter (·.induct == i.d.name))[c.val]? = some ctor ∧
          ctor.fields.val = J.allCtorArity (.inl sort) c ∧ CtorHandlesIn cur.t ctor

/-- m3-inductive §2.2 N1. Discovery produces the catalogue, the registry and the expanded trees.
Container coordinates and arities are read from the host before N3 builds its constructor evidence.
The catalogue's queried names are justified after the submitted constructors are checked. -/
private theorem block_stage_discover {s cur mid out : parse.Input} {k : Model.K} {g : RepGhost}
    {ctr : Nat} {checks checks' : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {hdr : inductive.BlockHeader} {nst nst' : inductive.Nested}
    {b : BlockDecl} {ps unary binary sp : List Model.Name} {rs : List Model.Row}
    (hsp : BlockStageSpells k sp)
    (hrep : Rep s k g ctr) (hinv : Model.Inv k) (hmid : BlockStageInv s k g ctr List.nil cur checks)
    (hinputs : BlockInputsWF cur inds.val ctors.val) (hhdr : BlockHeaderWF cur hdr)
    (hden : DenotesBlockInputs cur inds.val ctors.val hdr b)
    (hps : List.Forall₂ (DenotesName cur) hdr.ps.val ps)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hids : ∀ c ∈ ctors.val, c.d.identity = none)
    (hfresh : BlockStageFresh g inds ctors List.nil)
    (hnestedNames : ∀ n ∈ inds.val.map (·.d.name) ++ ctors.val.map (·.d.name),
      env.Environment.has_root cur.env n (toStr "_nested") = .ok false)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hnew : inductive.Nested.new cur checks inds ctors = .ok (.Ok nst, mid, checks'))
    (hreplace : inductive.Nested.replace_ctors nst mid = .ok (.Ok (), nst', out)) :
    BlockStageInv s k g ctr List.nil out checks' ∧ NestedWF nst' out ∧
    nst'.unsafe_ = false ∧ List.Forall₂ (DenotesName out) nst'.ps.val ps ∧
    nst'.np.val = b.params ∧ BlockStageLevels out nst'.levels ps ∧ BlockStageGadgets out unary binary ∧
    inds.val.length = b.types.length ∧ nst'.inds.val.take b.types.length = inds.val ∧
    (ctors.val.map (·.d.name)) <+: (nst'.ctors.val.map (·.d.name)) ∧
    (nst'.mapping.val.map Prod.fst).Nodup ∧
    ∃ (containers : List (Model.Name × ContainerAt SessionHead Model.Name))
      (seeds : List (List (DExpr SessionHead))) (reg : Registry)
      (roots : BlockExpandedRoots b reg) (priv : Nat → Model.Name),
      BlockRegistryDenotes roots out nst' priv ∧ BlockPrimaryRoots roots ∧
      BlockPrimaryFormersDenote out (alloc.vec.Vec.deref nst'.inds) b ∧
      BlockDiscoveryLayout (logical k.entries) b ps containers seeds reg roots ∧
      (BlockSeedRefs (logical k.entries) b seeds →
        ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds) ∧
      BlockAtHosts k b sp rs (fun P ν => BlockContainerDimensions P ν roots out nst') := by
  sorry

/-- m3-inductive §2.2 N2. Check the static group partition and reserve, in registry order,
both the recursor names used inside the save and the public restoration names.
`Nested.recursor_names` checks each public name with `Environment.taken` (inductive.rs:2790).
`taken` tests both the declaration map and existing recursor reservations (env.rs:754). -/
private theorem block_stage_group_names {s cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {nst nst' : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor} {ps unary binary : List Model.Name}
    {recnames : Slice U32} {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {order : alloc.vec.Vec Usize} {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {priv : Nat → Model.Name}
    (hmid : BlockStageInv s k g ctr List.nil cur checks) (hnst : NestedWF nst cur)
    (hreg : BlockRegistryDenotes roots cur nst priv) (hnonempty : nst.mapping.val ≠ List.nil)
    (hpublic : BlockPrimaryFormersDenote cur inds b)
    (hsubmitted : inds.val.length = b.types.length ∧ nst.inds.val.take b.types.length = inds.val)
    (hpublicCtors : (ctors.val.map (·.d.name)) <+: (nst.ctors.val.map (·.d.name)))
    (hsafe : nst.unsafe_ = false) (hunivs : List.Forall₂ (DenotesName cur) nst.ps.val ps)
    (hnp : nst.np.val = b.params) (hlevels : BlockStageLevels cur nst.levels ps)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hfresh : BlockStageFresh g inds ctors recnames.val)
    (hrec : BlockPrimaryRecNames cur recnames b)
    (hrecFreshModel : ∀ n ∈ recnames.val, ∀ nm, DenotesName cur n nm → FreshName k.entries nm)
    (hgroup : inductive.Nested.group_order nst cur = .ok (.Ok order))
    (hcount : inductive.Nested.set_nested_count nst (alloc.vec.Vec.len nst.mapping) = .ok nst')
    (hrun : inductive.Nested.recursor_names nst' cur inds recnames = .ok (.Ok (aux, recmap), out)) :
    BlockStageInv s k g ctr List.nil out checks ∧ NestedWF nst' out ∧
    nst'.unsafe_ = false ∧ List.Forall₂ (DenotesName out) nst'.ps.val ps ∧
    nst'.np.val = b.params ∧ BlockStageLevels out nst'.levels ps ∧ BlockStageGadgets out unary binary ∧
    BlockRegistryDenotes roots out nst' priv ∧ BlockStageGroupOrder (logical k.entries) roots nst' order ∧
    nst'.inds.val.take b.types.length = inds.val.map (fun d => { d with nested := alloc.vec.Vec.len nst'.mapping }) ∧
    BlockPrimaryRecNames out recnames b ∧
    aux.val = recnames.val ++ recmap.val.map Prod.fst ∧ recmap.val.length = reg.length ∧
    (∀ n ∈ recnames.val ++ recmap.val.map Prod.snd, g.rows n = none) ∧
    (∀ n ∈ recnames.val ++ recmap.val.map Prod.snd,
      ∀ nm, DenotesName out n nm → FreshName k.entries nm) ∧
    (recnames.val ++ recmap.val.map Prod.snd ++ inds.val.map (·.d.name) ++
      ctors.val.map (·.d.name)).Nodup ∧
    (∀ a : Fin reg.length, ∃ first old new, b.types[0]? = some first ∧
      recmap.val[a.val]? = some (old, new) ∧ aux.val[b.types.length + a.val]? = some old ∧
      DenotesName out old (.str (priv a.val) "rec") ∧
      DenotesName out new (.str first.sig.name s!"rec_{a.val + 1}")) := by
  sorry

private def blockStageRestoreMaps (b : BlockDecl) (reg : Registry) (genP : List (OpenBinderH GenHead))
    (ctorNames : Fin reg.length → List Model.Name) : RestoreMaps where
  template
    | .privFam a => if h : a < reg.length then
        some (auxTemplate genP reg[a].key reg[a].key.containerOcc) else none
    | .privCtor a c => if h : a < reg.length then
        ((ctorNames ⟨a, h⟩)[c]?).map (auxTemplate genP reg[a].key) else none
    | _ => none
  recName
    | .privRec a => (b.types[0]?).map fun t => .name (.str t.sig.name s!"rec_{a + 1}")
    | _ => none
  ownerName
    | .privFam a => (reg[a]?).map fun e => .name e.key.containerOcc
    | _ => none
  ctorLabel
    | .privCtor a c => if h : a < reg.length then
        ((ctorNames ⟨a, h⟩)[c]?).map .name else none
    | _ => none

private def BlockRestoreLayout (rows : List Model.Row) (b : BlockDecl) (reg : Registry)
    (genP : List (OpenBinderH GenHead)) (generated restored : List GeneratedMemberG)
    (pkg : GeneratedPackageT) : Prop :=
  ∃ ctorNames : Fin reg.length → List Model.Name,
    (∀ a, ∃ row ∈ rows, row.name = reg[a].key.containerOcc ∧
      ∃ np ni rec refl nst all res idx,
        row.kind = .former np ni (ctorNames a) rec refl nst all res idx) ∧
    let M := blockStageRestoreMaps b reg genP ctorNames
    RestoreViewsT reg.isEmpty genP M.template M.recName M.ownerName M.ctorLabel generated = some restored ∧
    restored.mapM GeneratedMemberG.toMemberT? = some pkg

private def BlockEntryLevelAt (P : Pred) (ν : Renaming) (ps : List Model.Name)
    {p : Nat} {reg : Registry} (fe : FormerEv P.E ps.length (p + reg.length)) : Prop :=
  ∀ (a : Fin reg.length) (J : Metalean.IndSig) (η : Metalean.Head _ (.inductive J))
    (sort : Fin J.nsorts) (us : Fin J.nlevels → Metalean.Level ps.length),
    P.ρ.coord (ν.f reg[a].key.containerOcc) = some (.ind η sort) →
    (∃ h : reg[a].key.rawLevels.length = J.nlevels, ∀ i : Fin J.nlevels,
      ULevel.Denotes ps (ULevel.ofRaw (reg[a].key.rawLevels[i.val]'(by rw [h]; exact i.isLt))) (us i)) →
    (P.E.get η).block.level{us} = fe.level

/-- m3-inductive §2.2 N3 and §1.5. Run the expanded block while the declaration map is saved,
check container levels, and restore the recursor package and the original declaration lookups.
Discovery supplies a private family occurrence in an expanded constructor domain, so the
recursive scan succeeds. Generation follows the auxiliary name list and restoration replaces
its auxiliary suffix in order. Successful S3 and S4 insertions establish expanded-row freshness
against the saved declaration map. -/
private theorem block_stage_auxiliary {s cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks scratch : nbe.Store} {reply : DeclMapReply} {nst : inductive.Nested}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {aux : alloc.vec.Vec U32} {recmap : alloc.vec.Vec (U32 × U32)}
    {restoredRaw : alloc.vec.Vec env.Decl} {idx : alloc.vec.Vec U32} {res : U32}
    {recursive reflexive : Bool} {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {priv : Nat → Model.Name} {ps unary binary sp : List Model.Name} {rs : List Model.Row}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageInv s k g ctr List.nil cur checks) (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ArcReplyOK cur.env.decls reply) (hnst : NestedWF nst cur)
    {containers : List (Model.Name × ContainerAt SessionHead Model.Name)}
    {seeds : List (List (DExpr SessionHead))}
    (hdiscovery : BlockDiscoveryLayout (logical k.entries) b ps containers seeds reg roots)
    (hreg : BlockRegistryDenotes roots cur nst priv) (hnonempty : reg ≠ List.nil)
    (hprimary : BlockPrimaryFormersDenote cur (alloc.vec.Vec.deref nst.inds) b)
    (hprimaryRoots : BlockPrimaryRoots roots)
    (hsubmitted : inds.val.length = b.types.length ∧
      nst.inds.val.take b.types.length = inds.val.map (fun d => { d with nested := alloc.vec.Vec.len nst.mapping }))
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hsafe : nst.unsafe_ = false) (hps : ps.Nodup)
    (hunivs : List.Forall₂ (DenotesName cur) nst.ps.val ps)
    (hnp : nst.np.val = b.params) (hlevels : BlockStageLevels cur nst.levels ps)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hrec : BlockPrimaryRecNames cur recnames b)
    (hauxNames : aux.val = recnames.val ++ recmap.val.map Prod.fst)
    (hmapLength : recmap.val.length = reg.length)
    (hmap : ∀ a : Fin reg.length, ∃ first old new, b.types[0]? = some first ∧
      recmap.val[a.val]? = some (old, new) ∧ aux.val[b.types.length + a.val]? = some old ∧
      DenotesName cur old (.str (priv a.val) "rec") ∧
      DenotesName cur new (.str first.sig.name s!"rec_{a.val + 1}"))
    (hdims : BlockAtHosts k b sp rs (fun P ν => BlockContainerDimensions P ν roots cur nst))
    (hrun : withSavedDeclsGenAuxReply reply cur (checks, nst, inds, ctors, aux, recmap) =
      .ok (.Ok (recursive, reflexive, res, idx, restoredRaw), out, (scratch, nst, inds, ctors, aux, recmap))) :
    BlockStageInv s k g ctr List.nil out scratch ∧ ArenasExtend cur out ∧ NestedWF nst out ∧
    restoredRaw.val.map (·.name) = recnames.val ++ recmap.val.map Prod.snd ∧
    (nst.mapping.val.map Prod.fst).Nodup ∧ res.val < arenaLen out.t.u.levels ∧ recursive = true ∧
    idx.val.length = b.types.length ∧ (∀ lv ∈ idx.val, lv.val < arenaLen out.t.u.levels) ∧
    BlockStageLevels out nst.levels ps ∧ BlockStageGadgets out unary binary ∧
    ∃ (saved : env.SavedDecls) (ev : env.Environment) (generatedAt : parse.Input)
      (scratchGen : nbe.Store) (first : inductive.Ind) (names fullIdx : alloc.vec.Vec U32)
      (generatedRaw : alloc.vec.Vec env.Decl) (result : ULevel) (indexLevels : List ULevel)
      (P : List OpenBinderT) (trees : BlockOpenedCtors roots) (onlyProp kFlag : Bool)
      (recUniverses : List Model.Name) (elim : ULevel) (genP : List (OpenBinderH GenHead))
      (sorts : Fin (memberCountT b reg) → GenSortT (memberCountT b reg))
      (restored : List GeneratedMemberG) (pkg : GeneratedPackageT) (resolve : GenHead → Model.Name),
      let entry := { cur with env := ev, transaction_failed := true }
      saveDeclsReply cur.env reply = .ok (saved, ev) ∧
      nst.inds.val[0]? = some first ∧ names.val = nst.inds.val.map (·.d.name) ∧
      BlockStageInvDuringSave s cur saved k g ctr entry List.nil entry checks ∧
      inductive.generate_inner entry checks (alloc.vec.Vec.deref nst.inds) (alloc.vec.Vec.deref nst.ctors)
        (alloc.vec.Vec.deref aux) =
        .ok (.Ok (generatedRaw, recursive, reflexive, res, fullIdx), generatedAt, scratchGen) ∧
      BlockStageInvDuringSave s cur saved k g ctr entry
        (blockFormerRows first (alloc.vec.Vec.deref nst.inds) names recursive res fullIdx ++
          blockCtorRows first (alloc.vec.Vec.deref nst.ctors) ++ generatedRaw.val) generatedAt scratchGen ∧
      idx.val = fullIdx.val.take b.types.length ∧
      DenotesLevel out res result ∧ List.Forall₂ (DenotesLevel out) idx.val indexLevels ∧
      indexLevels.length = b.types.length ∧
      P.length = b.params ∧ (P.map Prod.fst).Nodup ∧
      BlockStageParams out priv nst.params nst.locals P ∧
      BlockOpenedCtorsLayout (logical k.entries) ps unary binary P trees ∧ BlockKFlag trees result kFlag ∧
      (if onlyProp then recUniverses = ps ∧ elim = .zero
       else ∃ n, recUniverses = n :: ps ∧ n ∉ ps ∧ elim = .param n) ∧
      BlockGeneratorInput ps unary binary P trees genP sorts ∧
      (∀ n, resolve (.name n) = n) ∧ (∀ a, resolve (.privFam a) = priv a) ∧
      let generated := GenerateViewsT genP sorts (ps.map ULevel.param) (recUniverses.map ULevel.param)
        recUniverses elim kFlag
      List.Forall₂ (DenotesGeneratedMember generatedAt resolve) generatedRaw.val generated ∧
      BlockRestoreLayout (logical k.entries) b reg genP generated restored pkg ∧ BlockPackageLevels pkg ∧
      List.Forall₂ (DenotesGeneratedMember out (GenHead.close (fun _ => .anonymous)))
        restoredRaw.val restored ∧
      BlockAtHosts k b sp rs (fun host ν => ∀ privHost,
        ∃ fe, BlockFormerReadings host ν ps roots privHost result hps fe ∧
          BlockFormerBinderReadings host ν ps hps privHost fe genP (fun j => (sorts j).indices) ∧
          BlockEntryLevelAt host ν ps (reg := reg) fe ∧
          ∀ (hi : Function.Injective (blockHostNames b reg.length ν privHost))
            (hf : ∀ j, host.ρ.coord (blockHostNames b reg.length ν privHost j) = none),
            ∃ ctor dims, BlockExpandedReadings host ν ps P trees privHost hps fe hi hf ctor dims ∧
              BlockEliminationAt (P := host) (ps := ps) trees onlyProp fe ctor dims ∧
              ∀ (pub : BlockPublicCtors b)
                (hcounts : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val),
                BlockPublicCtorsLayout P pub →
                ∀ hiPub hfPub pubCtor,
                  BlockPublicReadings host ν ps unary binary pub hps privHost fe hiPub hfPub pubCtor →
                  (∀ j c, (pubCtor j c).nf = (pub.fields j c).length) →
                  ∀ hnf, BlockSupportAt host ν ps hps P trees pub privHost fe hiPub hfPub hi hf ctor
                    pubCtor hcounts hnf) := by
  sorry

/-- m3-inductive §2.2 N5. Install the primary formers, then check the public constructors and
the saved occurrences in the public family-axiom world before installing the public constructors.
The former rows use the true recursive flag supplied by N3. The occurrence checker selects at
the pre-insertion generation, which its returned store keeps. -/
private theorem block_stage_public {s cur fState cState oState out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {checks store cStore oStore : nbe.Store}
    {nst : inductive.Nested} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {first : inductive.Ind} {hdr : inductive.BlockHeader} {names idx : alloc.vec.Vec U32} {res : U32}
    {b : BlockDecl} {reg : Registry} {roots : BlockExpandedRoots b reg}
    {priv : Nat → Model.Name} {ps unary binary sp : List Model.Name} {rs : List Model.Row}
    {P : List OpenBinderT} {trees : BlockOpenedCtors roots} {result : ULevel}
    (hsp : BlockStageSpells k sp)
    (hmid : BlockStageInv s k g ctr List.nil cur checks) (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hnst : NestedWF nst cur) (hreg : BlockRegistryDenotes roots cur nst priv)
    (hsafe : nst.unsafe_ = false) (hunivs : List.Forall₂ (DenotesName cur) nst.ps.val ps)
    (hnp : nst.np.val = b.params) (hlevels : BlockStageLevels cur nst.levels ps)
    (hgadgets : BlockStageGadgets cur unary binary)
    (hparams : BlockStageParams cur priv nst.params nst.locals P)
    (hparamDims : P.length = b.params ∧ (P.map Prod.fst).Nodup)
    (hinputs : BlockStageSafeInputs cur inds ctors first)
    (hden : DenotesBlockInputs cur inds.val ctors.val hdr b)
    (hfresh : BlockStageFresh g inds ctors List.nil)
    (hnames : names.val = inds.val.map (·.d.name)) (hidx : idx.val.length = inds.val.length)
    (hres : DenotesLevel cur res result) (hps : ps.Nodup)
    (hidxBounds : ∀ lv ∈ idx.val, lv.val < arenaLen cur.t.u.levels)
    (hDims : BlockAtHosts k b sp rs (fun host ν => BlockContainerDimensions host ν roots cur nst))
    (hreset : nbe.Store.reset_keeping_verdicts checks = .ok store)
    (hformers : inductive.declare_inductives cur inds true res (alloc.vec.Vec.deref idx) =
      .ok (.Ok (), fState))
    (hctors : inductive.Nested.check_original_ctors nst fState store inds ctors res =
      .ok (.Ok (), cState, cStore))
    (hocc : inductive.Nested.check_occurrences nst cState cStore = .ok (.Ok (), oState, oStore))
    (hdeclare : inductive.declare_constructors oState ctors first.params = .ok (.Ok (), out)) :
    BlockStageInv s k g ctr (blockFormerRows first inds names true res idx ++ blockCtorRows first ctors)
      out oStore ∧ ArenasExtend cur out ∧
    oStore.generation = some oState.context.generation ∧ ContextProgress out oState ∧
    oState.context.generation.val ≤ out.context.generation.val ∧
    BlockStageLevels out nst.levels ps ∧ BlockStageGadgets out unary binary ∧
    (∀ seeds, BlockSeeds b seeds → BlockSeedRefs (logical k.entries) b seeds) ∧
    ∃ pub : BlockPublicCtors b, BlockPublicCtorsLayout P pub ∧
      BlockAtHosts k b sp rs (fun host ν => ∀ privHost fe,
        BlockFormerReadings host ν ps roots privHost result hps fe →
        BlockEntryLevelAt host ν ps (reg := reg) fe →
        ∀ (hiPub : Function.Injective (blockPublicNames b ν))
          (hfPub : ∀ j, host.ρ.coord (blockPublicNames b ν j) = none)
          (hiExp : Function.Injective (blockHostNames b reg.length ν privHost))
          (hfExp : ∀ j, host.ρ.coord (blockHostNames b reg.length ν privHost j) = none)
          ctor dimsCtor,
          BlockExpandedReadings host ν ps P trees privHost hps fe hiExp hfExp ctor dimsCtor →
          ∃ (pubCtor : (j : Fin b.types.length) → Fin (b.types[j]).ctors.length → PubCtorEv fe j)
            (entry : (a : Fin reg.length) → EntryEv fe a)
            (dims : ∀ j : Fin b.types.length, (b.types[j]).ctors.length = ctorsOfT roots.outss j.val)
            (nf : ∀ j c, (pubCtor j c).nf = (ctor (Fin.castAdd reg.length j) (c.cast (dims j))).nf),
            (∀ j c, (pubCtor j c).nf = (pub.fields j c).length) ∧
            (∀ a, ∃ dec, host.ρ.indDecor (entry a).η = some dec) ∧
            (∃ hcount : ∀ a : Fin reg.length,
              (entry a).J.nctors (entry a).sort = ctorsOfT roots.outss (b.types.length + a.val),
              ∀ (a : Fin reg.length) (c : Fin ((entry a).J.nctors (entry a).sort)),
                (ctor (Fin.natAdd b.types.length a) (c.cast (hcount a))).nf =
                  (entry a).J.allCtorArity (.inl (entry a).sort) c) ∧
            BlockPublicReadings host ν ps unary binary pub hps privHost fe hiPub hfPub pubCtor ∧
            BlockEntryReadings host ν ps hps privHost fe hiPub hfPub entry) := by
  sorry

/-- m3-inductive §2.2 N6. The restored checks can refuse. On success the installed rows denote
the restored package, with the universe and parameter restrictions of InstalledPackageT. -/
private theorem block_stage_install_restored {s cur declared restoredChecked rulesChecked out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat} {checks rStore cStore outStore : nbe.Store}
    {ds : List env.Decl} {front : List Model.Row} {b : BlockDecl}
    {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {context : alloc.sync.Arc synthetic.Context} {known : nbe.Known}
    {restored without : alloc.vec.Vec env.Decl} {pkg : GeneratedPackageT} {views : List GeneratedMemberG}
    (hmid : BlockStageInv s k g ctr ds cur checks)
    (htag : ∃ gen, checks.generation = some gen ∧ gen.val ≤ cur.context.generation.val)
    (hfront : List.Forall₂ (DenotesRow cur) ds front)
    (hfrontLength : front.length = b.types.length + totalCtorsT b)
    (hinputs : BlockInputsWF cur inds.val ctors.val)
    (hpkg : views.mapM GeneratedMemberG.toMemberT? = some pkg)
    (hden : List.Forall₂ (DenotesGeneratedMember cur (GenHead.close (fun _ => .anonymous))) restored.val views)
    (hlevels : BlockPackageLevels pkg)
    (hfresh : (restored.val.map (·.name) ++ ds.map (·.name)).Nodup ∧
      ∀ d ∈ restored.val, g.rows d.name = none)
    (hcontext : parse.views.Input.context cur = .ok context)
    (hknown : synthetic.Context.impl.known (alloc.sync.Arc.deref context) = .ok known)
    (hdeps : inductive.dependencies.check cur known inds ctors (alloc.vec.Vec.deref restored) =
      .ok (.Ok ()))
    (hwithout : inductive.without_rules (alloc.vec.Vec.deref restored) = .ok without)
    (hdeclare : inductive.declare cur (alloc.vec.Vec.deref without) = .ok (.Ok (), declared))
    (hcheckRestored : inductive.check_all_restored declared checks (alloc.vec.Vec.deref restored) =
      .ok (.Ok (), restoredChecked, rStore))
    (hcheckRules : inductive.check_computation_rules restoredChecked rStore (alloc.vec.Vec.deref restored) =
      .ok (.Ok (), rulesChecked, cStore))
    (hinstall : inductive.install_rules rulesChecked cStore (alloc.vec.Vec.deref restored) = .ok (out, outStore)) :
    BlockStageInv s k g ctr (ds ++ restored.val) out outStore ∧ ArenasExtend cur out ∧
    ∃ rs, List.Forall₂ (DenotesRow out) restored.val rs ∧
      InstalledPackageT (front ++ rs) b.types.length (totalCtorsT b) pkg := by
  sorry


end BlockStages

/-! ### Front, routing and finish of an accepted safe block, and the witness assembly (m3-inductive §2.1–2.3, §2.5)

S0, S1 and S7 of §2.2 and the composition of the stages into the conclusions of `check_block_reply_safe_run`. -/

section BlockAssembly

open Model
open Leap.SessionTheory (SessionHead DExpr ContainerAt ReplaceQueueAt sessionLitSupport)

/-- The hash set of names `reserve_names` returns and `check_block_with_store` extends. -/
abbrev NameSet := std.collections.hash.set.HashSet U32 rustc_hash.FxBuildHasher alloc.alloc.Global

/-- Membership in a `NameSet`. -/
def NameSet.Mem (used : NameSet) (n : U32) : Prop := (used.map.contents.lookup n).isSome

/-- The former row `install_inductive_metadata` writes for `i` (`inductive.rs:3810-3844`): `i.d` with its final
kind and identity. -/
def blockFinalFormerRow (i : inductive.Ind) (recursive reflexive : Bool) (nested : Usize) (result index : U32) :
    env.Decl :=
  { i.d with
    kind := .Inductive i.params i.indices i.ctors recursive reflexive nested i.all result index
    identity := some (alloc.sync.Arc.new
      (.Inductive i.params i.indices i.ctors i.all nested recursive reflexive i.d.unsafe_)) }

/-- The final former rows, one per submitted former and its index level, in order. -/
def blockFinalFormerRows (inds : List inductive.Ind) (recursive reflexive : Bool) (nested : Usize) (result : U32)
    (idx : List U32) : List env.Decl :=
  (inds.zip idx).map fun (i, index) => blockFinalFormerRow i recursive reflexive nested result index

/-- m3-inductive §2.2 S0: what the front checks of an accepted safe block hand to the routes, at the input `cur`
after `reserved_recursor_names`, with the package store `checks` taken from the represented input `s₁`. -/
structure BlockFrontOut (s₁ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (b : BlockDecl) (first : inductive.Ind) (ps : List Model.Name) (recnames : alloc.vec.Vec U32) (used : NameSet)
    (cur : parse.Input) (checks : nbe.Store) : Prop where
  /-- §2.4 at the empty stage, anchored at the represented input. -/
  stage : BlockStageInv s₁ k g ctr List.nil cur checks
  /-- Only the fields `BlockInputFrame` names have changed since `s₁`. -/
  frame : BlockInputFrame s₁ cur
  /-- The taken store is selected at the context's generation (`take_package_store` runs `stage_store`), and the
  front calls after the take keep the context: `check_block_literals` changes only the string-package flag
  (`check_block_literals_spk`) and `reserved_recursor_names` interns names without inserting a row, so no spelling
  insertion refreshes it. -/
  tag : checks.generation = some cur.context.generation
  inputs : BlockStageSafeInputs cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) first
  denotes : DenotesBlockInputs cur inds.val ctors.val header b
  primary : BlockPrimaryFormersDenote cur (alloc.vec.Vec.deref inds) b
  primaryCount : inds.val.length = b.types.length
  /-- Clause 1 header: the shared universe parameters. -/
  params : first.params.val = b.params ∧ List.Forall₂ (DenotesName cur) first.d.params.val ps
  universes : ps.Nodup
  /-- `check_ind_metadata`: every former carries the block's parameter count, names and universe parameters. -/
  metadata : ∀ i ∈ inds.val, i.params = first.params ∧ i.all = header.names ∧ i.d.params = first.d.params
  /-- `reserve_names` and `check_recursor_names`, in the ghost rows. -/
  fresh : BlockStageFresh g (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recnames.val
  /-- The same, in the model, up to anonymity, which only the successful insertion shows (`insert_arc` refuses handle
  0): the former, constructor and primary recursor names are fresh. -/
  freshModel : ∀ n ∈ inds.val.map (·.d.«name») ++ ctors.val.map (·.d.«name») ++ recnames.val,
    ∀ nm, DenotesName cur n nm → nm ≠ .anonymous → FreshName k.entries nm
  /-- `ordered_ctors` in the lowering: the constructor vector is family-major. -/
  order : CtorsFamilyMajor inds.val ctors.val
  /-- `reserved_recursor_names`: the primary recursor names are the formers' `.rec` names. -/
  recnames : recnames.val.length = b.types.length ∧
    ∀ j : Fin b.types.length, ∃ n, recnames.val[j.val]? = some n ∧
      DenotesName cur n (.str (b.types[j]).sig.name "rec")
  /-- `reject_block_nested_names`: no submitted name has the reserved root `_nested`. -/
  nestedFree : ∀ n ∈ inds.val.map (·.d.«name») ++ ctors.val.map (·.d.«name»),
    env.Environment.has_root cur.env n (toStr "_nested") = .ok false
  /-- `check_block_closed`. -/
  closed : (∀ i ∈ inds.val, TermClosed cur.t i.d.ty) ∧ (∀ c ∈ ctors.val, TermClosed cur.t c.d.ty)
  /-- `check_ctor_params` with `uniform`. -/
  uniform : ∀ syn : BlockSyn b, syn.universes = ps → UniformOccsOK b syn
  /-- The names `reserve_names` returned: exactly the submitted names, in range. -/
  used : ∀ n, used.Mem n ↔ n ∈ inds.val.map (·.d.«name») ++ ctors.val.map (·.d.«name»)

/-- Extraction unfolding of an accepted `checkBlockWithStoreReply` (`.Generated`, `inductive.rs:774-819`): the
front checks, `generate_nested`, the `used` extension over the generated rows, `install_inductive_metadata` and
`validate_all`, each with its equation. -/
theorem check_block_with_store_reply_accepted {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {checks checks' : nbe.Store}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor} {header : inductive.BlockHeader}
    (hcall : checkBlockWithStoreReply reply s checks inds ctors header .Generated = .ok (.Ok (), s', checks')) :
    ∃ (first : inductive.Ind) (recs : Slice inductive.Rec) (input1 input3 input4 input5 : parse.Input)
      (used used' : NameSet) (recnames : alloc.vec.Vec U32) (generated : alloc.vec.Vec env.Decl)
      (recursive reflexive : Bool) (nested : Usize) (result : U32) (idx : alloc.vec.Vec U32),
      inds.val[0]? = some first ∧ recs.val = List.nil ∧
      inductive.check_block_closed s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (.Ok ()) ∧
      inductive.check_block_literals s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
        .ok (.Ok (), input1) ∧
      inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs = .ok (.Ok used) ∧
      inductive.check_ind_metadata (alloc.vec.Vec.deref inds) header.np (alloc.vec.Vec.deref header.ps)
        (alloc.vec.Vec.deref header.names) first.d.unsafe_ = .ok (.Ok ()) ∧
      inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref header.ps) header.np
        (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref header.levels) first.d.unsafe_ = .ok (.Ok ()) ∧
      inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
        .ok (.Ok ()) ∧
      inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, input3) ∧
      inductive.check_recursor_names input3 (alloc.vec.Vec.deref recnames) (alloc.vec.Vec.deref header.names)
        (alloc.vec.Vec.deref ctors) = .ok (.Ok ()) ∧
      generateNestedReply reply input3 checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
        (alloc.vec.Vec.deref recnames) .Generated =
        .ok (.Ok (generated, recursive, reflexive, nested, result, idx), input4, checks') ∧
      (∀ n, used'.Mem n ↔ used.Mem n ∨ ∃ d ∈ generated.val, d.«name» = n) ∧
      inductive.install_inductive_metadata input4 (alloc.vec.Vec.deref inds) recursive reflexive nested result
        (alloc.vec.Vec.deref idx) = .ok input5 ∧
      inductive.validate_all input5 used' = .ok (.Ok (), s') := by
  sorry

/-- m3-inductive §2.2 S0 (`inductive.rs:788-799`): the front checks of an accepted safe block, run on the package
store taken from the represented input `s₁`, establish the empty-stage invariant and the front facts of
`BlockFrontOut` (clause 1 header, freshness through `taken` with `blockFresh_of_freshName`, `UniformOccsOK`,
closedness, the reserved `_nested` root, the primary recursor names). -/
private theorem block_stage_front {s₁ s cur input1 : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {recs : Slice inductive.Rec}
    {used : NameSet} {recnames : alloc.vec.Vec U32}
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k)
    (htake : parse.Input.take_package_store s₁ = .ok (checks, s))
    (hwf : BlockInputsWF s₁ inds.val ctors.val) (hhdr : BlockHeaderWF s₁ header)
    (hden : DenotesBlockInputs s₁ inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hfirst : inds.val[0]? = some first) (hrecs : recs.val = List.nil)
    (hclosed : inductive.check_block_closed s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok (.Ok ()))
    (hlit : inductive.check_block_literals s (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok (.Ok (), input1))
    (hreserve : inductive.reserve_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) recs =
      .ok (.Ok used))
    (hmeta : inductive.check_ind_metadata (alloc.vec.Vec.deref inds) header.np (alloc.vec.Vec.deref header.ps)
      (alloc.vec.Vec.deref header.names) first.d.unsafe_ = .ok (.Ok ()))
    (hctorp : inductive.check_ctor_params input1 (alloc.vec.Vec.deref ctors) (alloc.vec.Vec.deref header.ps)
      header.np (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref header.levels) first.d.unsafe_ =
      .ok (.Ok ()))
    (hnested : inductive.reject_block_nested_names input1 (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) =
      .ok (.Ok ()))
    (hrecn : inductive.reserved_recursor_names input1 (alloc.vec.Vec.deref header.names) = .ok (recnames, cur))
    (hcheckrec : inductive.check_recursor_names cur (alloc.vec.Vec.deref recnames)
      (alloc.vec.Vec.deref header.names) (alloc.vec.Vec.deref ctors) = .ok (.Ok ())) :
    ∃ ps, BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks := by
  sorry

/-- m3-inductive §2.3 S1: when `may_have_nested` answers `false`, the discovery run of the nested route would create
no auxiliary for any catalogue of rows of `logical k.entries` (`ContainerCatalogueT`; its containers are rows the
physical screen sees through the stage invariant's row denotation), so the flat run is the nested run with an empty
registry. -/
private theorem block_stage_route_flat {s₁ cur : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {inds : Slice inductive.Ind}
    {ctors : Slice inductive.Ctor} {header : inductive.BlockHeader} {b : BlockDecl} {ps : List Model.Name}
    {seeds : List (List (DExpr SessionHead))}
    (hstage : BlockStageInv s₁ k g ctr List.nil cur checks)
    (hden : DenotesBlockInputs cur inds.val ctors.val header b)
    (hwf : BlockInputsWF cur inds.val ctors.val)
    (hunivs : ∀ i₀ rest, inds.val = i₀ :: rest → List.Forall₂ (DenotesName cur) i₀.d.params.val ps)
    (hseeds : List.Forall₂ (fun (i : IndDecl) (ss : List (DExpr SessionHead)) =>
      List.Forall₂ (fun (c : CtorDecl) (seed : DExpr SessionHead) =>
        (OpenTerm.toClosedDExpr c.sig.type.toOpen).bind (DExpr.peelPis b.params) = some seed) i.ctors ss)
      b.types seeds)
    (hmay : inductive.may_have_nested cur inds ctors .Generated = .ok false) :
    ∀ containers : List (Model.Name × ContainerAt SessionHead Model.Name),
      ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds →
      ReplaceQueueAt (fun hd => match hd with
          | .name n => (containers.find? (·.1 == n)).map Prod.snd
          | .priv _ => none)
        ((b.types.map (·.sig.name)).map SessionHead.name) SessionHead.priv sessionLitSupport
        b.params (ps.map RawUniv.param) List.nil seeds seeds List.nil := by
  sorry

/-- m3-inductive §2.1: the types of the safe formers and constructors of `rows` mention only safe rows of `rows`, the
model form of `SafeBlockRefs`. -/
def SafeRowRefs (rows : List Row) : Prop :=
  ∀ r ∈ rows, r.unsafeFlag = false → (r.kind.isFormer = true ∨ ∃ ind np nf, r.kind = .ctor ind np nf) →
    ∀ e, OpenTerm.toClosedDExpr r.type.toOpen = some e → ∀ n ∈ Model.DExpr.constNames e,
      ∃ r' ∈ rows, r'.name = n ∧ r'.unsafeFlag = false ∧ r'.partialFlag = false

/-- m3-inductive §2.1: `RepRows`' `SafeBlockRefs` read through the row denotation. -/
theorem rep_safe_row_refs {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) : SafeRowRefs (logical k.entries) := by
  sorry

/-- m3-inductive §2.1, the catalogue on either route: when every name the seeds mention is a block former or a safe
row of `logical k.entries` (the acceptance of the stage that checks the submitted constructors: S4 on the flat
route), the safe formers reachable from the seeds through `DExpr.constNames` and the constructors of rows already
taken, each with its siblings and constructor trees (`Model.Inv`'s rows), form a `ContainerCatalogueT`. -/
private theorem block_catalogue {k : Model.K} {b : BlockDecl} {seeds : List (List (DExpr SessionHead))}
    (hinv : Model.Inv k) (hrefs : SafeRowRefs (logical k.entries))
    (hfresh : ∀ n ∈ b.types.map (·.sig.name), n ∉ (logical k.entries).map (·.name))
    (hresolved : BlockSeedRefs (logical k.entries) b seeds) :
    ∃ containers, ContainerCatalogueT (logical k.entries) (b.types.map (·.sig.name)) containers seeds := by
  sorry

/-- m3-inductive §2.4: an accepted `generate_nested` (either route) changes only the fields `BlockInputFrame`
names; the routes compose it with `BlockFrontOut.frame`. -/
theorem generate_nested_reply_frame {reply : env.Environment → DeclMapReply} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {idx : alloc.vec.Vec U32}
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : generateNestedReply reply input checks inds ctors recnames .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    BlockInputFrame input out := by
  sorry

/-- What a route (flat: S1, S2–S6; nested: S1, N1–N6) hands to S7 for an accepted `generate_nested` returning
`(generated, recursive, reflexive, nested, result, idx)` at `out`: the stage invariant over the provisional former
rows (S3's or N5's), the constructor rows and the generated rows; the denotation `rs` of the final rows
`install_inductive_metadata` will write, which is arena-only and so can be stated before the install; the witness
`syn` with the returned flags; the layout; the freshness of the generated rows' names; the stage rows' names are not
the anonymous handle (their insertions succeeded, `insert_arc` refuses handle 0); the safe-row references of the new
former and constructor types (`SafeBlockRefs`, from S2's and S4's acceptance); the `BlockEv` fields at every
host of a reference-closed cone (§2.5); and the cone property of the rows (§2.9). -/
def BlockRouteOk (s₁ : parse.Input) (k : Model.K) (g : RepGhost) (ctr : Nat) (sp : List Model.Name)
    (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor) (header : inductive.BlockHeader)
    (b : BlockDecl) (first : inductive.Ind)
    (generated : alloc.vec.Vec env.Decl) (recursive reflexive : Bool) (nested : Usize) (result : U32)
    (idx : alloc.vec.Vec U32) (out : parse.Input) (outStore : nbe.Store) : Prop :=
  ∃ (recStage : Bool) (syn : BlockSyn b) (rs : List Model.Row),
    BlockStageInv s₁ k g ctr
      (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) out outStore ∧
    BlockInputFrame s₁ out ∧
    idx.val.length = inds.val.length ∧ result.val < arenaLen out.t.u.levels ∧
    (∀ lv ∈ idx.val, lv.val < arenaLen out.t.u.levels) ∧
    List.Forall₂ (DenotesRow out)
      (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rs ∧
    syn.recursive = recursive ∧ syn.reflexive = reflexive ∧ syn.registry.length = nested.val ∧
    BlockLayoutPos (logical k.entries) b syn rs ∧
    (∀ d ∈ generated.val, ∀ nm, DenotesName out d.«name» nm → FreshName k.entries nm) ∧
    (∀ d ∈ blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val, d.«name».val ≠ 0) ∧
    (∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors), ∀ m, MentionsName out.t d.ty m →
      ∃ d', rowsAfter g.rows (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) m = some d' ∧
        d'.unsafe_ = false ∧ d'.«partial» = false) ∧
    BlockAtHosts k b sp rs (fun P ν =>
      Nonempty (BlockEv P (b.rename ν)
        ((syn.keep fun n => (coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
    RefsInCone sp k.entries (.inductive b.params b.types) rs

/-- m3-inductive §2.2 flat route (S1 `false`, then S2–S6 through `generate`): composes `block_stage_route_flat`,
`block_stage_formers`, `block_stage_declare_formers`, `block_stage_ctors`, `block_stage_elimination` and
`block_stage_generate`, with the public constructor fields of `syn` taken from S4 and the catalogue from S4's
acceptance (§2.1). -/
private theorem block_route_flat {s₁ cur out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks outStore : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {result : U32} {idx : alloc.vec.Vec U32}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hmay : inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok false)
    (hgen : inductive.generate cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) = .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore)) :
    BlockRouteOk s₁ k g ctr sp inds ctors header b first generated recursive reflexive 0#usize result idx
      out outStore := by
  sorry

/-- m3-inductive §2.2 nested route (S1 `true`, then N1–N6): composes `block_stage_discover`,
`block_stage_group_names`, `block_stage_auxiliary` under the during-save invariant, `check_zero_rank_restores_stage`
(N4), `block_stage_public` and `block_stage_install_restored`, choosing the private names per host (§2.5). -/
private theorem block_route_nested {reply : env.Environment → DeclMapReply} {s₁ cur out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks outStore : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hmay : inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors) .Generated =
      .ok true)
    (hrun : generateNestedReply reply cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    BlockRouteOk s₁ k g ctr sp inds ctors header b first generated recursive reflexive nested result idx
      out outStore := by
  sorry

/-- Extraction unfolding of `generateNestedReply` on the flat branch: `may_have_nested` answered `false` and
`generate` returned the package with `nested = 0`. -/
theorem generate_nested_reply_flat {reply : env.Environment → DeclMapReply} {input out : parse.Input}
    {checks outStore : nbe.Store} {inds : Slice inductive.Ind} {ctors : Slice inductive.Ctor}
    {recnames : Slice U32} {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize}
    {result : U32} {idx : alloc.vec.Vec U32}
    (hmay : inductive.may_have_nested input inds ctors .Generated = .ok false)
    (hrun : generateNestedReply reply input checks inds ctors recnames .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    nested = 0#usize ∧
    inductive.generate input checks inds ctors recnames =
      .ok (.Ok (generated, recursive, reflexive, result, idx), out, outStore) := by
  unfold generateNestedReply at hrun
  rw [hmay] at hrun
  simp only [bind_ok, Bool.false_eq_true, ↓reduceIte] at hrun
  obtain ⟨⟨r, input1, checks1⟩, hgen, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  cases r with
  | Ok val =>
    obtain ⟨generated', recursive', reflexive', result', idx'⟩ := val
    cases Result.ok_injective hrun
    exact ⟨rfl, hgen⟩
  | Err e =>
    cases Result.ok_injective hrun

/-- The routes (§2.2): an accepted `generate_nested` after S0 gives `BlockRouteOk`. Splits on `may_have_nested`. -/
private theorem block_route_ok {reply : env.Environment → DeclMapReply} {s₁ cur out : parse.Input}
    {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks outStore : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used : NameSet}
    {generated : alloc.vec.Vec env.Decl} {recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32}
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used cur checks)
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k) (hsp : BlockStageSpells k sp)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : generateNestedReply reply cur checks (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      (alloc.vec.Vec.deref recnames) .Generated =
      .ok (.Ok (generated, recursive, reflexive, nested, result, idx), out, outStore)) :
    BlockRouteOk s₁ k g ctr sp inds ctors header b first generated recursive reflexive nested result idx
      out outStore := by
  have hmay : ∃ m, inductive.may_have_nested cur (alloc.vec.Vec.deref inds) (alloc.vec.Vec.deref ctors)
      .Generated = .ok m := by
    unfold generateNestedReply at hrun
    obtain ⟨m, hm, _⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
    exact ⟨m, hm⟩
  obtain ⟨m, hm⟩ := hmay
  cases m with
  | false =>
    obtain ⟨rfl, hgen⟩ := generate_nested_reply_flat hm hrun
    exact block_route_flat hfront hrep hinv hsp hm hgen
  | true => exact block_route_nested hfront hrep hinv hsp hreply hm hrun

/-- m3-inductive §2.2 S7 (`inductive.rs:816-818`): `install_inductive_metadata` overwrites the provisional former
rows by the final ones at the same names, and `validate_all` accepts every row the block installed. With the
entry `Rep` for the positive clauses of `Rep` that read the fields `BlockInputFrame` keeps (the jobs, the pool, the
fingerprints, …) and the stage invariant's frame for the rest, this gives freshness and
`ReservedOK` of the installed rows `rs`, arena growth from the represented input, the checker store's holder at the
output, and `Rep` of the model state extended by the checked entry up to the package verdicts that
`return_package_verdicts` writes next. -/
private theorem block_stage_finish {s₁ cur cur' out : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {checks : nbe.Store} {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : BlockDecl} {first : inductive.Ind} {ps sp : List Model.Name}
    {recnames : alloc.vec.Vec U32} {used used' : NameSet}
    {front : parse.Input} {frontStore : nbe.Store}
    {generated : alloc.vec.Vec env.Decl} {recStage recursive reflexive : Bool} {nested : Usize} {result : U32}
    {idx : alloc.vec.Vec U32} {rs : List Model.Row}
    (hrep : Rep s₁ k g ctr) (hinv : Model.Inv k)
    (hfront : BlockFrontOut s₁ k g ctr inds ctors header b first ps recnames used front frontStore)
    (hmid : BlockStageInv s₁ k g ctr
      (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) cur checks)
    (hframe : BlockInputFrame s₁ cur)
    (hidx : idx.val.length = inds.val.length) (hres : result.val < arenaLen cur.t.u.levels)
    (hidxIn : ∀ lv ∈ idx.val, lv.val < arenaLen cur.t.u.levels)
    (hden : List.Forall₂ (DenotesRow cur)
      (blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) rs)
    (hgenFresh : ∀ d ∈ generated.val, ∀ nm, DenotesName cur d.«name» nm → FreshName k.entries nm)
    (hnamed : ∀ d ∈ blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val, d.«name».val ≠ 0)
    (hnodup : (rs.map (·.name)).Nodup)
    (hrefs : ∀ d ∈ blockFinalFormerRows inds.val recursive reflexive nested result idx.val ++
        blockCtorRows first (alloc.vec.Vec.deref ctors), ∀ m, MentionsName cur.t d.ty m →
      ∃ d', rowsAfter g.rows (blockFormerRows first (alloc.vec.Vec.deref inds) header.names recStage result idx ++
        blockCtorRows first (alloc.vec.Vec.deref ctors) ++ generated.val) m = some d' ∧
        d'.unsafe_ = false ∧ d'.«partial» = false)
    (hused : ∀ n, used'.Mem n ↔ used.Mem n ∨ ∃ d ∈ generated.val, d.«name» = n)
    (hinstall : inductive.install_inductive_metadata cur (alloc.vec.Vec.deref inds) recursive reflexive nested result
      (alloc.vec.Vec.deref idx) = .ok cur')
    (hvalid : inductive.validate_all cur' used' = .ok (.Ok (), out)) :
    BlockFresh (logical k.entries) (flaggedNames k.entries) rs ∧
    (∀ r ∈ rs, ReservedOK (logical k.entries) r) ∧
    ArenasExtend s₁ out ∧
    HolderOK out.t out.env checks.verdict_known checks.native ∧
    ∃ g' oldVerdicts,
      Rep { out with package_verdicts := oldVerdicts }
        { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  sorry

/-- `return_package_verdicts` writes the checker store's verdicts into the input and changes nothing else. -/
theorem return_package_verdicts_eq {s s' : parse.Input} {checks : nbe.Store}
    (hcall : parse.Input.return_package_verdicts s checks = .ok s') :
    s' = { s with package_verdicts := (checks.verdict_known, checks.native) } := by
  unfold parse.Input.return_package_verdicts at hcall
  obtain ⟨p, hp, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  unfold nbe.Store.into_verdicts at hp
  cases Result.ok_injective hp
  cases Result.ok_injective hcall
  rfl

/-- m3-inductive §2.1–2.5, the witness assembly: S0 (`block_stage_front`), the routes (`block_route_ok`), S7
(`block_stage_finish`) and `return_package_verdicts_rep` give the conclusions of `check_block_reply_safe_run` at
the spelled list `sp` of the names resolving in `logical k.entries`. -/
private theorem check_block_reply_safe_assembly {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ (rs : List Model.Row) (sp : List Model.Name) (syn : Model.BlockSyn b) (g' : RepGhost),
      sp ⊆ Model.spelledNames ∧
      (∀ nm, nm ∈ Model.spelledNames → (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp) ∧
      Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
      (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
      Model.BlockLayoutPos (Model.logical k.entries) b syn rs ∧
      BlockAtHosts k b sp rs (fun P ν =>
        Nonempty (BlockEv P (b.rename ν)
          ((syn.keep fun n => (coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨(.inductive b.params b.types), rs, true, sp⟩] } g' ctr := by
  classical
  let sp := Model.spelledNames.filter fun nm => decide (∃ r ∈ Model.logical k.entries, r.name = nm)
  have hsp : BlockStageSpells k sp :=
    ⟨fun nm hm => (List.mem_filter.mp hm).1,
     fun nm hm hr => List.mem_filter.mpr ⟨hm, decide_eq_true hr⟩⟩
  unfold checkBlockReply at hrun
  obtain ⟨⟨checks, taken⟩, htake, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  obtain ⟨⟨result, checked, checks'⟩, hcheck, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  obtain ⟨returned, hreturn, hrun⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hrun
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrun)
  obtain ⟨first, recs, input1, input3, input4, input5, used, used', recnames, generated, recursive, reflexive,
    nested, resLevel, idx, hfirst, hrecs, hclosed, hlit, hreserve, hmeta, hctorp, hnested, hrecn, hcheckrec,
    hgen, hused, hinstall, hvalid⟩ := check_block_with_store_reply_accepted hcheck
  obtain ⟨ps, hfront⟩ := block_stage_front hrep hinv htake hwf hhdr hden hidC hord hsafe hfirst hrecs hclosed hlit
    hreserve hmeta hctorp hnested hrecn hcheckrec
  obtain ⟨recStage, syn, rs, hmid, hframe, hidx, hres, hidxIn, hrows, -, -, -, hpos, hgenFresh, hnamed, hrefs,
    hhosts, hcone⟩ :=
    block_route_ok (sp := sp) hfront hrep hinv hsp hreply hgen
  obtain ⟨hfresh, hreserved, hext, hholder, g', pv, hrep'⟩ :=
    block_stage_finish (sp := sp) hrep hinv hfront hmid hframe hidx hres hidxIn hrows hgenFresh hnamed
      hpos.2.2.2.2.2.2.2.1 hrefs hused hinstall hvalid
  refine ⟨rs, sp, syn, g', hsp.1, hsp.2, hfresh, hreserved, hpos, hhosts, hcone, ?_, ?_⟩
  · rw [return_package_verdicts_eq hreturn]
    exact Layered.Sim.ArenasExtend.trans hext arenasExtend_of_packageVerdicts
  · exact return_package_verdicts_rep (oldVerdicts := pv) hrep' hholder hreturn

end BlockAssembly

/-! ### `add_typed`, top down (`stateful-layer-m3-inductive.md` §1.1, §1.6, §2, paper-repin) -/

/-- m3-inductive §1.1 and §2.2 S0 input lowering: `add_typed`'s loop validates every former and constructor
signature by `into_decl`, `block_header` allocates the shared universe parameters, and `ordered_ctors` orders the
constructors. Either the call is refused with the failed core, or it reaches `check_block` on lowered inputs that
are well formed, whose constructors carry no identity (`into_decl`), with `Rep` kept across the level allocation;
on acceptance the lowered inputs denote the submitted block (S0 `reserve_names` makes the former names distinct, so
the lowering order matches the submitted lists). -/
theorem add_typed_reply_lower {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hcall : addTypedReply reply s block = .ok (r, s')) :
    (∃ err, r = .Err err ∧ IndFailCore s k g ctr s') ∨
    ∃ (s₁ : parse.Input) (inds : alloc.vec.Vec inductive.Ind) (ctors : alloc.vec.Vec inductive.Ctor)
      (header : inductive.BlockHeader) (b : Model.BlockDecl),
      ArenasExtend s s₁ ∧ Rep s₁ k g ctr ∧
      BlockInputsWF s₁ inds.val ctors.val ∧ BlockHeaderWF s₁ header ∧
      (∀ c ∈ ctors.val, c.d.identity = none) ∧ CtorsFamilyMajor inds.val ctors.val ∧
      (r = .Ok () → DenotesInductiveBlock s block b ∧ DenotesBlockInputs s₁ inds.val ctors.val header b) ∧
      checkBlockReply reply s₁ inds ctors header .Generated = .ok (r, s') := by
  sorry

/-- m3-inductive §2.1–2.5 (stages S0–S7 / N1–N6 of §2.2 under the intra-call invariant of §2.4): an accepted run
on a safe block gives the installed rows `rs`, the entry spellings `sp` fixed at S0 (resolved before any row of the
block, with the reverse coverage `add_typed_refs_in_cone` needs), the witness `syn` of §2.1 with `BlockLayoutPos`,
freshness and reserved-name admissibility, the `BlockEv` fields at every host of a reference-closed cone (§2.5), the
cone property of the installed rows (§2.9, from the run's own footprint), arena growth and `Rep` of the state
extended by the checked entry. -/
theorem check_block_reply_safe_run {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ (rs : List Model.Row) (sp : List Model.Name) (syn : Model.BlockSyn b) (g' : RepGhost),
      sp ⊆ Model.spelledNames ∧
      (∀ nm, nm ∈ Model.spelledNames → (∃ r ∈ Model.logical k.entries, r.name = nm) → nm ∈ sp) ∧
      Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs ∧
      (∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r) ∧
      Model.BlockLayoutPos (Model.logical k.entries) b syn rs ∧
      (Model.RowRefsClosed (Model.cone sp k.entries (.inductive b.params b.types) rs) →
        ∀ (P : Model.Pred) (ν : Model.Renaming),
        Model.Hosts P ν (Model.cone sp k.entries (.inductive b.params b.types) rs) → Model.RecStable ν rs →
        (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) →
        Nonempty (Model.BlockEv P (b.rename ν)
          ((syn.keep fun n => (Model.coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν))) ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨(.inductive b.params b.types), rs, true, sp⟩] } g' ctr :=
  check_block_reply_safe_assembly hrep hinv hwf hhdr hden hidC hord hsafe hreply hrun

/-- m3-inductive §2.5 with m1c (`BlockRows`, `BlockCheckEv`, `blockLayoutPos_hosts`): freshness, reserved-name
admissibility and the layout of a safe block give `RowsOf`; the layout carried to each host and the `BlockEv` there
give `Checks`. -/
theorem safe_block_rows_checks {k : Model.K} {b : Model.BlockDecl} {syn : Model.BlockSyn b}
    {rs : List Model.Row} {sp : List Model.Name}
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hfresh : Model.BlockFresh (Model.logical k.entries) (Model.flaggedNames k.entries) rs)
    (hres : ∀ r ∈ rs, Model.ReservedOK (Model.logical k.entries) r)
    (hpos : Model.BlockLayoutPos (Model.logical k.entries) b syn rs)
    (hev : (Model.RowRefsClosed (Model.cone sp k.entries (.inductive b.params b.types) rs) →
        ∀ (P : Model.Pred) (ν : Model.Renaming),
        Model.Hosts P ν (Model.cone sp k.entries (.inductive b.params b.types) rs) → Model.RecStable ν rs →
        (∀ r ∈ rs, (r.rename ν).name ∉ P.rows.map (·.name)) →
        Nonempty (Model.BlockEv P (b.rename ν)
          ((syn.keep fun n => (Model.coneClosed sp k.entries (.inductive b.params b.types) rs).contains n).rename ν)))) :
    Model.RowsOf k.entries (.inductive b.params b.types) rs ∧ Model.Checks sp k.entries (.inductive b.params b.types) rs := by
  have hnotUnsafe : b.isUnsafe = false :=
    List.any_eq_false.mpr fun t ht hunsafe => by
      have h := List.all_eq_true.mp hsafe t ht
      simp [hunsafe] at h
  constructor
  · change Model.BlockRows (Model.logical k.entries) (Model.flaggedNames k.entries) b rs
    exact ⟨hfresh, hres, by
      rw [hnotUnsafe]
      exact ⟨syn, hpos⟩⟩
  · intro hclosed P ν hhost hstable
    change Nonempty (Model.BlockCheckEv P (b.rename ν) (rs.map (·.rename ν)))
    refine ⟨fun _ hnames => ?_⟩
    let ev := Classical.choice (hev hclosed P ν hhost hstable
      (fun r hr => hnames _ (List.mem_map_of_mem hr)))
    exact ⟨_, ⟨Model.blockLayoutPos_hosts (sp := sp) hpos P ν hhost hstable⟩, ev⟩

/-- m3-inductive §2.6: an accepted `check_block` on a safe block (every former and constructor safe) runs the
stages S0–S7 (flat route) or S0, S1, N1–N6, S7 (nested route) of §2.2 under the intra-call invariant of §2.4, and
the witness of §2.1 gives `BlockRows` and `BlockCheckEv`: the installed rows `rs` satisfy `RowsOf`, `Checks` at a
spelled list, and `RefsInCone` (§2.9), and `Rep` holds of the extended model state. -/
theorem check_block_reply_safe_ok {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {inds : alloc.vec.Vec inductive.Ind} {ctors : alloc.vec.Vec inductive.Ctor}
    {header : inductive.BlockHeader} {b : Model.BlockDecl}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hwf : BlockInputsWF s inds.val ctors.val) (hhdr : BlockHeaderWF s header)
    (hden : DenotesBlockInputs s inds.val ctors.val header b)
    (hidC : ∀ c ∈ ctors.val, c.d.identity = none)
    (hord : CtorsFamilyMajor inds.val ctors.val)
    (hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : checkBlockReply reply s inds ctors header .Generated = .ok (.Ok (), s')) :
    ∃ rs sp g',
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      Model.RefsInCone sp k.entries (.inductive b.params b.types) rs ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  obtain ⟨rs, sp, syn, g', hsp, -, hfresh, hres, hpos, hev, hcone, hext, hrep'⟩ :=
    check_block_reply_safe_run hrep hinv hwf hhdr hden hidC hord hsafe hreply hrun
  obtain ⟨hrows, hchecks⟩ := safe_block_rows_checks hsafe hfresh hres hpos hev
  exact ⟨rs, sp, g', hsp, hrows, hchecks, hcone, hext, hrep'⟩

/-- Body-level §1 ↔ §2 contract on acceptance (both `Arc::get_mut` branches of `save_decls`):
`addTypedReply` validates all type and constructor handles via `into_decl`, installs `rs`,
establishes `DenotesInductiveBlock`, `RowsOf`, `Checks` at `sp ⊆ spelledNames`, and `RefsInCone` on
safe blocks, preserves `ArenasExtend`, and restores `Rep` for `k` extended by the checked inductive
entry. Proof route: `Check.inductive_declare_entry_sound` (`Check/InductiveDeclareEntry`), with
`Check.check_block_nested_ok` (`Check/CheckBlockNested`) and `Check.check_container_levels_cert`
(`Check/NestedSetSupported`) for nested blocks. -/
theorem inductive_add_typed_body_ok {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : addTypedReply reply s block = .ok (.Ok (), s')) :
    ∃ b sp rs g',
      DenotesInductiveBlock s block b ∧
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr := by
  rcases add_typed_reply_lower hrep hrun with ⟨err, h, -⟩ | ⟨s₁, inds, ctors, header, b, hext, hrep₁, hwf, hhdr,
      hidC, hord, hdens, hcb⟩
  · cases h
  · obtain ⟨hdenB, hden⟩ := hdens rfl
    cases hsafe : (b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag))
    · obtain ⟨rs, sp, g', hsp, hrows, hchecks, hext', hrep'⟩ :=
        inductive_unsafe_block_body_sim hrep₁ hinv hwf hhdr hden hidC hsafe hreply hcb
      exact ⟨b, sp, rs, g', hdenB, hsp, hrows, hchecks, (fun h => by rw [hsafe] at h; cases h), hext.trans hext', hrep'⟩
    · obtain ⟨rs, sp, g', hsp, hrows, hchecks, hcone, hext', hrep'⟩ :=
        check_block_reply_safe_ok hrep₁ hinv hwf hhdr hden hidC hord hsafe hreply hcb
      exact ⟨b, sp, rs, g', hdenB, hsp, hrows, hchecks, fun _ => hcone, hext.trans hext', hrep'⟩

/-- Body-level §1 ↔ §2 contract on refusal (both `Arc::get_mut` branches of `save_decls`): every
error exit from `addTypedReply` (including unknown handles refused inside `into_decl`) preserves
`IndFailCore`. -/
theorem inductive_add_typed_body_err {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hrun : addTypedReply reply s block = .ok (.Err err, s')) :
    IndFailCore s k g ctr s' := by
  rcases add_typed_reply_lower hrep hrun with ⟨err', -, hcore⟩ | ⟨s₁, inds, ctors, header, b, hext, hrep₁, hwf, hhdr,
      -, -, -, hcb⟩
  · exact hcore
  · exact (inductive_check_block_body_frame hext hrep₁ hwf hhdr hreply hcb).2

/-- Source-level corollary of `inductive_add_typed_body_ok` at `deviceReply`. -/
theorem inductive_add_typed_ok {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hrun : inductive.add_typed s block = .ok (.Ok (), s')) :
    ∃ b sp rs g',
      DenotesInductiveBlock s block b ∧
      sp ⊆ Model.spelledNames ∧
      Model.RowsOf k.entries (.inductive b.params b.types) rs ∧
      Model.Checks sp k.entries (.inductive b.params b.types) rs ∧
      ((b.types.all fun t => !t.unsafeFlag && t.ctors.all (!·.unsafeFlag)) = true →
        Model.RefsInCone sp k.entries (.inductive b.params b.types) rs) ∧
      ArenasExtend s s' ∧
      Rep s' { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] } g' ctr :=
  inductive_add_typed_body_ok hrep hinv deviceReply_arcReplyOK
    (by rw [inductive_add_typed_eq_deviceReply]; exact hrun)

/-- Source-level corollary of `inductive_add_typed_body_err` at `deviceReply`. -/
theorem inductive_add_typed_err {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {block : declaration.InductiveBlock}
    {err : error_ast.Error error.Diagnostic}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hrun : inductive.add_typed s block = .ok (.Err err, s')) :
    IndFailCore s k g ctr s' :=
  inductive_add_typed_body_err hrep hinv deviceReply_arcReplyOK
    (by rw [inductive_add_typed_eq_deviceReply]; exact hrun)

/-- Verbatim body-level extraction of `declaration.Input.declare_inner` (`Funs.lean:86417-86492`)
with only `inductive.add_typed` replaced by `addTypedReply reply`. -/
def declareInnerReply (reply : env.Environment → DeclMapReply)
    (self : parse.Input) (declaration1 : declaration.Declaration) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← declaration.identical.Input.identical_redeclaration self declaration1
  match r with
  | core.result.Result.Ok val =>
    if val
    then Result.ok (core.result.Result.Ok (), self)
    else
      match declaration1 with
      | declaration.Declaration.Axiom signature unsafe_ =>
        let r1 ←
          declaration.Signature.into_decl signature self env.Kind.Axiom unsafe_
            false
        match r1 with
        | core.result.Result.Ok val1 =>
          parse.Input.declaration self val1 none false
        | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
      | declaration.Declaration.Definition signature value hints safety =>
        let r1 ← declaration.Input.valid_expr self value
        match r1 with
        | core.result.Result.Ok _ =>
          let b ←
            match safety with
            | declaration.Safety.Unsafe => Result.ok true
            | _ => Result.ok false
          let b1 ←
            match safety with
            | declaration.Safety.Partial => Result.ok true
            | _ => Result.ok false
          let r2 ←
            declaration.Signature.into_decl signature self (env.Kind.Definition
              value hints) b b1
          match r2 with
          | core.result.Result.Ok val1 =>
            parse.Input.declaration self val1 (some value) false
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
        | core.result.Result.Err _ => Result.ok (r1, self)
      | declaration.Declaration.Theorem signature value =>
        let r1 ← declaration.Input.valid_expr self value
        match r1 with
        | core.result.Result.Ok _ =>
          let r2 ←
            declaration.Signature.into_decl signature self env.Kind.Opaque
              false false
          match r2 with
          | core.result.Result.Ok val1 =>
            parse.Input.typed_theorem self val1 value
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
        | core.result.Result.Err _ => Result.ok (r1, self)
      | declaration.Declaration.Opaque signature value unsafe_ =>
        let r1 ← declaration.Input.valid_expr self value
        match r1 with
        | core.result.Result.Ok _ =>
          let r2 ←
            declaration.Signature.into_decl signature self env.Kind.Opaque
              unsafe_ false
          match r2 with
          | core.result.Result.Ok val1 =>
            parse.Input.declaration self val1 (some value) false
          | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
        | core.result.Result.Err _ => Result.ok (r1, self)
      | declaration.Declaration.Inductive block =>
        let (result, self1) ← addTypedReply reply self block
        parse.Input.finish_package self1 result
      | declaration.Declaration.Quotient signature kind =>
        let kind1 ← declaration.QuotientKind.as_str kind
        let s ←
          core.convert.IntoFrom.into
            alloc.string.String.Insts.CoreConvertFromShared0Str kind1
        let r1 ←
          declaration.Signature.into_decl signature self (env.Kind.Quot s)
            false false
        match r1 with
        | core.result.Result.Ok val1 =>
          let (result, self1) ← quotient.declare self val1 kind1
          parse.Input.finish_package self1 result
        | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)
      | declaration.Declaration.MutualDefinitions defs safety =>
        declaration.Input.mutual_definition_block self defs safety
  | core.result.Result.Err e => Result.ok (core.result.Result.Err e, self)

/-- Verbatim body-level extraction of `declaration.Input.declare.closure_1::call_once`
(`Funs.lean:86527-86546`) with only `declaration.Input.declare_inner` replaced by
`declareInnerReply reply`. -/
def declareClosure1Reply (reply : env.Environment → DeclMapReply)
    (c : declaration.Input.declare.closure_1) (_ : Unit) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      declaration.Input.declare.closure_1) := do
  let (b, v, i, d) := c
  if b
  then let (r, i1) ← declareInnerReply reply i d
       Result.ok (r, (b, v, i1, d))
  else
    let s : _root_.Sum (core.result.Result Unit (error_ast.Error
      error.Diagnostic)) Unit ←
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once_loop
        v i 0#usize
    match s with
    | Sum.inl r => Result.ok (r, c)
    | Sum.inr _ =>
      let (r, i1) ← declareInnerReply reply i d
      Result.ok (r, (b, v, i1, d))

/-- Verbatim body-level extraction of
`core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1` (`Funs.lean:86553-86572`)
with only `call_once` replaced by `declareClosure1Reply reply`. -/
def declareAndThenReply (reply : env.Environment → DeclMapReply)
    (self : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (op : declaration.Input.declare.closure_1) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      declaration.Input.declare.closure_1) := do
  let (b, v, i, d) := op
  let (r, b1, back) ←
    match self with
    | core.result.Result.Ok _ =>
      do
      let (r1, c) ← declareClosure1Reply reply op ()
      Result.ok (r1, false, let (_, _, i1, _) := c
                     i1)
    | core.result.Result.Err _ => Result.ok (self, true, i)
  if b1
  then Result.ok (r, (b, v, back, d))
  else Result.ok (r, (b, v, back, d))

/-- Verbatim body-level extraction of `declaration.Input.declare` (`Funs.lean:106945-107001`) with
only `and_thenTupleErrorDiagnosticTupledeclareclosure_1` replaced by `declareAndThenReply reply`. -/
def declareReply (reply : env.Environment → DeclMapReply)
    (self : parse.Input) (declaration1 : declaration.Declaration) :
    Result ((core.result.Result Unit (error_ast.Error error.Diagnostic)) ×
      parse.Input) := do
  let r ← parse.transaction.Input.transaction_ready self
  match r with
  | core.result.Result.Ok _ =>
    let (names, types) ← declaration.Declaration.names declaration1
    let s := alloc.vec.Vec.deref names
    let i ← core.slice.Slice.iter s
    let (b, _) ←
      core.slice.iter.Iter.Insts.CoreIterTraitsIteratorIteratorSharedAT.any
        declaration.Input.declare.closure.Insts.CoreOpsFunctionFnMutTupleShared0U32Bool
        i self.env
    let b1 ← parse.Input.is_root self
    let s1 ←
      if b1
      then
        do
        let s2 := alloc.vec.Vec.deref names
        let r1 ← declaration.Input.root_declaration self s2 (¬ b)
        match r1 with
        | core.result.Result.Ok _ => Result.ok (Sum.inl ())
        | core.result.Result.Err _ => Result.ok (Sum.inr (r1, self))
      else Result.ok (Sum.inl ())
    match s1 with
    | Sum.inl _ =>
      let s2 := alloc.vec.Vec.deref names
      let r1 ← parse.views.Input.screen_copy_names self s2
      let (result, c) ←
        declareAndThenReply reply r1 (¬ b, names, self, declaration1)
      let b2 ← core.result.Result.is_ok result
      if b2
      then
        if ¬ b
        then
          let (_, _, self1, _) := c
          let b3 ← parse.views.Input.in_module self1
          if b3
          then
            let s3 := alloc.vec.Vec.deref names
            let s4 := alloc.vec.Vec.deref types
            let self2 ← parse.views.Input.register_installed self1 s3 s4
            parse.transaction.Input.transaction_result self2 result
          else parse.transaction.Input.transaction_result self1 result
        else
          let (_, _, self1, _) := c
          parse.transaction.Input.transaction_result self1 result
      else
        let (_, _, self1, _) := c
        parse.transaction.Input.transaction_result self1 result
    | Sum.inr p => Result.ok p
  | core.result.Result.Err _ => Result.ok (r, self)

/-- Extraction pins for `declareInnerReply`, `declareClosure1Reply`, `declareAndThenReply`, and
`declareReply` at `deviceReply`. -/
theorem declare_inner_eq_deviceReply (s : parse.Input) (d : declaration.Declaration) :
    declareInnerReply deviceReply s d = declaration.Input.declare_inner s d := by
  sorry

theorem declare_closure1_eq_deviceReply (c : declaration.Input.declare.closure_1) :
    declareClosure1Reply deviceReply c () =
      declaration.Input.declare.closure_1.Insts.CoreOpsFunctionFnOnceTupleTupleResultTupleErrorDiagnostic.call_once
        c () := by
  sorry

theorem declare_and_then_eq_deviceReply
    (r : core.result.Result Unit (error_ast.Error error.Diagnostic))
    (op : declaration.Input.declare.closure_1) :
    declareAndThenReply deviceReply r op =
      core.result.Result.and_thenTupleErrorDiagnosticTupledeclareclosure_1 r op := by
  sorry

theorem declare_eq_deviceReply (s : parse.Input) (d : declaration.Declaration) :
    declareReply deviceReply s d = declaration.Input.declare s d := by
  sorry

/-- Body-level immediate flagged single-row or mutual-definition declaration (`Axiom true`,
`Definition .unsafe/.partial`, `Opaque true`, `MutualDefinitions`): installed directly with
`checked = true` and `Checks` trivial (`Model.Step.declareNow`). Under `Rep`, `ViewsIdle.root`
gives `s.root = false`, so `root_declaration` is dead and every refusal goes through
`transaction_result` (`RepFailed`). -/
theorem declare_flagged_body_sim {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {d : Model.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesDeclaration s raw d)
    (hflag : Model.Immediate d ∧ (∀ np ts, d ≠ .inductive np ts) ∧ (∀ sig qk, d ≠ .quotient sig qk))
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      Model.Step k (.declare d) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  sorry

/-! ### `declare` entry, top down (`stateful-layer-m3-inductive.md` §1.1–1.2, paper-repin `d201d182c2`) -/

/-- m3-inductive §1.2 steps 1–5: under `Rep`, `transaction_ready` passes without mutating the input, the
name reads and the freshness scan are pure, `is_root` and `in_module` are false (`ViewsIdle`), and the run is
the copy-name screen, the inner declaration and `transaction_result`. -/
theorem declare_reply_entry {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ (names : alloc.vec.Vec U32) (fresh : Bool)
      (r1 result : core.result.Result Unit (error_ast.Error error.Diagnostic))
      (c : declaration.Input.declare.closure_1),
      parse.views.Input.screen_copy_names s (alloc.vec.Vec.deref names) = .ok r1 ∧
      declareAndThenReply reply r1 (fresh, names, s, raw) = .ok (result, c) ∧
      (parse.views.Input.in_module c.2.2.1 = .ok false →
        parse.transaction.Input.transaction_result c.2.2.1 result = .ok (r, s')) := by
  have live : parse.transaction.Input.transaction_ready s = .ok (.Ok ()) := by
    simp [parse.transaction.Input.transaction_ready, hrep.1]
  have noRoot : parse.Input.is_root s = .ok false :=
    congrArg Result.ok hrep.2.2.2.2.1.views.root
  unfold declareReply at hcall
  rw [live, bind_ok] at hcall
  obtain ⟨⟨names, types⟩, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨iterator, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨taken, _⟩, _, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  simp only [noRoot, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨screened, screen, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨⟨result, c⟩, dispatched, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  refine ⟨names, _, screened, result, c, screen, dispatched, ?_⟩
  intro noModule
  rcases c with ⟨flag, returnedNames, state, declaration⟩
  change parse.views.Input.in_module state = Result.ok false at noModule
  change
    (do
      let success ← core.result.Result.is_ok result
      if success then
        if ¬ taken then
          let inModule ← parse.views.Input.in_module state
          if inModule then
            let registered ← parse.views.Input.register_installed state (alloc.vec.Vec.deref names)
              (alloc.vec.Vec.deref types)
            parse.transaction.Input.transaction_result registered result
          else parse.transaction.Input.transaction_result state result
        else parse.transaction.Input.transaction_result state result
      else parse.transaction.Input.transaction_result state result) = Result.ok (r, s') at hcall
  cases result <;> simpa [core.result.Result.is_ok, bind_ok, noModule] using hcall

/-- m3-inductive §1.2 step 3 after the inner run: an input that is represented, or that satisfies the failed core,
has idle views (`RepMarks.views`), so it is not in a module and `register_installed` is bypassed. -/
theorem in_module_false {s₀ s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : (∃ k' g', Rep s₁ k' g' ctr) ∨ IndFailCore s₀ k g ctr s₁) :
    parse.views.Input.in_module s₁ = .ok false := by
  have idle : s₁.views.current = none := by
    rcases h with ⟨_, _, rep⟩ | core
    · exact rep.2.2.2.2.1.views.current
    · obtain ⟨_, _, _, _, _, marks, _⟩ := core
      exact marks.views.current
  simp [parse.views.Input.in_module, idle, core.option.Option.is_some]

/-- m3-inductive §1.2 steps 4–6: after the copy-name screen, either the call is refused with the input
unchanged (the screen or the dependency-visibility check fails), or the run is `declare_inner`. -/
theorem declare_and_then_reply_cases {reply : env.Environment → DeclMapReply}
    {s : parse.Input} {raw : declaration.Declaration} {fresh : Bool} {names : alloc.vec.Vec U32}
    {r1 result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    {c : declaration.Input.declare.closure_1}
    (hcall : declareAndThenReply reply r1 (fresh, names, s, raw) = .ok (result, c)) :
    (∃ err, result = .Err err ∧ c.2.2.1 = s) ∨ declareInnerReply reply s raw = .ok (result, c.2.2.1) := by
  unfold declareAndThenReply at hcall
  obtain ⟨⟨value, early, state⟩, chosen, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  let output : core.result.Result Unit (error_ast.Error error.Diagnostic) × declaration.Input.declare.closure_1 :=
    (value, fresh, names, state, raw)
  have returned : Result.ok output = Result.ok (result, c) := by
    simp only [uncurry_apply_pair, ite_self] at hcall
    exact hcall
  have resultEq := Prod.mk.inj (Result.ok_injective returned)
  have stateEq : c.2.2.1 = state :=
    congrArg (fun output : declaration.Input.declare.closure_1 => output.2.2.1) resultEq.2.symm
  rw [← resultEq.1, stateEq]
  cases r1 with
  | Err err =>
    cases Result.ok_injective chosen
    exact .inl ⟨err, rfl, rfl⟩
  | Ok u =>
    obtain ⟨⟨answer, innerState⟩, run, chosen⟩ := Leap.Refinement.Fixpoint.bind_eq_ok chosen
    have answerEq : answer = value := congrArg Prod.fst (Result.ok_injective chosen)
    have inputEq : innerState.2.2.1 = state :=
      congrArg (fun output : _ × Bool × parse.Input => output.2.2) (Result.ok_injective chosen)
    rw [← answerEq, ← inputEq]
    rcases innerState with ⟨returnedFresh, returnedNames, input, returnedDecl⟩
    unfold declareClosure1Reply at run
    by_cases hFresh : fresh = true
    · simp only [hFresh] at run
      obtain ⟨⟨answer, input⟩, inner, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
      cases Result.ok_injective run
      exact .inr inner
    · simp only [hFresh] at run
      obtain ⟨vis, tested, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
      cases vis with
      | inl refusal =>
        obtain ⟨err, rfl⟩ := Session.declare_visibility_loop_err names s 0#usize refusal tested
        cases Result.ok_injective run
        exact .inl ⟨err, rfl, rfl⟩
      | inr _ =>
        obtain ⟨⟨answer, input⟩, inner, run⟩ := Leap.Refinement.Fixpoint.bind_eq_ok run
        cases Result.ok_injective run
        exact .inr inner

/-- m3-inductive §1.2 step 4: an input that has not been mutated satisfies the failed core. -/
theorem IndFailCore.of_rep {s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (hrep : Rep s k g ctr) : IndFailCore s k g ctr s := by
  exact IndFailCore.of_rep_extend (ArenasExtend.refl s) hrep

/-- m3-inductive §1.1 (`IndFailCore`): `transaction_result` on a refusal sets `transaction_failed`, which turns
the failed core into `RepFailed` of the poisoned model state. -/
theorem repFailed_of_indFailCore {s₀ s : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    (h : IndFailCore s₀ k g ctr s) :
    ∃ g', RepFailed { s with transaction_failed := true } { k with failed := true } g' ctr := by
  obtain ⟨_, _, rows, phys, forward, marks, caches⟩ := h
  refine ⟨{ g with rows }, rfl, rfl, ?_, ?_, ?_, ⟨caches.baseHolder, caches.constant⟩⟩
  · cases phys
    constructor <;> assumption
  · intro row member
    obtain ⟨n, raw, present, denotes⟩ := forward row member
    have extend : ArenasExtend s { s with transaction_failed := true } := ArenasExtend.refl s
    exact ⟨n, raw, present, denotes.mono extend⟩
  · refine { marks with views := marks.views.congr rfl rfl, model := ?_ }
    cases marks.model
    constructor <;> assumption

/-- `ArenasExtend` is transitive: each of its prefix and cell-extension clauses is. -/
theorem ArenasExtend.trans {s₀ s₁ s₂ : parse.Input} (h₁ : ArenasExtend s₀ s₁) (h₂ : ArenasExtend s₁ s₂) :
    ArenasExtend s₀ s₂ :=
  Layered.Sim.ArenasExtend.trans h₁ h₂

/-- `ArenasExtend` reads only the arenas, which setting `transaction_failed` leaves alone. -/
theorem ArenasExtend.failOn {s s' : parse.Input} (h : ArenasExtend s s') :
    ArenasExtend s { s' with transaction_failed := true } := by
  exact h

/-- m3-inductive §1.2 step 7 for the installed kinds (m1a §6.2–6.3): `install` installs the denoted row, checked
now (`Immediate`) or deferred, or is refused with the failed core. -/
theorem declare_install_sim {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {rawRow : env.Decl} {val : Option U32} {isThm fp : Bool} {d : Model.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesInstallInput s rawRow val isThm d) (hfp : fp = true → isThm = true)
    (hnotInd : ∀ np ts, d ≠ .inductive np ts)
    (hcall : parse.Input.install s rawRow val isThm fp = .ok (r, s₁)) :
    ArenasExtend s s₁ ∧
    (r = .Ok () → ∃ k' g', Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, r = .Err err → IndFailCore s k g ctr s₁) := by
  have hnf : k.failed = false := hrep.2.1
  by_cases himm : Model.Immediate d
  · obtain ⟨hext, hok, herr⟩ := install_immediate_sim hrep hinv hden hfp himm hcall
    refine ⟨hext, fun hr => ?_, herr⟩
    obtain ⟨sp, rs, g', hsp, hrows, hchecks, hrep'⟩ := hok hr
    exact ⟨_, g', .declareNow hnf himm hsp hrows hchecks (fun np ts h => absurd h (hnotInd np ts)), hrep'⟩
  · obtain ⟨hext, hok, herr⟩ := install_deferred_sim hrep hinv hden hfp himm hcall
    refine ⟨hext, fun hr => ?_, herr⟩
    obtain ⟨sp, rs, g', hsp, hrows, hrep'⟩ := hok hr
    exact ⟨_, g', .declareDeferred hnf himm hsp hrows, hrep'⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: an axiom is validated by `into_decl` and installed by `install` (`declare_install_sim`, with `into_decl_denotes`). -/
theorem declare_axiom_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {u : Bool}
    (hid : declaration.identical.Input.identical_redeclaration s (.Axiom sig u) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Axiom sig u) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Axiom sig u) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases signatureResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok row =>
    obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
      into_decl_denotes hrep.2.2.1.core intoDecl
    let d := Model.Decl.axiom signature u
    have denotes : DenotesInstallInput s row none false d := ⟨rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
    obtain ⟨extension, accepted, refused⟩ := declare_install_sim (fp := false) hrep hinv denotes
      (fun impossible => by cases impossible) (by intro _ _ impossible; simp [d] at impossible) hcall
    refine ⟨extension, fun success => ?_, refused⟩
    obtain ⟨k', g', step, rep⟩ := accepted success
    exact ⟨d, k', g', ⟨rawSig, rfl⟩, (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: a definition's value is validated (`valid_expr_denotes`), its signature by `into_decl`, and the row is installed (`declare_install_sim`). -/
theorem declare_definition_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {v : U32} {h : env.Hints} {sf : declaration.Safety}
    (hid : declaration.identical.Input.identical_redeclaration s (.Definition sig v h sf) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Definition sig v h sf) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Definition sig v h sf) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨valueResult, validValue, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases valueResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok checked =>
    cases checked
    have dispatch :
        (∃ err, result = .Err err ∧ s₁ = s) ∨
          ∃ row, sig.into_decl s (.Definition v h) (safetyOfRaw sf == .unsafe) (safetyOfRaw sf == .partial) =
            Result.ok (.Ok row) ∧ parse.Input.install s row (some v) false false = Result.ok (result, s₁) := by
      cases sf <;> simp only [bind_ok] at hcall
      all_goals
        obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
        cases signatureResult with
        | Err err =>
          cases Result.ok_injective hcall
          exact .inl ⟨err, rfl, rfl⟩
        | Ok row =>
          refine .inr ⟨row, ?_, hcall⟩
          simpa only [
            show (safetyOfRaw .Safe == .unsafe) = false by decide,
            show (safetyOfRaw .Safe == .partial) = false by decide,
            show (safetyOfRaw .Unsafe == .unsafe) = true by decide,
            show (safetyOfRaw .Unsafe == .partial) = false by decide,
            show (safetyOfRaw .Partial == .unsafe) = false by decide,
            show (safetyOfRaw .Partial == .partial) = true by decide] using intoDecl
    rcases dispatch with ⟨err, rfl, rfl⟩ | ⟨row, intoDecl, installed⟩
    · exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
    · obtain ⟨body, bodyRead⟩ := valid_expr_denotes hrep.2.2.1.core validValue
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes hrep.2.2.1.core intoDecl
      let d := Model.Decl.definition signature body (hintsOfRaw h) (safetyOfRaw sf)
      have denotes : DenotesInstallInput s row (some v) false d :=
        ⟨v, h, rowSig, nodup, bodyRead, rfl, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
      obtain ⟨extension, accepted, refused⟩ := declare_install_sim hrep hinv denotes
        (fun impossible => by cases impossible) (by intro _ _ impossible; simp [d] at impossible) installed
      refine ⟨extension, fun success => ?_, refused⟩
      obtain ⟨k', g', step, rep⟩ := accepted success
      exact ⟨d, k', g', ⟨rawSig, bodyRead, rfl, rfl⟩,
        (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: a theorem's value is validated, its signature by `into_decl`, and `typed_theorem` installs it deferred (`declare_install_sim`). -/
theorem declare_theorem_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {v : U32}
    (hid : declaration.identical.Input.identical_redeclaration s (.Theorem sig v) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Theorem sig v) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Theorem sig v) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨valueResult, validValue, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases valueResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok checked =>
    cases checked
    obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases signatureResult with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
    | Ok row =>
      obtain ⟨body, bodyRead⟩ := valid_expr_denotes hrep.2.2.1.core validValue
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes hrep.2.2.1.core intoDecl
      let d := Model.Decl.theorem signature body
      have denotes : DenotesInstallInput s row (some v) true d := ⟨v, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
      obtain ⟨extension, accepted, refused⟩ := declare_install_sim (fp := true) hrep hinv denotes
        (fun _ => rfl) (by intro _ _ impossible; simp [d] at impossible) hcall
      refine ⟨extension, fun success => ?_, refused⟩
      obtain ⟨k', g', step, rep⟩ := accepted success
      exact ⟨d, k', g', ⟨rawSig, bodyRead⟩, (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.2–6.3, m3-inductive §1.2 step 7: an opaque's value is validated, its signature by `into_decl`, and the row is installed (`declare_install_sim`). -/
theorem declare_opaque_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {sig : declaration.Signature} {v : U32} {u : Bool}
    (hid : declaration.identical.Input.identical_redeclaration s (.Opaque sig v u) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Opaque sig v u) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Opaque sig v u) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  rw [hid, bind_ok] at hcall
  simp only [Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨valueResult, validValue, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases valueResult with
  | Err err =>
    cases Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok checked =>
    cases checked
    obtain ⟨signatureResult, intoDecl, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    cases signatureResult with
    | Err err =>
      cases Result.ok_injective hcall
      exact ⟨ArenasExtend.refl _, (fun impossible => by cases impossible), fun _ _ => IndFailCore.of_rep hrep⟩
    | Ok row =>
      obtain ⟨body, bodyRead⟩ := valid_expr_denotes hrep.2.2.1.core validValue
      obtain ⟨signature, rawSig, rowSig, nodup, kindEq, unsafeEq, partialEq, identityEq⟩ :=
        into_decl_denotes hrep.2.2.1.core intoDecl
      let d := Model.Decl.opaque signature body u
      have denotes : DenotesInstallInput s row (some v) false d := ⟨v, rowSig, nodup, bodyRead, kindEq, unsafeEq, partialEq, identityEq, rfl, rfl⟩
      obtain ⟨extension, accepted, refused⟩ := declare_install_sim (fp := false) hrep hinv denotes
        (fun impossible => by cases impossible) (by intro _ _ impossible; simp [d] at impossible) hcall
      refine ⟨extension, fun success => ?_, refused⟩
      obtain ⟨k', g', step, rep⟩ := accepted success
      exact ⟨d, k', g', ⟨rawSig, bodyRead, rfl⟩, (by intro _ _ impossible; simp [d] at impossible), step, rep⟩

/-- m1a §6.4, m3-inductive §1.2 step 7: a quotient's signature is validated by `into_decl`, `quotient::declare` installs it (`quotient_declare_sim`, which needs `hstdQuot`), and `finish_package` closes the package (`finish_package_frame`). -/
theorem declare_quotient_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    {sig : declaration.Signature} {qk : declaration.QuotientKind}
    (hid : declaration.identical.Input.identical_redeclaration s (.Quotient sig qk) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Quotient sig qk) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Quotient sig qk) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨encoded, hencoded, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨tag, htag, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  obtain ⟨signature, hsignature, hcall⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases signature with
  | Err err =>
    obtain ⟨rfl, rfl⟩ := Result.ok_injective hcall
    exact ⟨ArenasExtend.refl _, (fun h => by cases h), fun _ _ => IndFailCore.of_rep hrep⟩
  | Ok rawRow =>
    let kind := quotKindOfRaw qk
    let text : String := match kind with
      | .type => "type" | .ctor => "ctor" | .lift => "lift" | .ind => "ind"
    have hencodedText : encoded = toStr text := by
      cases qk <;> exact (Result.ok_injective hencoded).symm
    have hfits : text.toByteArray.size ≤ U32.max := by
      apply lit_fits
      cases qk <;> dsimp [text, kind, quotKindOfRaw] <;> decide +kernel
    have htagText : tag = text := stringOfStr_toStr hfits (by
      change StdModel.stringOfStr encoded = .ok tag at htag
      rwa [hencodedText] at htag)
    have hascii : ∀ c ∈ text.toList, c.toNat < 128 := by
      have all : (text.toList.all fun c => decide (c.toNat < 128)) = true := by
        cases qk <;> dsimp [text, kind, quotKindOfRaw] <;> decide +kernel
      simpa only [List.all_eq_true, decide_eq_true_eq] using all
    have htext : strToUTF8? encoded = some text := by
      rw [hencodedText]
      apply strToUTF8_of_bytes
      unfold bv
      rw [toStr_ascii hfits hascii, sbv_ascii hascii]
    obtain ⟨modelSig, hden, hsig, hn, hkind, hu, hp, hidentity⟩ :=
      into_decl_denotes hrep.2.2.1.core hsignature
    obtain ⟨⟨res, mid⟩, hquot, hfin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
    obtain ⟨hext, hok, herr⟩ :=
      quotient_declare_sim hrep hinv hstdQuot hsig hn (hkind.trans (congrArg env.Kind.Quot htagText))
        ⟨hu, hp⟩ (by cases qk <;> exact htext) hidentity hquot
    cases res with
    | Ok u =>
      cases u
      change parse.Input.finish_package mid (.Ok ()) = Result.ok (result, s₁) at hfin
      obtain ⟨hname, sp, rs, g', hsp, hrows, hchecks, hrep'⟩ := hok rfl
      obtain ⟨rfl, hcount, -, -, -, -, -, -, hRep⟩ :=
        finish_package_frame (s₀ := s)
          (k := { k with entries := k.entries ++ [⟨.quotient modelSig kind, rs, true, sp⟩] })
          (g := g') (ctr := ctr) hfin
      refine ⟨by rw [hcount rfl]; exact hext, fun _ => ?_, fun _ h => by cases h⟩
      exact ⟨.quotient modelSig kind, _, g', ⟨hden, rfl⟩,
        (fun _ _ h => by cases h; exact hname),
        .declareNow hrep.2.1 trivial hsp hrows hchecks (fun _ _ h => by cases h), hRep hrep'⟩
    | Err err =>
      change parse.Input.finish_package mid (.Err err) = Result.ok (result, s₁) at hfin
      obtain ⟨rfl, -, -, -, -, -, -, hIF, -⟩ :=
        finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) hfin
      have fail := hIF (herr err rfl)
      exact ⟨fail.2.1, (fun h => by cases h), fun _ _ => fail⟩

/-- m1a §6.3, m3-inductive §1.2 step 7: a mutual definition block is installed by `mutual_definition_block` (`mutual_definition_block_sim`). -/
theorem declare_mutual_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    {defs : alloc.vec.Vec declaration.MutualDefinition} {sf : declaration.Safety}
    (hid : declaration.identical.Input.identical_redeclaration s (.MutualDefinitions defs sf) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.MutualDefinitions defs sf) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.MutualDefinitions defs sf) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨hext, hok, herr⟩ := mutual_definition_block_sim hrep hinv rfl hcall
  refine ⟨hext, fun hr => ?_, herr⟩
  obtain ⟨members, sp, rs, g', hden, hsp, hrows, hchecks, hrep'⟩ := hok hr
  exact ⟨.mutualDefs members (safetyOfRaw sf), _, g', ⟨hden, rfl⟩,
    (fun sig qk h => by cases h),
    .declareNow hrep.2.1 trivial hsp hrows hchecks (fun np ts h => by cases h), hrep'⟩

/-- m3-inductive §1.1–1.2 step 7: an inductive block is checked and installed by `add_typed` (the §1 ↔ §2
contract `inductive_add_typed_body_ok` / `inductive_add_typed_body_err`) and closed by `finish_package`
(`finish_package_frame`). -/
theorem declare_inductive_arm_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev)) {block : declaration.InductiveBlock}
    (hid : declaration.identical.Input.identical_redeclaration s (.Inductive block) = .ok (.Ok false))
    (hcall : declareInnerReply reply s (.Inductive block) = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s (.Inductive block) d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  unfold declareInnerReply at hcall
  simp only [hid, bind_ok, Bool.false_eq_true, ↓reduceIte] at hcall
  obtain ⟨⟨res, s₂⟩, hadd, hfin⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall
  cases res with
  | Ok u =>
    change parse.Input.finish_package s₂ (.Ok u) = Result.ok (result, s₁) at hfin
    obtain ⟨b, sp, rs, g', hden, hsp, hrows, hchecks, hcone, hext, hrep'⟩ :=
      inductive_add_typed_body_ok hrep hinv hreply hadd
    obtain ⟨rfl, hok, -, -, -, -, -, -, hRep⟩ :=
      finish_package_frame (s₀ := s) (k := { k with entries := k.entries ++ [⟨.inductive b.params b.types, rs, true, sp⟩] })
        (g := g') (ctr := ctr) hfin
    refine ⟨by rw [hok rfl]; exact hext, fun _ => ⟨.inductive b.params b.types, _, g', hden,
      (fun sig qk h => by cases h), .declareNow hrep.2.1 trivial hsp hrows hchecks
        (fun np ts h hsafe => by cases h; exact hcone hsafe), hRep hrep'⟩, (fun err h => by cases h)⟩
  | Err e =>
    change parse.Input.finish_package s₂ (.Err e) = Result.ok (result, s₁) at hfin
    have hcore := inductive_add_typed_body_err hrep hinv hreply hadd
    obtain ⟨rfl, -, herr, -, -, -, -, hIF, -⟩ := finish_package_frame (s₀ := s) (k := k) (g := g) (ctr := ctr) hfin
    have hcore' := hIF hcore
    exact ⟨hcore'.2.1, (fun h => by cases h), fun _ _ => hcore'⟩

/-- m3-inductive §1.2 step 7 with m1a §6.2–6.4 per kind: after `identical_redeclaration` returned `Ok(false)`,
`declare_inner` dispatches on the declaration's kind and either installs the rows of the denoted declaration or is
refused with the failed core. -/
theorem declare_inner_fresh_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hid : declaration.identical.Input.identical_redeclaration s raw = .ok (.Ok false))
    (hcall : declareInnerReply reply s raw = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  cases raw with
  | Axiom sig u => exact declare_axiom_arm_sim hrep hinv hid hcall
  | Definition sig v h sf => exact declare_definition_arm_sim hrep hinv hid hcall
  | Theorem sig v => exact declare_theorem_arm_sim hrep hinv hid hcall
  | Opaque sig v u => exact declare_opaque_arm_sim hrep hinv hid hcall
  | Inductive block => exact declare_inductive_arm_sim hrep hinv hreply hid hcall
  | Quotient sig qk => exact declare_quotient_arm_sim hrep hinv hstdQuot hid hcall
  | MutualDefinitions defs sf => exact declare_mutual_arm_sim hrep hinv hid hcall

/-- m3-inductive §1.3, m1a §6.4: an identical redeclaration of a quotient repeats an earlier quotient row; by
`Inv.rows` that row belongs to an earlier quotient entry, whose name is canonical by the trace invariant. -/
theorem identical_quotient_name {k : Model.K} {sig : Model.Signature} {qk : Model.QuotKind} (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hid : Model.Identical k.entries (.quotient sig qk)) : sig.name = Model.quotName qk := by
  obtain ⟨_, row, _, found, signature, ⟨family, eqName, kind⟩, _, _⟩ := hid
  obtain ⟨entry, present, member⟩ :=
    List.mem_flatMap.mp (List.mem_of_find?_eq_some found)
  obtain ⟨i, atEntry⟩ := List.mem_iff_getElem?.mp present
  have layout := hinv.rows i entry atEntry
  generalize decl : entry.decl = d at layout
  cases d with
  | quotient ownSig ownKind =>
    have nameCanonical := hstdQuot entry present ownSig ownKind decl
    obtain ⟨fam, mk, eq, _, _, _, _, _, _, _, _, _, _, rowEq⟩ := layout
    rw [rowEq] at member
    have same := List.mem_singleton.mp member
    subst row
    obtain rfl : ownKind = qk := (Model.Kind.quotient.inj kind).1
    exact signature.1.trans nameCanonical
  | «inductive» np types =>
    exact absurd kind (Model.BlockRows.not_quotient layout row member qk family eqName)
  | mutualDefs defs safety =>
    obtain ⟨_, _, _, _, rowEq⟩ := layout
    rw [rowEq] at member
    obtain ⟨defn, _, rfl⟩ := List.mem_map.mp member
    cases kind
  | «axiom» _ unsafe_ | «opaque» _ _ unsafe_ =>
    cases unsafe_ <;>
      first
      | obtain ⟨_, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
      | obtain ⟨_, _, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
  | definition _ _ _ safety =>
    cases safety <;>
      first
      | obtain ⟨_, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
      | obtain ⟨_, _, _, _, rowEq⟩ := layout
        rw [rowEq] at member
        have same := List.mem_singleton.mp member
        subst row
        cases kind
  | «theorem» =>
    obtain ⟨_, _, _, rowEq⟩ := layout
    rw [rowEq] at member
    have same := List.mem_singleton.mp member
    subst row
    cases kind

/-- m3-inductive §1.2 steps 6–7 and the per-kind simulations: `declare_inner` either returns on an identical
redeclaration, or installs the rows of the denoted declaration and restores `Rep`, or is refused with
`IndFailCore` (before `transaction_result` sets `transaction_failed`). -/
theorem declare_inner_reply_sim {reply : env.Environment → DeclMapReply}
    {s s₁ : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {result : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareInnerReply reply s raw = .ok (result, s₁)) :
    ArenasExtend s s₁ ∧
    (result = .Ok () →
      ∃ d k' g', DenotesDeclaration s raw d ∧
        (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
        Model.Step k (.declare d) .ok k' ∧ Rep s₁ k' g' ctr) ∧
    (∀ err, result = .Err err → IndFailCore s k g ctr s₁) := by
  have hcall' := hcall
  unfold declareInnerReply at hcall'
  obtain ⟨rid, hid, hrest⟩ := Leap.Refinement.Fixpoint.bind_eq_ok hcall'
  cases rid with
  | Ok b =>
    cases b with
    | true =>
      simp only [↓reduceIte] at hrest
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
      obtain ⟨d, hden, hident⟩ := identical_redeclaration_sound hrep hid
      exact ⟨ArenasExtend.refl s, fun _ => ⟨d, k, g, hden, fun sig qk hd => identical_quotient_name hinv hstdQuot (hd ▸ hident),
        .declareIdentical hrep.2.1 hident, hrep⟩, (fun err h => by cases h)⟩
    | false => exact declare_inner_fresh_sim hrep hinv hstdQuot hreply hid hcall
  | Err e =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Result.ok_injective hrest)
    exact ⟨ArenasExtend.refl s, (fun h => by cases h), fun _ _ => IndFailCore.of_rep hrep⟩

/-- Body-level uniform 3.4 simulation theorem for `declareReply` across all 7 declaration kinds
(covering both `Arc::get_mut` branches of `save_decls`). Under `Rep`, `ViewsIdle.root` ensures
`s.root = false`, so `root_declaration` never returns early and every error passes through
`transaction_result`, establishing `RepFailed`. `hstdQuot` carries the trace invariant
`StandardQuots` across the identical-redeclaration path. -/
theorem declare_body_sim {reply : env.Environment → DeclMapReply}
    {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hreply : ∀ ev, ArcReplyOK ev.decls (reply ev))
    (hcall : declareReply reply s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
          Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.Step k (.declare d) .err k') ∧
        k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) := by
  obtain ⟨names, fresh, r1, result, c, -, hthen, htr'⟩ := declare_reply_entry hrep hcall
  have finish : ((∃ k' g', Rep c.2.2.1 k' g' ctr) ∨ IndFailCore s k g ctr c.2.2.1) →
      r = result ∧ s' = Session.failOn result c.2.2.1 :=
    fun h => Session.transaction_result_eq (htr' (in_module_false h))
  have refused : ∀ (s₁ : parse.Input) (err : error_ast.Error error.Diagnostic), ArenasExtend s s₁ →
      IndFailCore s k g ctr s₁ →
      ∃ k' g', ArenasExtend s (Session.failOn (.Err err) s₁) ∧
        ((.Err err : core.result.Result Unit (error_ast.Error error.Diagnostic)) = .Ok () →
          ∃ d, DenotesDeclaration s raw d ∧ (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
            Model.Step k (.declare d) .ok k' ∧ Rep (Session.failOn (.Err err) s₁) k' g' ctr) ∧
        (∀ err', (.Err err : core.result.Result Unit (error_ast.Error error.Diagnostic)) = .Err err' →
          (∃ d, Model.Step k (.declare d) .err k') ∧
          k' = { k with failed := true } ∧ RepFailed (Session.failOn (.Err err) s₁) k' g' ctr) := by
    intro s₁ err hext hcore
    obtain ⟨g', hfail⟩ := repFailed_of_indFailCore hcore
    exact ⟨{ k with failed := true }, g', ArenasExtend.failOn hext, (fun h => by cases h),
      fun _ _ => ⟨⟨Model.Decl.inductive 0 List.nil, .declareRefused⟩, rfl, hfail⟩⟩
  rcases declare_and_then_reply_cases hthen with ⟨err, rfl, hs⟩ | hinner
  · obtain ⟨rfl, rfl⟩ := finish (.inl ⟨k, g, hs ▸ hrep⟩)
    rw [hs]
    exact refused s err (ArenasExtend.refl s) (IndFailCore.of_rep hrep)
  · obtain ⟨hext, hok, herr⟩ := declare_inner_reply_sim hrep hinv hstdQuot hreply hinner
    cases result with
    | Ok u =>
      obtain ⟨d, k', g', hden, hq, hstep, hrep'⟩ := hok rfl
      obtain ⟨rfl, rfl⟩ := finish (.inl ⟨k', g', hrep'⟩)
      exact ⟨k', g', hext, fun _ => ⟨d, hden, hq, hstep, hrep'⟩, (fun err h => by cases h)⟩
    | Err err =>
      obtain ⟨rfl, rfl⟩ := finish (.inr (herr err rfl))
      exact refused _ err hext (herr err rfl)

/-- Source-level corollary of `declare_flagged_body_sim` at `deviceReply`. -/
theorem declare_flagged_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration} {d : Model.Decl}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hden : DenotesDeclaration s raw d)
    (hflag : Model.Immediate d ∧ (∀ np ts, d ≠ .inductive np ts) ∧ (∀ sig qk, d ≠ .quotient sig qk))
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      Model.Step k (.declare d) (match r with | .Ok _ => .ok | .Err _ => .err) k' ∧
      ArenasExtend s s' ∧
      (r = .Ok () → Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err → k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) :=
  declare_flagged_body_sim hrep hinv hden hflag deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

/-- Source-level corollary of `declare_body_sim` at `deviceReply`. -/
theorem declare_sim {s s' : parse.Input} {k : Model.K} {g : RepGhost} {ctr : Nat}
    {raw : declaration.Declaration}
    {r : core.result.Result Unit (error_ast.Error error.Diagnostic)}
    (hrep : Rep s k g ctr) (hinv : Model.Inv k)
    (hstdQuot : Leap.Statement.StandardQuots k.entries)
    (hcall : declaration.Input.declare s raw = .ok (r, s')) :
    ∃ k' g',
      ArenasExtend s s' ∧
      (r = .Ok () →
        ∃ d, DenotesDeclaration s raw d ∧
          (∀ sig qk, d = .quotient sig qk → sig.name = Model.quotName qk) ∧
          Model.Step k (.declare d) .ok k' ∧ Rep s' k' g' ctr) ∧
      (∀ err, r = .Err err →
        (∃ d, Model.Step k (.declare d) .err k') ∧
        k' = { k with failed := true } ∧ RepFailed s' k' g' ctr) :=
  declare_body_sim hrep hinv hstdQuot deviceReply_arcReplyOK
    (by rw [declare_eq_deviceReply]; exact hcall)

end Layered.Stateful
