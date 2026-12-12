# Stateful layer: milestone 5, final assembly to `kernel_sound`

This file is the paper plan of milestone 5 of the [stateful layer plan](stateful-layer-plan.md): the final step from model soundness (milestones 1a, 1b, 1c) and call-level simulation (milestones 2, 3, 4) to the adopted end statement `kernel_sound` in [kernel-end-statement-leap.md](kernel-end-statement-leap.md).

Where the Lean text here and the Lean files differ, the Lean files stand. Lean line references are to the revision `4a07cef17c`: `M/` is `kernel/verification/metalean/Metalean/`, `E/` is `kernel/verification/refinement/src/LeapRefinement/EndStatement/`, `H/` is `kernel/verification/refinement/host/Host/`. No lemma here takes an unproved premise about the kernel's runs.

State and Lean location: [stateful-layer-plan.md](stateful-layer-plan.md) §4.

## 1. Inputs and target

### 1.1 Inputs assumed from earlier milestones and host adequacy

1. **Model soundness (milestones 1a, 1b, 1c; [stateful-layer-m1a.md](stateful-layer-m1a.md) §§5–7):**
   - `inv_init : Inv K.init`
   - `inv_step : Inv k → Step k c o k' → Inv k'`
   - **Deterministic step extension `extendPred` with exact step shape:** for any `P : Pred` with `P.rows = logical before`, `RowsOf before d rs`, and `CheckEv P d rs`, an extended predecessor `P' : Pred` with `P'.rows = P.rows ++ logical [⟨d, rs, true⟩]`, `EnvExtends P.E P.ρ P'.E P'.ρ`, and the exact step shape by declaration kind:
     - flagged declaration or mutual block: `P' = P` (no entry added, no role bound);
     - later quotient member (`.ctor`/`.lift`/`.ind`): `P'.E = P.E` (no entry added), old roles kept, new name bound to the matching quotient coordinate of its existing `.quot` head;
     - entry-adding safe declaration (safe constant, `.quotient _ .type`, or safe inductive block): `P'.E = P.E.snoc entry` with the entry kind matching `d`, old roles mapped along `.step .refl`, and every new name bound at `Head.here` to its exact `RoleCoord` (for an inductive block, formers, constructors, and `T.rec`/`T₀.rec_k` recursors).
     *(Note: 1c's `block_wf` already returns `RolesExtend`; this strengthens the statements of 1a's `extend_const` and `extend_quot` to export the step shape their proofs already construct — approved by both reviewers.)*
   - `K_consistent : Inv k → P.rows = logical (checkedPrefix k.entries) → StandardAxioms P → ¬ ∃ e, P.E[.nil] ⊢ e : .falseTy` (from `soundness` + `Expr.denote_falseTy`, `M/SetSemantics/Soundness.lean:242`, which also implies `P.E.Con`)
2. **Per-call simulation (milestones 2, 3, 4; [stateful-layer-plan.md](stateful-layer-plan.md) §3.4):**
   - For every public call `c ∈ Call` returning normally on live input `iid` from `Rep s k` (or `RepFailed s k` for rollback and non-`transaction_ready` calls), a step `Step k (modelCall m c) (modelOutcome m' r) k'` preserving `Rep` / `RepFailed` (with `Rep` after `Ok` rollback), together with:
     - **Builder denotation:** `strName`, `numName`, `level`, `node` preserve all existing handle denotations (`TermsGrow` / `NamesGrow`, [stateful-layer-frame.md](stateful-layer-frame.md)) and map the returned handle to the built tree (`BuilderAgrees`).
     - **Inspection denotation:** `nameKey`, `getLevel`, `getNode` return the stored key/level/node matching the input's denotation map (`InspectionAgrees`); `getDecl` returning `Ok rawRow` returns the row stored in `s.env.decls` for that name, and its tree decoding `Row.read m rawRow` is some `row`. If a row of `allRows k.entries` has that name, `row` is that row up to the two fields of a quotient kind the kernel's row does not carry (`fam`, `eqName`); on an input that is not failed there is such a row. On a failed input the name may be one a refused declaration left behind, and then the model has no row for it.
     - **Rollback rewind:** `rollbackCp` returning `Ok ()` restores `s.t` and `s.env.names` to the exact checkpoint counts (`TermsPrefix` / `NamesPrefix`), restoring handle denotation identically to the checkpoint state.
3. **Runs of the simple host (`SimpleHost.RunsOf pureSessionProgram tr`, 1.3):**
   - The universal proof is over a run of the simple host. At each prefix index `i ≤ tr.length`, `σ_i.inputs iid : Option Input` is the state of `iid` in the simple host's state after the first `i` steps. A step whose call targets another input leaves `σ_i.inputs iid` unchanged, the caller may drop handles between two steps (`AfterDrops`), and `InputId`s are allocated monotonically (never reused after drop). That the calls of a real, concurrent run, taken in the order they return, form such a run is layer (B) of 1.3 and no part of this file.
   - Inventory coverage (`InventoryModeled`, `E/Calls.lean:831`: every kernel entry leap's elaborator and CLI invoke belongs to the call alphabet) is not part of this theorem: it is a decidable property of the release build, checked at milestone 6's alphabet.

4. **Witnesses:** concrete runs on the reference host of the two transcripts of `NonVacuous` (`Statement/Soundness.lean`): seven events that build `D : Type := Prop`, declare it and flush `Ok`, and five events that build `D : Prop := Prop`, declare it `Ok` and get `Err` from `flush`. They belong to `kernel_non_vacuous` (1.3 (C)) and are not an output of the per-call simulation.

### 1.2 Target theorem

The universal statement is `SoundTranscript tr` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.4; `Statement/Soundness.lean`). This file proves it for every run `tr` of the simple host, under the standard-library laws `lib : StdLibraryLaws` (`pure_kernel_sound`, layer (A) of 1.3); layers (B) and (C) carry it to real runs. Unfolded, it asks for an `ms : Nat → InputId → Meaning` satisfying `Readable tr ms` and an `envAt : (i : Nat) → i ≤ tr.length → InputId → Σ ζ, Σ E : Env ζ, Roles E` such that:
1. At every `i ≤ tr.length` and `iid`: `EnvWF`, `Realizes (E i hi iid) (ρ i hi iid) (accepted (tr.take i) ms iid)`, `InspectAnswerHolds` at that environment for every earlier event `j < i` on `iid` with `SinceLastRollback tr j i`, and per-part consistency (`∀ ds', ds'.Sublist (accepted …) → DepClosed (accepted …) ds' → StandardAxioms ds' → ∃ E' ρ', EnvWF E' ∧ Realizes E' ρ' ds' ∧ Consistent E'`).
2. For every event `j < tr.length`: `QueryAnswerHolds` at the environment of prefix `j + 1` of the event's input. Each query is answered at the state right after it, independently of later prefixes.
3. Between any `i₀ ≤ i` with `NoRollbackBetween tr iid i₀ i`: `EnvExtends (E i₀ hi₀ iid) (ρ i₀ hi₀ iid) (E i hi iid) (ρ i hi iid)`.

### 1.3 The three layers

The theorem is assembled from two statements, about two hosts.

**The simple host.** `SimpleHost.RunsOf prog tr` (`Statement/PureHost.lean`) is a sequence of `SimpleStep`s from the empty state, with the caller free to drop handles between calls. In a step the call's pure entry core `prog.entry call args` runs on a reply cursor `q`, the cursor obeys the reply rules `SimpleReplies prog.closures`, and the state after the call is `simpleLeaveState`. A rule says what a host may answer at a site and nothing about how it computes the answer: a reported capacity is at least the length; a drawn checkpoint identity is nonzero, differs from every identity drawn in the process and is above the earlier ones of its input (`FreshDraw`); a successful wait returns the outcome of the work submitted with that handle, and a wait may also fail; a file operation acts on the staged sink. The multi-process form is `SimpleSystem.RunsOf prog F W` (`Layered/Host/PureM6.lean`): every process's transcript is a simple run relative to the writes it relies on.

**(A) Pure soundness.** `pure_kernel_sound (lib : StdLibraryLaws) : SimpleHost.RunsOf pureSessionProgram tr → SoundTranscript tr`, and for several processes `pure_kernel_sound_multi_process (lib : StdLibraryLaws) : SimpleSystem.RunsOf pureM6Program F W → HasBlake3CollisionM6 F ∨ SoundMultiProcess F`. `StdLibraryLaws` (`EndStatement/Statement.lean`) holds the laws of the Rust standard library and the 64-bit target that the extraction calls into: the `NonZeroUsize`, `HashMap`, `HashSet`, core and `Vec` laws, `platform64`, `sizeOfTotal`, `sizeOfUsize`, and the two sort laws. It names no build and no kernel, and a row that needs one of these laws takes it from `lib`. The proof is an induction over the steps. For each call it takes an arbitrary reply cursor that obeys the rules and applies the per-call simulation of 1.1(2) to the run of the entry body on that cursor. A part of that run that consumes no reply is a source call, and theorems about the source function apply to it; a part that consumes replies is covered by theorems about the pure bodies, which hold for every reply the rules allow ([stateful-layer-plan.md](stateful-layer-plan.md), "Where the theorems are applied"). The five lemma groups of section 2 then run over the resulting chain of model steps. The semantic per-operation arguments of this file and of the milestone files belong to (A), and the reply rules are all (A) knows of a host.

**(B) Refinement.** `kernel_refines_simple : WellBehavedHost H → (r : Run b H) → r.WellBehavedCaller → SimpleHost.RunsOf pureSessionProgram r.transcript`, for a build `b` made from the extraction. A run of the concurrent host is linearised in the order its calls return. Each call gives one `SimpleStep` whose reply cursor is read off the run (the draws, the file operations, the exclusive borrows, the workers' returns), and each reply is shown to obey its rule. (B) mentions no model and no declaration semantics, and it uses no library law. On the session path, `Pages.is_shared` is cut at `pagesIsShared`, whose rule accepts either Boolean. For `Arc::strong_count` and `Arc::ptr_eq` the design, to be built with milestone 6, is a fine site wherever a fine body calls them, the call inside `Pages.is_shared` included, with two per-return rows in the fine host's reference-count group, `1 ≤ reply` and `reply = true → a = b`, which (B) obtains from `WellBehavedHost`; the `arcStrongCount` and `arcPtrEqImage` keys, which occur on the M6 path, take their replies from those rows.

**(C) Composition.** `kernel_sound (b) (host : ExtractionAndHostPremises b)` takes the binders of (B) and concludes `SoundTranscript r.transcript` by `pure_kernel_sound host.toStdLibraryLaws` after (B). `ExtractionAndHostPremises b` extends `StdLibraryLaws` with `kernelImage : b.kernel = extractedImage`, so `host.toStdLibraryLaws` is the projection that leaves the build out. `kernel_sound_dag (b) (host)` likewise passes `host.toStdLibraryLaws` to `pure_kernel_sound_multi_process`. `kernel_non_vacuous` exhibits concrete runs on the reference host and does not go through (B).

A hypothesis of a simulation theorem that speaks of a host reply is thereby discharged in two places: inside (A) by the rule the cursor obeys, and for real runs by (B)'s proof that the rule holds of them. The freshness of a checkpoint's owner ([stateful-layer-rep.md](stateful-layer-rep.md) §2) is the example: (A) reads it from `FreshDraw`, and (B) proves `FreshDraw` of the draws of the run.

## 2. Proof structure: five lemma groups

### 2.1 Handle meanings and `Readable` (`meaning_readable`)

Define `meaningOf (inp : Input) : Meaning` directly from the physical arena denotation relations of milestone 2 ([stateful-layer-frame.md](stateful-layer-frame.md)): `name h` decodes `inp.env.name_keys[h]`, `level h` decodes `inp.t.u.levels[h]`, and `term h` decodes `inp.t.scope.nodes[h]` (with `0` denoting `.anonymous` and `.zero` as fixed by `NameKeysOK` / `LevelArenaWF`).

A subtle point arises on **dropped inputs**: `Readable.kept` requires `ms i iid ≤ ms (i + 1) iid` whenever event `i` is not an `Ok` rollback on `iid`. If `ms` fell back to `Meaning.empty` when the caller dropped `iid`, `Readable.kept` would fail at the drop step. Therefore define `ms` recursively with **freeze-on-drop**:

```lean
def meaningAt (σ : Nat → HostState) : Nat → InputId → Meaning
  | 0,     _   => Meaning.empty
  | i + 1, iid =>
      match (σ (i + 1)).inputs iid with
      | some inp => meaningOf inp
      | none     => meaningAt σ i iid
```

Because `InputId`s are never reused after drop and no call can target a dropped input, freezing `ms i iid` at drop never conflicts with any subsequent event.

**Lemma `meaning_readable`.** Given `Runs b tr` witnessing `σ` and the trace simulation invariant (`Rep ∨ RepFailed` for every live input at every `i`), `Readable tr (meaningAt σ)` holds:
- `base`: handle `0` always denotes `.anonymous` and `.zero` (by `NameKeysOK` / `LevelArenaWF` on live inputs, and preserved by `Meaning.empty` / freeze-on-drop).
- `built`: for a builder on live `iid`, `TermsGrow` / `NamesGrow` preserves all prior handles and the builder's simulation theorem gives `BuilderAgrees`.
- `inspected`: for `nameKey`, `getLevel`, `getNode` on live `iid`, the inspection's simulation theorem reads the same arena slot as `meaningOf`, giving `InspectionAgrees`.
- `kept`: every non-rollback call on live `iid` preserves `TermsPrefix` / `NamesPrefix` (so `meaningOf inp_i ≤ meaningOf inp_{i+1}`); calls on other inputs or drops keep `ms (i + 1) iid = ms i iid`.
- `otherInput`: host framing leaves `(σ (i + 1)).inputs iid = (σ i).inputs iid` when `ev.input ≠ iid` (and if `iid` was dropped during step `i`, `meaningAt` freezes it to `ms i iid`).
- `restored`: for `ev` rolling back `iid` to checkpoint index `j`, `RepMarks` / `Rollback` restores `inp_{i+1}` to the exact arena lengths of `inp_j` with `TermsPrefix` / `NamesPrefix`, so `meaningOf inp_{i+1} = meaningOf inp_j = ms j iid`.
- `declared`: an `Ok` `declare` only returns normally after validating all submitted handles against the input's arenas (`RepPhys`), so `(ms i iid).readDecl raw` is `some`. ∎

### 2.2 Trace simulation, `accepted` lockstep, and monotone `Pred` chain (`trace_sim`)

A second subtle point arises between `Model.K` and `accepted`: in `Model.K`, an immediate declaration (inductive, quotient, flagged, mutual) enters `k.entries` with `checked = true` immediately on `declare`, whereas `accepted` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.3) marks **every** `Ok` `declare` pending until a subsequent `Ok` `flush`, query, `checkpoint`, or `commit` settles it. Consequently `accepted (tr.take i) ms iid` is not always equal to `(checkedPrefix (k_i iid).entries).map (·.decl)`; instead it is always a **prefix** of it, and becomes equal on every settling call and on every `Ok` rollback.

**Invariant `TraceInv i`.** For every `iid`, maintain a model state `k i iid : K` (frozen at its last value if `iid` has been dropped), an explicit monotone chain of `Pred`s `chain i iid : List Pred` of length `1 + (checkedPrefix (k i iid).entries).length` whose `r`-th element `P_r` denotes `logical ((k i iid).entries.take r)`, satisfies `Realizes P_r.E P_r.ρ (((k i iid).entries.take r).map (·.decl))`, and satisfies `EnvExtends` from `r` to `r + 1`, and the lockstep relation with `acceptedState (tr.take i) ms iid`:
1. `Inv (k i iid)` and (when `σ_i.inputs iid = some inp`) `if (k i iid).failed then RepFailed inp (k i iid) else Rep inp (k i iid)`.
2. `st.decls.map (·.1) = (k i iid).entries.map (·.decl)` (same submitted declarations in order). At the `declare` step, this rests on **lemma `identical_iff_all_present`**: on an `Ok` `declare d`, the model step took `Step.declareIdentical` iff every name in `d.primaryNames` is already present in `k.entries`, because `RowsOf` requires `FreshName` for every submitted name while `Identical` requires every submitted name present, partial overlap is refused (`m1a` §6.3), and the only rows of `allRows` that are not primary names are generated recursor rows, which `SingleIdentical` never matches (so declaring a name equal to a generated recursor name is refused, not accepted as identical).
3. **Settled-prefix lockstep:** every settled entry of `st.decls` precedes every unsettled entry, `m := (st.decls.filter (·.2)).length ≤ (checkedPrefix (k i iid).entries).length`, and `accepted (tr.take i) ms iid = ((k i iid).entries.take m).map (·.decl)`.
4. **Saved checkpoint lockstep:** `st.saved` is in 1-to-1 order with `(k i iid).marks` (innermost first, matching `RepTokens`); each `(tid, snap)` matches open mark `n` with `snap` all-settled, `snap.map (·.1) = ((k i iid).entries.take n).map (·.decl)`, and `chain` at index `n` equal to the chain saved at that checkpoint. Because `owns_checkpoint` (`parse/transaction.rs:535-541`) refuses any token other than the innermost active one, an `Ok` `commitCp` or `rollbackCp` always names the head of `st.saved`, matching `Step.commit` and `Step.rollback` directly.
5. **No-rollback monotonicity:** if `i₀ ≤ i` and `NoRollbackBetween tr iid i₀ i`, then `(k i₀ iid).entries.take m₀` is a prefix of `(k i iid).entries.take m` AND `(chain i₀ iid)[m₀]` is identical to `(chain i iid)[m₀]` (hence extends into `(chain i iid)[m]` by transitivity of `EnvExtends`).

**Lemma `trace_sim`.** By induction on the steps of the simple run (`SimpleSteps` from `SimpleState.empty`), indexed by `i ≤ tr.length`, using the per-call simulation theorems of milestones 3–4, `inv_step`, `identical_iff_all_present`, and `extendPred` paired with `realizes_step` (§2.3):
- `i = 0`: `k 0 iid = K.init`, `chain 0 iid = [Pred.seed]` (`Realizes` holds vacuously on `[]` at `punitEnv`), `st = AcceptedState.empty`.
- Between two steps the caller may drop handles (`AfterDrops`): a dropped input's `k`, `chain` and `st` stay at their last values, and no input still held changes.
- `i → i + 1` on `ev = tr[i]` targeting `iid` (all other inputs unchanged):
  - `declare` (`Ok`, identical): by `identical_iff_all_present`, neither `k`, `chain`, nor `st` changes.
  - `declare` (`Ok`, fresh deferred): `k.entries` appends `⟨d, rs, false⟩`; `checkedPrefix` and `chain` unchanged; `st.decls` appends `(d, false)`, so `m` is unchanged.
  - `declare` (`Ok`, fresh immediate): `k.entries` appends `⟨d, rs, true⟩`; `chain` extends by one `extendPred` + `realizes_step` if `checkedPrefix` grew; `st.decls` appends `(d, false)`, so `m` is unchanged (still `≤ checkedPrefix.length`).
  - `flush`, `query`, `checkpoint`, `commit` (`Ok`): `k` becomes `k.flushed`; `chain` extends via `extendPred` + `realizes_step` across every previously unchecked entry in order (preserving all earlier `chain[r]` for `r ≤ old checkedPrefix.length`, hence preserving `NoRollbackBetween` monotonicity!); `st.decls` marks all entries settled, giving `m = k.entries.length = checkedPrefix.length`. `checkpoint` pushes `(tid, st.decls)` matching `k.marks`; `commit` pops the head `tid`.
  - `rollback` (`Ok` to head `tid`): `k` truncates to `n`, `chain` truncates to `n + 1` (matching checkpoint `j`'s exact `chain`), `st` restores `snap` (all settled, length `n`).
  - `Err` (poisoning or non-poisoning, including `refusedAfter` where `k` flushed before refusing): `st` is unchanged (`m` unchanged), `chain` only extends (never mutates its prefix up to `m`), and `Rep` / `RepFailed` is preserved by §3.4.

Setting `P_i := (chain i iid)[m_i]` defines `envAt i hi iid := ⟨P_i.ζ, P_i.E, P_i.ρ⟩`. `EnvWF`, `Realizes`, and `EnvExtends` (between non-rollback indices `i₀ ≤ i`) are all immediate from `TraceInv`. ∎

### 2.3 Extending `Realizes` along the chain (`realizes_step`)

Because `Realizes` ([kernel-end-statement-leap.md](kernel-end-statement-leap.md) §1.8) asserts exact entry `count`, entry `position`, and declaration `kinds`, it is maintained inductively along `chain` rather than reconstructed from `P_i.denotes` alone.

**Lemma `realizes_step`.** Given `Realizes P.E P.ρ ds`, `P.rows = logical es` with `es.map (·.decl) = ds`, `RowsOf es d rs`, and `P' := extendPred P d rs ev`, we have `Realizes P'.E P'.ρ (ds ++ [d])`:
- **Earlier clauses transported:** for every `d₀ ∈ ds`, `Declared`, `KindOK`, `position`, `named`, `axioms`, and `outside` move from `(P.E, P.ρ)` to `(P'.E, P'.ρ)` along the prefix morphism of `extendPred` using Metalean weakening (`HasType.map`, `Defeq.map`, `Reads.map`, `TypedReads.map`) and `RolesExtend` (old names keep their `entryIndex`, and `FreshName` keeps flagged names unbound).
- **New entry `d` by kind:**
  - *Flagged declaration or mutual block:* `d.safe = false`, `d.addsEntry = false`, `P' = P`; `outside` holds because `FreshName` ensures its submitted names are absent from `P.ρ.coord`; `count`, `position`, `named`, `axioms` unchanged.
  - *Safe constant (`.axiom`, `.definition`, `.theorem`, `.opaque`):* `P'.E = P.E.snoc (.const …)`, `count` increments by 1, `Head.here` has `entryIndex = P.ζ.length = 1 + (ds.filter Decl.addsEntry).length`, `extend_const` gives `KindOK`, `Declared` (via `P'.denotes.reads` / `ConstCheckEv`), `named`, and `axioms` (for `.axiom`).
  - *Quotient member:* `.type` adds `.quot` at `Head.here` (`addsEntry = true`, incrementing `count` and setting `position`); `.ctor`/`.lift`/`.ind` add no entry (`addsEntry = false`, `P'.E = P.E`) and bind `quotRole η k`, with `Declared` from `P'.denotes.reads`.
  - *Safe inductive block:* `P'.E = P.E.snoc (.inductive I)`, incrementing `count` by 1 and binding every former, constructor, and `T.rec`/`T₀.rec_k` recursor at `Head.here` (`BlockOK` and `position` from `block_wf` + `RolesExtend`; `Declared` for every former and constructor from `P'.denotes.reads`; `named` from `RowsDenote.dom`; no new axiom from `block_wf.NoNewAxiom`). ∎

### 2.4 `Answers` + weakening + `getDecl` → `AnswerHolds` (`answer_holds_of_sim`)

The two answer clauses of `SoundTranscript` are proved at different prefixes. A query is answered at the state right after it. An inspection is answered at every later prefix since the last rollback.

- **Queries (successful `whnfUnder` and `inferUnder`, and `defEqUnder` returning `Ok true`), `QueryAnswerHolds` at `P_{j+1}`:** at step `j`, `Step.query` gives `Answers (k (j+1) iid).entries q ans`. Because a successful query flushes first, `m_{j+1} = (k (j+1) iid).entries.length`, so `P_{j+1}.rows = logical (k (j+1) iid).entries`. Applying `Answers` at `P_{j+1}` yields the Metalean judgment in `P_{j+1}.E` (and `ps.Nodup`). That judgment is what `QueryAnswerHolds` asks at prefix `j + 1`; no transport to a later prefix is involved.
- **Row inspection (`getDecl` returning `Ok rawRow`), `InspectAnswerHolds` at `P_i`:** fix `j < i ≤ tr.length` with `tr[j]? = some ev`, `ev.input = iid` and `ev.SinceLastRollback tr j i` (`NoRollbackBetween tr iid (j + 1) i`). At step `j`, the simulation theorem for `getDecl` says `Row.read (ms (j + 1) iid) rawRow = some row` with `row.name` the queried name, that `row` is the model's row of that name if `allRows (k (j + 1) iid).entries` has one (up to the quotient fields above), and that it has one when the input is not failed. Two cases. *Not failed at `j`:* the row is in some entry `e` at index `r`; because `NoRollbackBetween tr iid (j + 1) i`, entry `e` is still at index `r` in `(k i iid).entries`, and names are distinct there, so the cases below apply to it. *Failed at `j`:* no call but a rollback changes the entries of a failed input, so `(k i iid).entries` are those of `j`; if they have a row of that name the cases below apply, and if not the name has no coordinate and is no settled flagged name at `i`, so `InspectAnswerHolds` asks nothing more.
  - If `P_i.ρ.coord row.name = some rc` (i.e., `row` is in `logical ((k i iid).entries.take m_i)`): `P_i.denotes.safe` gives `row.unsafeFlag = false ∧ row.partialFlag = false`, `P_i.denotes.reads` gives `RowReadsT P_i.E P_i.ρ row` (covering type, head typing, definition unfolding, former/ctor metadata, quotient role, and recursor type + rule typing/computation equation), and for a recursor row, `Inv.rows` at `e` supplies `BlockLayout` whose `GenerateViews` output gives the pre-conversion `OrientedRuleRhsTree` directly.
  - If `row.name` is declared by a settled flagged entry in `accepted (tr.take i) ms iid`, `Inv.rows` at `e` gives `row.unsafeFlag = true ∨ row.partialFlag = true`.
  - If `row.name` is still pending (unsettled at `i`), `P_i.ρ.coord row.name = none` and it is not a settled flagged entry, so `InspectAnswerHolds` claims nothing about it at `i` (and will certify it at any later `i'` after a flush settles it).
- **All other calls and `Err` returns:** both clauses are `True`. ∎

### 2.5 Consistency (clause 4, per dependency-closed part via route (a)), `NonVacuous b`, and assembly (`kernel_sound`)

- **Tree-to-reading bridge (`standardAxioms_to_pred`):** for any `P' : Pred` denoting a dependency-closed entry sublist `es'` with `ds' := es'.map (·.decl)` and `StandardAxioms ds'` on submitted `Term` trees, by `Inv.rows` (`RowsOf` and `ReservedOK` for `Eq`, `Iff`, `Nonempty`, `Quot`, `Quot.mk`, `m1a` §6.5) and unique reading of projection-free trees (`T/QuotSig.lean:64`), every `.axiom` row in `P'.rows` reads as the exact formula expected by `propext_valid`, `quotSound_valid`, or `classicalChoice_valid` at the bound roles of those reserved names. That yields `StandardAxioms P'`, and `K_consistent` ([stateful-layer-m1a.md](stateful-layer-m1a.md) §7) yields `Consistent P'.E` (`¬ ∃ e, P'.E[.nil] ⊢ e : .falseTy`).
- **Per-part consistency (clause 4, via route (a)):**
  1. `Checks before d rs` in `m1a` §5 is already defined in host-parametric form (quantifying over every host `P : Pred` and `ν : Renaming` with `Hosts P ν (cone e.spelled before d rs)` and `RecStable ν rs`; `Answers` in §6.6 stays on the full environment only). Instantiating `Checks` at `ν = Renaming.id` (where `RecStable .id rs` is trivial) and the part's `P'` supplies `CheckEv P' d rs` directly. Add one **restriction lemma** per declaration kind (`rowsOf_restrict`, ~150–300 lines; the `φ = Renaming.id` case of milestone 6's `rowsOf_rename`): `RowsOf`, `BlockLayout`, `ReservedOK`, and `HasCanonicalEqAt` pass from `before` to any dependency-closed sublist `sub` containing `cone before d rs` (positive lookup conditions read rows present in `sub`, negative freshness conditions such as `FreshName` only weaken, and this is specifically why `DepClosed` includes the spelled/prerequisite names such as `Eq` for `Quot`). `extendPred`, `sound_of_inv`, 1b, and 1c's `block_wf`/`block_supported` are otherwise unchanged.
  2. In milestones 2–4 (simulation), `StorePoolEntryOK` indexes `StoreInv` over each dependency-closed sublist `sub` restricted to cache entries whose constants lie in `sub` — preserved by every `nbe::Engine` step because evaluating a `sub`-term reaches only `sub`-rows, active spellings, and `sub`-cache entries.
  3. Here in milestone 5, given any `ds'.Sublist (accepted (tr.take i) ms iid)` with `DepClosed (accepted (tr.take i) ms iid) ds'` and `StandardAxioms ds'`, take the matching entry sublist `es'` of `(k i iid).entries.take m_i`, restrict `Inv.rows` at each step via `rowsOf_restrict`, fold `extendPred` + `realizes_step` along `es'` (using `Inv.checks` instantiated at each `es'.take r`) to obtain `P'` with `EnvWF P'.E` and `Realizes P'.E P'.ρ ds'`, and apply `standardAxioms_to_pred` + `K_consistent` to `P'`.
- **Witnesses (`kernel_non_vacuous`):** the two concrete transcripts of 1.1(4), run on the reference host. This is a separate theorem and no step of the universal proof.
- **Assembly:** `pure_kernel_sound` takes a simple run `tr` to `ms := meaningAt σ`, `meaning_readable`, `envAt`, and per-index `P_i.wf`, `TraceInv` (`Realizes` + `EnvExtends`), `answer_holds_of_sim`, and clause 4 consistency, which together are `SoundTranscript tr`. `kernel_sound` is this after the refinement (B). ∎

## 3. Size estimate

| Component | Lines of Lean | Basis |
|---|---|---|
| `meaningOf`, `meaningAt` (freeze-on-drop), `meaning_readable` | 300–500 | Direct projection from milestone 2's `TermsGrow`/`NamesGrow`/`Rollback` lemmas; no captured-arena `PhysicalAt` records |
| `trace_sim` (`TraceInv`, `identical_iff_all_present`, monotone `Pred` chain, `accepted` lockstep, `EnvExtends`) | 400–700 | Induction over `tr.length` dispatching on the 13 `Step` constructors and `stepAccepted` |
| `realizes_step` (inductive step on `Realizes` along `chain` from `extendPred` step shape) | 350–600 | One case per `Decl` kind (7 kinds) + weakening of prior clauses along `.step .refl` |
| `answer_holds_of_sim` (`Answers` weakening + `getDecl` + `OrientedRuleRhs`) | 350–600 | Weakening lemmas (`Reads.map`, `TypedReads.map`, `LocalTeleWF.map`) + projecting `RowReadsT`/`BlockLayout` to `RowMatchesE` |
| `standardAxioms_to_pred` (tree-to-reading bridge for `propext`/`Quot.sound`/`Classical.choice` via `ReservedOK`) | 150–250 | Unique reading of projection-free trees (`T/QuotSig.lean:64`) for the three canonical formulas |
| `K_consistent` bridge, `NonVacuous b`, top-level `kernel_sound` | 250–400 | Reuses `E/Witnesses.lean` (~200 lines) |
| Per-part clause 4 via route (a) (`rowsOf_restrict` + entry sublist extraction + folding `extendPred`/`realizes_step`/`K_consistent` over `es'`) | 350–650 | `rowsOf_restrict` (~150–300 lines across declaration kinds) + fold (~200–350 lines reusing `extendPred`, `realizes_step`, `standardAxioms_to_pred`, `K_consistent`; plus sublist-indexed `StoreInv` in M2–M4) |
| **Total** | **2,150–3,700** | Non-vacuous per-part consistency on every build including Lean's prelude (`sorryAx`); compare to **4,000–7,500** for recovering retired signed `KernelSound` (and deletes the 11,747-line `EndStatement/` machinery once landed) |

## 4. Extension to milestone 6 (multi-process DAG companion theorem)

When snapshot I/O, `freeze`/`thaw`, and module artifacts enter `Call` in milestone 6, the §1.6 companion theorem over an acyclic family `tr₁, …, trₙ` reuses the exact same five lemma groups with two localized additions (~800–1,500 lines on top of milestone 6's per-call simulation):
1. `accepted` tracks view-routed and imported declarations (from loaded snapshots and replayed module sections) in installed order.
2. `trace_sim` runs by induction on `k = 1, …, n` in topological order of the byte-dependency DAG: each snapshot-load or module-import call in `tr_k` reads the exact byte vector emitted by an earlier `write`/`commit_module_artifact` in some `tr_j` (`j < k`), whose already-established `TraceInv` and `WriterDecodes` supply `Inv` and `Pred` for the imported entries without any external-root premise.
