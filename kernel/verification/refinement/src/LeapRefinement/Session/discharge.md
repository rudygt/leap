# Discharge table of the session theorem's open fields

Fields of `OpenObligations` (`Obligations.lean`, `SemanticObligations.lean`, `Semantic.lean`). Lemma references are to `layered/Layered/Check/` unless a path is given; EPS is `EntryPointsSoundness.lean`. "PhysInv" is the reachable physical invariant of `ideas/kernel-soundness/session-coupling.md` (draft on `session-theorem-wip`); "C" and "M" are the concrete coupling and cursor of that page. Owners: W4 session, W1 inductive, W2 M4, W3 extraction. Order is the column `#`; equal numbers can run in parallel.

## Owed immediate proofs (not open fields in the agreed list)

| Field in the tree | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `declarationName` | outside a view `view_declaration_name` returns `(n, self)` (`generated/Kernel/Funs.lean`, `parse.views.Input.view_declaration_name`); proved as `declaration_name_no_view` on `session-theorem-wip` | that no reachable input has an active view, from PhysInv | W4 | 1 |
| `releaseMemErr` | both refusals return the input unchanged; proved as `release_checking_memory_err` on `session-theorem-wip` | — | W4 | 0 |
| `takeRelease` | `take_large_checking_release` is a one-field update; proved as `take_large_checking_release_eq` on `session-theorem-wip` | — | W4 | 0 |
| `inspect` | `get_decl_spec`, `name_key_spec`, `name_text_spec`, `name_count_spec`, `get_level_spec`, `get_node_spec`, `term_counts_spec`, `visible_constant_spec`, `declared_spec`, `view_generation_spec` (`M4Framing.lean:3243-3379`) | PhysInv clauses: `EnvRows` with dense-cache agreement (`env.rs:628-638`), `InMemoryArenaWF`, arena bounds below `2^64` for the exact counts; a `repeated` lemma | W4 | 1 |
| `displayName` | `display_name_coupled` (`M4Framing.lean:6346`) | PhysInv: no installed or minted copies on a view-free input; induction on the valid name-key prefix to `DisplayOf n n` | W4 | 1 |
| `releaseMemOk` | `release_checking_memory_coupled` (`M4Framing.lean:4237`) with §5 `arcCowLaw` for `ArcGetMutLaw` | PhysInv: `InputUnpacked`; handle and row preservation read off that lemma | W4 | 1 |
| image `decode` on a written stream | `fresh_writer` (`Image/FreshProof.lean`, `FreshWriter`): the stream's directory loads and its catalogue is the input's | that `Image.decode` (`Image/Decode.lean`) returns the input's rows on the stream: every record decodes and `DerivedAgree` holds (the three hash tables resolve every key as the records do, `DECL_INDEX` is the index of the declaration records, every hinted node has a bucket key, `FREE_NAMES` is the free-variable nodes with one per variable, `MetadataAgrees`, distinct name keys, strictly increasing declaration keys; for a bootstrap image written with a registry, the registry's level entries with byte `0` are closed levels and its owner table is two-sided, `RegistryLevelsClosed` and `RegistryOwnership`). Until this is proved, the flat external-bytes premise is known to be satisfiable only through this lemma | W5 | 1 |
| trusted reader has no module view | `snapshot::create` calls `read_trusted` on `Input::new` (`snapshot.rs:84`, kernel pin `f7b82d7bdb`) | `views.current = none` at that call, from `Input::new`, so the in-module branches of the trusted reader are not reached (`Export/Format.lean`, the trusted export premise) | W5 | 1 |
| module journal marks | `ModuleJournal` (`EndStatement/ModuleJournal.lean`) | that every frame on a reachable input's stack has a recorded `SavedMark` (so `lift` and `survivors` never take their discrepancy branch), and that a restoration across an import leaves a registry that no longer lists the dropped segments' modules | W5 | 2 |
| restored view data | `views.rollback` in `Input::rollback` (`parse/transaction.rs:590`, kernel pin `f7b82d7bdb`) | that the view data the module journal restores from a rolled-back mark equals the post-state's registry, owners and view (amendment A5) | W5 | 2 |
| manifest dependencies at return | `WriterAt.depAddresses_of_input`, `ArtifactToolchainOK` (`of_empty`, `of_frame`, `after_enter_module`, `after_writer`, `after_import`), `ReceiverLocalAt.depAddresses_of_input` (`ModuleDeclareFacts.lean`) | — (every transition step of `ArtifactToolchainOK` is proved; threaded into the reachable-input invariant alongside `RegistryOwnership`/`ClosureOrder`) | W2 | 0 |
| M4 import coverage | `PayloadFieldsRead` (`ModuleDeclarationReads.lean`), `ReaderBinds.decoded_section` (`ModulePayloadReads.lean`), `WriterBinds.decoded_section` (`ModuleReturns.lean`), `ModuleWireView.lean`, `transportReady_of_receiver` & `import_section_replay_bridge` (`ModuleImportBridge.lean`) | piece (b): end-to-end semantic import bridge from `ReceiverAt`, `ExternalBytesEq` and `module_arms` to `ReplayEq` for arbitrary decoded delta entries, renamings and rule sets (retiring `ArtifactReplayCodecPremise` in `M4Artifacts.lean`) | W2 | 2 |
| overlapping public spans on distinct receivers | signed amendment in `ideas/kernel-soundness/host-interface.md` (`DisjointLivePublic`, `ExecToConcurrent`, `ExecTo.toConcurrent`, `ExecToConcurrent.leave_at_endState`, `returned_concurrent_adequate`, `linked_concurrent_lifts`, four-field `OpeningArc` exclusivity) and `image-interface.md` (rename-keyed writer selection `t_ren(w) < t_acq(r)`) | Lean proofs over `Leap.Host.Occurrence` / `Leap.Host.Generated` (lifting seriality in `PublicOps` / `ExecTo` to `ExecToConcurrent`, proving `ExecTo.toConcurrent`, `ExecToConcurrent.leave_at_endState`, `HostRepConcurrent` adequacy, rename-keyed file product selection, and four-field outer-`Arc` exclusivity across concurrent `thaw`/drops) | W3, W2 | 3 |
| `ExportIndAdmit`, `WrittenCtorTele` (`Check/InductiveObligations.lean`) | built at the introduction of a level-zero, index-free, single-constructor member from its stored constructor type (`theory/SessionTheory/Rows.lean:234`, `session-interface.md:396–400`) | the producer | W4 | 3 |
| `ExportIndAdmit`, `PropProjMotiveOKForDecor` per decoration | the admission's prop-projection check (`theory/SessionTheory/Rows.lean:398`) | the producer | W4 | 3 |
| `ExportIndAdmit`, `TypedFieldExchange` per constructor | the admission's `fieldExchanges` (`theory/SessionTheory/Block.lean:207`) through `rowFieldExchange_of_typed` (`Nbe/FieldExchange.lean`) | the application at the admission | W1 | 3 |
| `ReadPhys.install_safe`, `ReadPhys.install_unsafe` (`Check/NdjsonRead.lean`) | `install` runs `Input::context` before validating and can allocate a fresh context, so `InstallPost`'s EnvOK, KnownOK and liveness at `inp'.context` come from `input_context_envOK` and `input_context_progress` (`Check/PackageContext.lean`, `Check/KnownResolutions.lean`) | `ReadPhys` and `InstallPost` carry EnvOK at LIVE and `CachedContextOK`, kept by install, `commit_rewind` and the constant arm (new fields to both reviewers) | W4 | 4 |
| trusted-reader agreement (§A4): on every file the export grammar accepts (`Export/Format.lean` `decode`) and `read_trusted` returns on, the installed rows are the grammar's `ExportDecl`s | `ingest::lines`, the term records of `NdjsonRecords`/`NdjsonLines`; `fast_line` and `fast_declaration` against the general reader; the trusted installs (`trusted_entry`, `trusted_unsafe_inductive`, `inductive::add`) | the lemma, after its plan section is signed | W4 | 9 |

## Physical fields (20)

| Field | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `newInput` | `input_new_coupled_init` (EPS:11735) | drained and empty-map facts stated off its coupling | W4 | 1 |
| `strName`, `numName` | `str_name`/`num_name` builder arms of `M1EntryStep` (EPS:9347), `InternName.lean` | the stored-cell equation and `MapSame` under PhysInv | W4 | 1 |
| `level`, `node` | builder arms of `M1EntryStep`, `worldAgreesC_of_builder_step` (EPS:1002) | the stored-cell equation under PhysInv | W4 | 1 |
| `declareOk`, constants | `declare_ok_dispatch` (EPS:7496), `env_insert_rows` (`EnvInsert.lean:94`), `install_uninterpreted_ok` (`InstallUninterpreted.lean:136`), `coupled_install_safe` (`NdjsonCouple.lean`) | MapErrOkLaw (W3, linking `map_err`); `BuiltinsValidateFrame`; the automatic submit at `BATCH` (lemmas assume `hNoSub`); reading the delta from `MapDeltaMatches`; theorem fingerprint `fingerprint_of` against `SpecFpExpr` | W4, W3 for MapErrOk | 2 |
| `declareOk`, quotient | `quotient_declare_outer_tables` (EPS:5775), `quotient_package_entry_sound` | delta layout of the quotient rows | W4 | 2 |
| `declareOk`, inductive | `inductive_declare_entry_sound` (EPS:7775), `declare_checked_inductives_ok` (`GenerateInner.lean:775`) | the §3.2 role layout of `ExactFreshRows` (formers, constructors, primary and auxiliary recursors) from the installed rows | W1 | 3 |
| `declareOk`, mutual and flagged | `mutual_definition_block_ok` (`InstallUninterpreted.lean:520`), `install_uninterpreted_ok` | — beyond PhysInv | W4 | 2 |
| `declareOk`, duplicate | `declare_ok_dispatch` (identical arm, `inp' = inp`) | a comparator lemma for `identical.rs` giving `PhysDuplicate` | W4 | 2 |
| `declareErr` | `transaction_result` sets the poison | row-keeping on every partial-install `Err` path (constants, quotient, mutual; inductive with W1) | W4, W1 | 2 |
| `flushOk` | `flush_ok` (EPS:3822) | MapErrOkLaw | W4, W3 | 2 |
| `flushErr` | `transaction_result`; `SessionReach.flushErr` (`layered/Layered/Session/ReachFlushStep.lean`) from `flush_err_poisoned`, `flush_queue`, `flush_fields` (`Check/FinishQueue.lean`) and `InputCore.flushEnv`/`flushGrow` (`layered/Layered/Session/FlushErr.lean`) | — | W4 | 2 |
| `checkpointOk` | `Transaction.lean` checkpoint lemmas, `flush_idle` (`Transaction.lean:382`) | non-idle opening flush | W4 | 2 |
| `checkpointErr` | as above | the refusals after a successful flush (identity exhaustion, `begin_transaction`) | W4 | 2 |
| `commitOk`, `commitErrOwned` | `Transaction.lean` commit lemmas, `nested_transaction_trace` (`Transaction.lean:1142`) | the owned refusal is the flush's | W4 | 2 |
| `rollbackOk` | `input_rollback_world` (`Transaction.lean:989`) | the busy case (`finish` before rewinding); PhysInv's per-frame snapshot agreement (`EnvJournaled`) with the checkpoint event | W4 | 2 |
| `whnfOk`, `inferOk`, `defEqOk` | `whnf_under_sound` (`QueryRead.lean:574`), `infer_under_sound` (`QueryRead.lean:775`), `is_def_eq_under_sound` (`Query.lean:1251`) | drained, `MapSame` and `ArenasKeep` read off them | W4 | 2 |
| `whnfErr`, `inferErr`, `defEqErr` | the queries' opening flush | the split into drained-after-flush and poisoned | W4 | 2 |
| `flushOk` and `declareOk` with a batch pending | `InputReady.returned` (`layered/Layered/Session/Reach.lean`), `submit_jobs_returned` (`DispatchReturned.lean`), `flush_workers_settling` (`FlushWorkers.lean`), `SessionReach.flushOk` (`layered/Layered/Session/ReachFlushStep.lean`), `StorePoolEntryOK.extend` (`PoolGrowth.lean`), `JobOf.ready` (`layered/Layered/Session/JobReady.lean`), `check_job_validated` (`JobValidated.lean`) | the dispatch sites in `declare`: `BatchReach` and `returned` from `submit_jobs_returned`, and the joined slots' `JoinedOK` from `DispatchResults` and `JobOf.ready` moved to the worker's world; moving `JobOf.ready` (with the predecessor cut's generation context `cutGen`) from the input's static world and capture to the worker's `j.Wp` and `j.capture`. At the dispatch site `JobOf.ready`'s catalogue is `InputCoupled.settledCatalogue` (`layered/Layered/Session/FlushReady.lean`) of the unpoisoned input reaching `submit`, and its name keys are `InputCore.keys`; declare's context capture through `StorePoolEntryOK.extend` | W4 | 2 |

## Semantic fields (23)

| Field | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `init` | — | the definition of C | W4 | 4 |
| `newInput` | `input_new_coupled_init` (EPS:11735), `cutOK_fresh` (`Fresh.lean`) | C | W4 | 5 |
| `builder` | builder arms of `M1EntryStep`, `worldAgreesC_of_builder_step` | C; `hAuthEq`/`hStoreAuth` derived from PhysInv (`nativeAuthorizedFrame`, `NativeAuthorization.lean:44`) | W4 | 5 |
| `declareOkFresh` | `coupled_install_safe`, `coupled_install_unsafe` (`NdjsonCouple.lean`) | C's queued certificate (blueprint open question 1); the `RowPremises` (`hResolvesFoot`, `hSpellings`, `hKnown`, `hReservedStep`) derived, not supplied; `hNatStep` | W4, native-Nat worker for `hNatStep` | 6 |
| `declareOkDuplicate` | identical arm of `M1EntryStep` | C | W4 | 5 |
| `declareErr`, `flushErr`, `refusalPoisoned` | — | C on a poisoned input (settled cut and frames only) with PhysInv tolerating debris rows | W4 | 5 |
| `refusalUnchanged` | input unchanged by the graph | C stable under the prefix advancing | W4 | 5 |
| `rollbackOk` | `input_rollback_world` | C's saved targets | W4 | 6 |
| `inspection`, `viewNaming`, `memory` | `display_name_coupled` (6346), `declaration_name_coupled` (6852), `take_large_checking_release_coupled` (3423), `release_checking_memory_coupled` (4237) in `M4Framing.lean` | C | W4 | 5 |
| `openSettle`, `closeSettle` | `FlushBatchAdmit.run` (EPS:9129), `flush_batch_stepF` (EPS:10825) | M; the automatic-submit batch's certificates | W4 | 7 |
| `settleConstant` | `FlushBatchAdmit` axiom/definition/opaque/theorem arms (EPS:8770) | the axiom arm without `hAxOK`, the reserved axioms (`propext`, `Classical.choice`, `Quot.sound`, `Lean.trustCompiler`) included, for which the discharge uses the Rust check of the canonical shape (`builtins::validate`, `reserved_shape`); the bridge from a target to a diagram world (`CatalogueEq`, `AxiomLedger`); `hNatStep` | W4 | 7 |
| `settleQuotient` | `declareQuotType` arm of `M1EntryStep`, `quotient_package_entry_sound` | `hPropProj`/`hHeadTy`/`hCkBridge` derived; the bridge | W4 | 8 |
| `settleFlagged` | `coupled_install_unsafe`; flagged arm of `StepDeclCore` | the bridge (zero logical entries) | W4 | 7 |
| `settleInductive` | `InductiveEndToEnd.lean`, `RecursorIH.lean`, `CheckBlock.lean` | the recursor bridge for `ctors ≠ []`; restriction (B); literal-Π families | W1 | 9 |
| `settleNestedInductive` | `CheckBlockNested.lean`, `NestedRestore.lean` | the nested frames (`NestedPassFrame`, `NestedPrefixFrame`, `RestoredFrame`) | W1 | 10 |
| `queryWhnf`, `queryInfer`, `queryDefEq` | the M3 per-call lemmas above | the bridge at C's target | W4 | 8 |

## Closed transcripts

| Field | Producing proof | Missing | Owner | # |
| --- | --- | --- | --- | --- |
| `M1Witnesses b` | Open. `Probe.Assembly` gives conditional evaluator lemmas for supplied checker runs (exploratory, outside the release build). | both transcripts through the real builders, comparator, validator and settlement on the build-indexed graph. Construction needs the successful exclusive borrow of the fresh universe interner’s allocation at its actual `Arc::get_mut` call, with the writeback installed in that allocation, and the actual vector capacity reads on each nonempty-tail `Base.append` during the first checkpoint; allocation identity is implemented on the borrowing side only (`Arc::get_mut` / `OpeningArc`), not yet on the allocating side (`alloc.sync.Arc.new` is not yet an instruction site, and the closed first-open replay waits on it) | W3 | 11 |
