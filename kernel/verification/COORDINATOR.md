# Kernel proof: coordinator notes

Coordinator-only notes for the leap-kernel correctness proof, kept current-state: edit in place, never append history. The coordinator thread is `150cff60-70e5-4c5a-bc88-7107551809b4`. Technical content lives in the plan (`ideas/kernel-soundness/` on `stateful-layer-plan`) and in the Lean; this file records who does what, standing rules, and open items.

## Goal and standing directives (Gregor)

- Prove `kernel_sound` for the frozen kernel with no unproved premises and no in-house kernel code taken on trust. The kernel stays safe Rust.
- Wall time is the speed goal.
- The kernel is frozen at `fd7185ea7f` (main `5871502385`). Kernel changes land only as proof-fix trains: both reviewers accept, an A/B runs at the exact landing SHA, then W3 re-extracts.
- Gregor decides only human-level matters: weakening or narrowing the end statement, additions to the trusted base, budget and worker count. Strengthening the theorem is never a question for him. Present decisions in plain terms (trust, scope, budget), not proof internals.
- Writers (Neon) write statements and drill into the riskiest parts of their blueprint ("rest of the owl"), decomposing every obligation until its proof is mechanical. Provers (Claude Opus) prove. A prover pushes back to its writer any obligation that isn't mechanical (it needs a new idea, route, invariant or design choice), and an undecomposable step is a finding for the reviewers. Writers never get proof tasks, provers never write statements.
- Each writer/prover pair shares one VM and builds in parallel in separate worktrees. If parallel builds run out of memory, move the pair to a bigger VM (fork with `--type`); never serialise or split them.
- Neon credits are running low (Gregor, 12-09): Astra stays on Neon as the one Neon advisor; wave 1 moved to Claude Opus; pair 2 (2a on Neon, 2b) finishes M2 (Rep layer plus the term/NbE port it needs), hands over in SORRIES.md, and pauses. Pair 1 then owns all areas. GPT/Codex is usage-limited. Before any provider switch, confirm which instance actually threw the error and move only that thread.
- Don't grow the workforce or start sub-agents without asking.
- Third-party crate models (Gregor, 12-09): the reviewers decide further crates jointly under the std-rule conditions and record the pinned versions in premises §0; they report each decision to the coordinator, who relays it to Gregor. End-statement weakening or narrowing is still held for Gregor.
- Standard-library trust (extended by Gregor on 12-09 to the crates num-bigint, smallvec, rustc-hash and bytemuck) is a standing rule, not a per-case question for Gregor: the proof may assume the behaviour of Rust's std, as long as each assumption is minimal and stated generally, so any project relying on std could reuse it, and is not tailored to what leap needs from the method. The reviewers apply this rule and decide; Gregor only hears about trust that falls outside it, such as in-house code or narrowing the theorem.
- Use `leap build` for Lean work once leap supports Lean 4.36. The proof projects are on v4.36.0-rc2.
- Never compile on the host; use Boat VMs (see `AGENTS.md` and `agents/WORKER-RULES.md` on main).

## Team

Thread ids are `thread:delegated-task:command%3Amcp%3A<parent>%3Adelegate-task%3A<id>`.

| Role | Model | Thread (parent/id) | VM |
|---|---|---|---|
| Reviewer Fable | claude-fable-5-2 | `37d3bf6e…/ac4f0e30-22fd-4a3a-9353-10cdcc6cda79` | — |
| Reviewer Astra | antigravity-2 gemini-4-neon high | `37d3bf6e…/c951782d-757b-4386-bc1c-f81319039fb7` | — |
| Writer 2a — PAUSED 12-09 (handover in SORRIES.md at repin `37bb610d89`; WIP branch `row16-writer-fresh-wip`) | antigravity-2 gemini-4-neon high | `3e86102d…/2d108207-60dc-4605-8802-e31317c6ef5b` | `bx_zux2amrd` (xlarge) |
| Prover 2b — on all of M2 (Gregor), then pauses; pushback to wave 1 | Claude Opus 5.5 | `3e86102d…/91bedd99-97f4-4aea-80a5-cbb33e86d9e9` | `bx_zux2amrd` (xlarge) |
| Writer wave 1 — pair 1 (stateful step layer, assembly) | Claude Opus 5.5 high | `a7c380e0…/9ae44238-92bc-4f94-892c-b46a366ff5aa` | `bx_68r2wyua` |
| Prover 1c — pair 1 | Claude Opus 5.5 | `5eba6058…/752ed2ad-4113-42d1-a9be-f4273344924a` | `bx_68r2wyua` |
| W3 (extraction, host generator, gates) | Claude | `46c6e8ad…/9963b1db-b438-4f26-a2aa-9b0ec7e94696` | `bx_uuagwf4u`, `bx_by5gqtzm` |
| Lead (kernel speed on leap entry points) | Claude Opus 5.5 | `46c6e8ad…/92aa38f9-ba2b-4998-9351-c6708e810dca` | `bx_fugsrjxd` |

Pairs own areas end to end (Gregor, 12-09). Pair 1 (wave 1 + 1c prover): Layered/Stateful/{Inductive, InductiveZeroRank, Declare, Flush, StepSim, Module, ModuleImport, DagSim, Query, Marks, HostBridge, Native/*}, Statement/NonVacuous and the top-level assembly. Pair 2 (2a + 2b): Host/* (including the worker-pool contracts and std rows), Layered/Terms/*, Layered/Nbe/*, the Rep layer (RepModel, Phys, EngineFrame, Rep), Image/* and the writer chain. A prover proves only its own writer's statements and pushes back only to that writer.

The reviewers decide technical questions jointly: each derives independently, then they compare and send one answer. Hard conceptual questions go to them; the rest is settled within the team. The stall watcher is scheduled task `scheduled-task:2e901586…` with state in `~/code/leap-scratch/stallwatch-kernel` (`paused` lists parked threads). VM alerts go to the thread recorded in `~/code/leap-scratch/remote/vms.tsv`.

## Branches

- `kernel-metatheory`: proof trunk. M6a+M6b, 1c and the green-trunk fix have landed; the full default-target build is green. The release audit registers 6 exports. The interim session-stream claims are retired until `Layered/Stateful` registers its own.
- `stateful-layer-plan`: the plan, co-signed and re-pinned to `fd7185ea7f`.
- `repin-c34cd01426`: the port of the base and stateful layers to the frozen extraction. W3 owns the extraction and generated host files; 2a, 2b, wave 1 and the 1c prover port and prove on it.

## Trusted base (approved)

- Metatheory axioms: `propext`, `Classical.choice`, `Quot.sound`; `K_consistent` adds `Cardinal.exists_inaccessibles`.
- `ExtractionAndHostPremises` (`arcCowLaw` and `bigUintArithLaws` removed as provable or unused): `kernelImage`; `platform64` (`numBits = 64`; scope, Gregor informed); `sizeOfTotal` and `sizeOfUsize` (Gregor approved); `sortUnstableByKeyLaw` and `sortUnstableByLaw` (generic sorted-permutation contracts under a lawful order, no stability; std rule, co-signed as flag 2a-14).
- Standard-library and approved-crate models (num-bigint 0.4.8, smallvec 1.16.4, rustc-hash 2.1.3, bytemuck 1.25.2): `Arc.get_mut`; generic `OnceLock`/`Mutex`/`MutexGuard` rows (Gregor's condition: minimal and generic to the method, nothing about leap's use); the backward `Chars::next_back` and forward `Chars::next` models (patch `b9be8a80bd`, signed by both).
- Extraction externals are uninterpreted non-`Prop` symbols; proof devices are refused in generated cores.

## Open items

- **`refuse_in_cores` gate:** signed by both at `328e59205e` (zero exemptions). Conditions for the generator and audit: the command is last in every checked module; the end statement takes cores only from checked modules; cores never use lemmas stated about source functions.
- **Writer chain row 16:** the full decomposition (WriterDecodes, WriterFreshSections, WriterExtendingSections, DirChecksAny, WriterBootstrap) is design-signed by both at `65980ad4b7`. Final sign-off waits on the 1c prover proving the assemblies (`extending_writer_decodes_of_sections`, `base_image_reads`, `encode_bootstrap_registry_of_parts`) before any section specs.
- **Third-party crates:** approved by Gregor. num-bigint, smallvec, rustc-hash and bytemuck fall under the std rule. memchr, mimalloc, blake3 and the BigUint hash are bare. Fable records the crates in premises §0.
- **2b:** the push spec is done (`storage_node_spec`/`terms_node_spec` at repin `62a197f5b9`, 0 sorry, no w64 needed). Next it repoints Layered/Terms/* onto the spec, then RepModel → Phys/EngineFrame/Rep → Query. The 1c prover ports Build.lean's comparison half and Meta*/Poly/Cache; 2a ports Layered/Nbe/** and the Check slice.
- **W3:** all 113 Bodies/Recovers module pairs pass, including L014_0 (the nbe mutual block), at `repin-c34cd01426-wip` `561811d8b5`: 2,034 recoveries, gate and get_mut confinement clean. Whole derivation is 28.5 min wall on one xlarge (L014_0 ~19 min). The Aeneas-switch fallback is NOT needed. Before main-path landing: the reviewers audit the fixes since `eef08f1534` and sign the `eqRec_const` / `eqRec_const_apply` whitelist. Next: Boundary/SessionProgram regeneration (retires the old Host/Generated.lean, which blocks SessionProgram), the five transfer proofs, then the single re-pin after kpf2 lands.
- **Kernel trains:** `kernel-query-handles` (query validation plus `is_special_name`) LANDED on main at `05d1b65649` (kernel gate overridden on the bimodal subLimbs case, with evidence in `69dc437642`). The client fix `kernel-client-absent-main` LANDED on main at `335468aba0` (CategoryTheory check −85%). `kernel-proof-fixes-2` (4.36 fix: change 2 reverted, plus the `reading_open` rule) is accepted by both at `45dd02f74d`, merged at `1b7d8da8d1`; final A/Bs are running, then W3 extracts, then it lands and the lead tells LP. A possible Mathlib cost of about +0.3% instructions is the coordinator's call. `kernel-proof-fixes-3` (pool Task enum) is next. Speed finding: the leap-path gap is mostly the client re-sending the same declarations to the kernel (Monoidal.Mon: 1,105 decls sent 20,035 times, about 92% of its check; ComposableArrows 83%). Suspected causes: `kernel_forms` breaks the `Kept::key` match, and `retract` drops confirmations. Leap main assigned the client fix (A) to the lead, landing through `land`. PGO/BOLT for leap's shipped binary was passed to Leap main (Gregor). Leap's infra worker takes it after the 4.36 cutover, with the rustc 1.100.0 bump; infra will tell us when that lands, so the kernel's PGO counter filter can go (the LLVM 23.1.1 bug). Fixes land as `kernel-proof-fixes-2`, gated on leap-path wall time (elab-ab).
- **Host replay soundness (flag 2a-12):** the lower Host layer is green at repin `b4bf133ae7` (wildcard-free over all 25 sites). The upper files (WorkerProgram, CheckpointBody, Concurrent, NonVacuous, Transfer/*) wait on W3: the `onceLockGetMutBack` site, a real `parse.checkers.Handle`, and the regenerated `Host/Generated`. 2b then proves the seams.
- **Module model:** the no-op `declare` refusal rule for import roots is co-signed (plan `c7107a2f90`, a one-line `Step.lean` change by wave 1); it doesn't narrow the end statement. Module.lean and DagSim are unsigned (Fable M1–M6, Astra D1–D5).
- **Port branch and trunk:** `repin-c34cd01426` merged trunk at `0bbc50ebe6` (wave 1). Merge trunk into the port after every trunk landing.
- **Stateful statements (wave 1):** Module.lean and DagSim.lean are design-signed by both (fixes at `6309fe7aaa`). The StepSim rest-of-the-owl pass is at `aa43b73a49` (3 bugs fixed, seams pushed down) and with the reviewers. Wave 1 is now redesigning Statement/NonVacuous.lean (2-lane replay) and the worker-pool contracts (after W3's probe). Routed: 7 of 8 Boundary `Body.lift` arms need generated cores (W3); Query/Marks fixes (2b).
- **In-house code still opaque in the host model:** the plan is co-signed and assigned. W3 extracts the worker pool (`parse/checkers.rs`), `catch_worker`, `next_checkpoint`, the mapped-backing wrappers and the BLAKE3 wrapper, and wires the implicit drops. 2a writes the generic std rows (channels, mutex, spawn, thread-locals, catch_unwind, fetch_update). Wave 1 states the derived contracts; the reviewers sign before proofs start. `blake3::hash` stays a bare third-party function, with collision-freeness as the existing escape clause; the limits and cancel polls stay unconstrained. Flag 2a-12's delivery rows become a theorem. Probe result: the pool does NOT extract as written. Its task type, delivery trait and pool type are mutually recursive, and Aeneas refuses the group; `thread_local!` BOUND doesn't translate either. Wave 1 proposes a kernel change: the task type becomes a closed enum of the two deliveries, plus one generic std rule for `LocalKey::with`. The reviewers decide; if accepted, the lead writes it as its own train. FlushWorkerContracts stay unprovable until then; not on the chain's critical path yet.
- **Wave 1 bridge findings:** neither is a kernel bug. Finding 1 is fixed by `RowRefsClosed` inside `Model.Checks`, co-signed by both with conditions: no end statement changes meaning, the prefix closure is a proved lemma, `checks_rename` gets `hrefBack`, and the builtin-slot masking is handled. Finding 2 uses the masked world in HostBridge. The native verifier bridge (NativeVerifySound, `d6c9c8e5e5`) needs changes from both reviewers (Fable: 4 DecideFuel defects; Astra: N1–N5). Std sorts (2a-14) are co-signed under the std rule.
- **Extraction design (Gregor's aeneas-pp question):** stay with one Aeneas extraction plus the Lean deriver; no switch now (joint verdict of Fable, Astra and W3). Revisit only if the nbe mutual block can't be derived. Owed regardless: W3's syntactic one-read-per-host-call check, run with the gate, failing closed, with controls; the reviewers audit it. The recovery theorems don't certify read multiplicity.
- **M2 scope (measured by 2a):** remaining are 6 Terms files, 3 NbE leaves plus 8 assembly modules, and the Rep layer (RepModel, Phys, EngineFrame, Rep). The Rep layer still uses pre-freeze fields and transitively imports ~90 unported Layered.Check/Session modules; wave 1 decides whether to decouple or port them. Gregor: 2b does all of M2, critical-path files first (EvalApp, StoreBuilders, Substitute, Import), then the Rep layer proofs.
- **Chain frontier (wave 1):** every reachable Check/Session/Rep module of the `kernel_sound_assembled` chain builds on the port branch; 59 reopened proofs are listed in SORRIES.md for the 1c prover. The frontier is only 2b's: EvalApp (88 chain modules behind it), StoreBuilders (79), Substitute (30), Import (14).
- **Arc::get_mut and frames:** `arcCowLaw` is proved as `arcGetMutLaw` (`004b592e72`) and removed from the premises (`5bef2c9e19`; Fable signed, Astra pending). W3 must keep the proof working once the stand-ins are sealed. Most store writes go through `arc_exclusive_mut` (get_mut then expect), where the proved transfer in `Host/Transfer/Exclusive.lean` carries frames to real runs. Six functions return on a `none` reply along another branch: `record_new_name`, `insert_arc`, `save_decls`, both `pages_mut`, `Pages.trim`. Any statement reaching them needs its own transfer or the body-level form. 2b and wave 1 map each law-carrying statement to the sites it reaches. W3 owes the transfer instances for Terms.freeze, Terms.rewind and Arena.freeze.
- **Capacity note:** 2b's `EnginePhysFrame` (the Inv-free evaluator frame gating ~44 EngineFrame lemmas) is multi-day. When W3 finishes Host.Generated, move the generalised KeepsTerms/EngineTermsFrame framework half to W3, who wrote that automation; 2b keeps the per-site lemmas.
- **For Gregor (decisions made while he was away):** num-traits 0.2.19: one default-method model accepted under the rule; it is unreachable from the theorem's roots (Fable and Astra, 12-09). The four approved crates are recorded in premises §0 (`392d0a26be`, with the bytemuck alignment tied to the loader check `flat.rs:301-303`).
- **Known kernel bug, not fixed under the freeze:** the image writer allows `2^31 - 1` wide masks and the loader refuses that count (`flat.rs:222`, `>=` should be `>`).

## Performance reference (frozen kernel)

- Arena Mathlib export: 22.9 s wall on 4 threads (same VM), 492 G instructions:u. Quiet 8-core host: 37.6 s.
- Other kernels (earlier snapshot, not re-measured): gruszka 20–22 s / 475 G, nano-lean 33–34 s / 374 G, alien 340 G, lean-jl 361 G, mathgraph 524 G.
- Leap build path, full Mathlib: the check stage is 2,964 G instructions, about 101 s of the 1,530 s build and about 6x the arena. `Mathlib.CategoryTheory` is 990 G. Source: `~/code/leap-scratch/panel/speed-arch/{plan,neon}.md`.

## Process rules

- Messaging: steer first, use auto when no turn is running, never queue. Apply worker changes immediately (interrupt, change, resume). Message only when the recipient must act. Answer agents in their own threads. Workers talk to peers directly.
- Landing on `kernel-metatheory`: both reviewers' independent ACCEPTs at the exact candidate SHA, then a `--no-ff` merge by the coordinator. Nothing with `sorry` lands.
- Kernel trains on main: both final ACCEPTs plus an A/B with `verdict: pass` at the exact SHA (instructions:u 0.1%, median RSS 3%; wall recorded, and gated for parallelism changes).
- Flags are prefixed by stream (`2a-`, `2b-`, `1c-p-`). A change to a signed interface is flagged to both reviewers before anyone builds on it.
- Don't let workers idle waiting for reviews: they fold findings in later and move on to the next item.
