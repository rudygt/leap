# Ingest pipeline design: checking while reading and replacing S1

## 1. Problem and baseline

On arena Mathlib (4 threads, Boat VM `bx_uuagwf4u`, `~/scratch/arena/phase1-report.md` and `~/scratch/arena/vm/vm-profile2/span.txt`), `leap-kernel` takes 56.7–60.5 s wall time, 173–180 s CPU time, 637.3 G `instructions:u` and 6.2 GiB peak RSS. The serial `commit` thread runs alone for the first 22–24 s (103 G `instructions:u`, 16% of total instructions; `vm-profile2/span.txt` records 23.8 s before the first `check` sample) because `read_inner` sets `defer_submit = true` (`kernel/src/parse.rs:580`) and starts no worker until EOF. Four `check` workers then run for the remaining ≈35 s (534 G `instructions:u`, 84% of total).

At the same time, `Input::install` (`parse.rs:1210-1212`) still carries the `BATCH = 32768` auto-submit path for `declare()`, which leaves background workers and a `PendingBatch` alive between public calls. Section 2 of `ideas/kernel-soundness/stateful-layer-plan.md` (S1) identifies that 3-line branch as the sole cause of the cross-call in-flight batch half of `Rep` and `RepFailed` (`BatchReach`, `DispatchResults`, `InputReady.returned`, `PoolEligible.batch`, `StorePoolEntryOK.extend`, `FinishReady`, Deltas B/B2/B6).

The goal of this design is twofold: eliminate all cross-call asynchronous batch state from `Input` (achieving the full S1 proof simplification), and overlap checking with NDJSON ingestion strictly inside `read_inner` without regressing instructions or peak RSS.

## 2. Replacing S1: zero state surviving public calls

We remove `pending`, `pending_batch`, and `defer_submit` from `Input`, remove the `BATCH` auto-submit branch from `Input::install`, and remove `impl Drop for Input`. `Input::install` only appends the new `Job` to `self.jobs` and never dispatches checking workers. `Input::flush` runs a synchronous helper `check_queued` that takes `self.jobs`, dispatches workers into a stack-local `InFlightBatch` guarded by a local RAII drop guard, joins all workers, retires every `TermsLease` and `SnapshotLease`, returns warm `Store`s to `self.stores`, runs cold `recheck` on failure if reordered, and drops the batch before returning.

Between any two public calls (`declare`, `flush`, `read`, `read_and_check`, `checkpoint`, `commit_checkpoint`, `rollback`, `query`, `release_checking_memory`, `enter_module_view`, `ensure_quiescent`), the following invariants hold unconditionally by type structure rather than runtime checks: no checking workers are running for the `Input`, `self.t.leased() == false`, `self.env.held() == false`, and no `PendingBatch` or `Dispatched` handles exist on `Input`. `Input`'s cross-call job state shrinks to `jobs: Vec<Job>` and `stores: Vec<Store>` (plus `large_checking_release: bool`). On `rollback`, there are no background workers to join (`self.finish()` disappears), and `Rep`/`RepFailed` drop the entire in-flight batch machinery as specified by S1.

## 3. Thread roles during NDJSON streaming (`read_inner`)

Overlap between reading and checking lives strictly inside `Input::read_inner` (used by `Input::read` and `Input::read_and_check`), and only when `self.threads.get() > 1 && self.transaction.is_none() && self.env.decls().is_local_only()`. The `Call` alphabet of the stateful-layer proof (`EndStatement/Calls.lean`) does not include `read`, and even for callers of `read` no workers or leases ever outlive the `read_inner` call.

During an active streaming `read_inner` call with `T = self.threads.get()` configured threads (4 in the arena):

| Thread | Count | Role during ingest | Role after EOF |
| --- | --- | --- | --- |
| `read` (`ingest.rs`) | 1 (I/O-bound) | Reads stdin into 4 MiB line-aligned blocks and sends them over a 2-block `sync_channel` to `commit`. | Joined at EOF before final checking. |
| `commit` | 1 | Runs `fast_line` / `fast_declaration` / `general_line`, interns names/levels/terms into `tail`s, checks closedness/dependencies/universe scope, runs synchronous inductive and quotient validation, appends safe jobs to `self.jobs`, and polls/dispatches streaming batches without blocking. | Immediately drops ingest-only tables (`names`, `levels`, `exprs`, `dependencies`, `dep_graph`, `env.name_intern`) when `drop_ingest` is set, helps finish any still-running streaming batch, joins it, drops `t.hints` and arena `tail`s, then drives the final `flush` batch. |
| `check` (pool) | `T - 1` during ingest; `T` after EOF | Checks one prefix batch of `STREAM_BATCH` jobs at a time against a frozen `(t_k, env_k)` snapshot using existing work-stealing `Shared` queues. | If a streaming batch is still running at EOF, one additional helper worker joins its `Shared` queue to steal remaining work so all `T` cores stay busy; once settled, all `T` workers check the remaining jobs in `self.jobs`. |

Running `T - 1` checking workers alongside `commit` keeps active CPU-bound threads at `T` (4 on `KERNEL_THREADS=4`), respecting 4-core CPU slots without oversubscribing. On `T = 1` (`KERNEL_THREADS=1`), streaming is off and `read_inner` checks everything at EOF as today.

## 4. Batch cadence, zero-CoW snapshots, and memory bounds

### 4.1 Fixed-size prefix batches with non-blocking polling

On Mathlib, `commit` produces declarations roughly 2× faster (≈33k decls/s) than 3 checking workers consume them (≈15k decls/s). Dispatching all accumulated jobs in `self.jobs` on each turn would double batch sizes exponentially (32k → 68k → 145k → 300k), letting `t.nodes.tail` and `t.meta.tail` accumulate tens of millions of nodes while a long batch runs and blowing past the 6.2 GiB RSS budget.

Instead, `read_inner` uses a local `Option<InFlightBatch>` (at most one batch in flight at any time) and drains a fixed prefix of `STREAM_BATCH` (target 24,576–32,768 jobs, tuned by A/B) from the front of `self.jobs` whenever `self.jobs.len() >= STREAM_BATCH`:

1. Each dispatched worker decrements a shared `AtomicUsize` (or increments `done_workers`) right before sending its `Outcome`.
2. In `read_inner`'s line loop, every few hundred declarations (or on every safe declaration when `jobs.len() >= STREAM_BATCH`), `commit` performs a single relaxed atomic load to check if `in_flight` has finished. `commit` never blocks waiting for workers while ingesting, except under the hard `tail` RSS guard below.
3. When `in_flight` is finished (or `None` and `jobs.len() >= STREAM_BATCH`), `commit` settles `in_flight` (joining workers, retiring `TermsLease` and `SnapshotLease`, collecting warm `Store`s into `self.stores`, and aborting early on any `Err`), calls `self.t.freeze()` — which flushes **all** nodes ingested so far (including those belonging to later queued jobs in `self.jobs`) from `tail` into the pre-reserved `base` in one `memcpy` with zero `base` reallocation — and dispatches the next `STREAM_BATCH` jobs from the front of `self.jobs`.
4. Safety RSS guard: if `self.t.nodes.len() - self.t.nodes.base_len()` exceeds `MAX_TAIL_NODES` (e.g. 12M nodes, ≈384 MiB across `nodes` + `meta`) because a single pathological theorem stalls an in-flight batch, `commit` blocks to settle that batch before reading further. On normal Mathlib runs a 24k–32k batch takes ≈1.5–2.0 s on 3 workers, during which `commit` ingests ≈5M–7.5M nodes (≈160–240 MiB in `tail`), well under the cap.
5. At EOF, if `in_flight` is still running, `commit` immediately frees the unused ingest tables (`names`, `levels`, `exprs`, `dependencies`, `name_intern` when `drop_ingest` is true), dispatches one extra helper worker from `in_flight.base_terms.fork()` into an extra empty slot of `in_flight.queues` so it steals half the largest remaining queue (keeping all `T` cores busy), joins `in_flight`, drops `t.clear_hints()` and shrinks empty `tail`s, and checks the remaining `self.jobs` on all `T` workers.

### 4.2 Zero-CoW environment snapshots

Today `Environment::snapshot_for_checking` (`env.rs:354-382`) clones `Arc::clone(&self.decls)` and `Arc::clone(&self.name_map)` even when `self.decls.is_local_only()` has already materialized `CheckingCache { dense_decls: Some(..), decl_meta: Some(..) }`. That forced `defer_submit = true` (`parse.rs:228-231`): while any snapshot held `self.decls` or `self.name_map`, the very next declaration or name interned on `commit` triggered `Arc::make_mut`, CoW-cloning a 722k-entry `decls` map and a 1.5M-entry `name_map` on every batch.

Every worker read of declarations either already goes through `env.get(n)` / `env.contains_decl(n)` (which read `checking_cache.dense_decls` and `decl_meta` in O(1)) or uses one of 12 direct `env.decls().get(&n)` calls (`check.rs:439`, `nbe.rs:1057,1391,1404`, `nbe/string_schema.rs:26,55`, `native.rs:171,212,215,294,2007,2028`) that can be replaced with `env.get(n).ok()`. Likewise, workers never run with `Context::LIVE` (`check.rs:28`); the only worker read of `env.name_map()` is the cold error path `synthetic::require` (`synthetic.rs:121`), which only ever looks up one of the 25 strings in `synthetic::SPELLINGS`.

Therefore, when `self.decls.is_local_only()` is true, the dense checking snapshot builds `checking_cache` (`dense_decls` + `decl_meta`), populates `snapshot.name_map` with only the ≤25 `SPELLINGS` present in `self.name_map`, leaves `snapshot.decls` empty (`Map::default()`), and holds no `decls_ledger` or `names_ledger` lease. (`self.names` and `self.name_keys` are `Arena`s and already fork in O(1) via `fork_leased()` with zero CoW.) When `self.decls.is_local_only()` is false (flat-backed snapshot images in `leap build`), `snapshot_for_checking` keeps the existing `Arc::clone` path unchanged. Over ≈14 streaming batches on Mathlib, rebuilding `dense_decls` + `decl_meta` copies ≈5M `Arc<Decl>` pointers total (≈100–150 ms, <0.25% of wall time) and eliminates 100% of map CoW clones.

### 4.3 Concurrent `commit_inner` rewinds while leases are held

While a streaming batch holds `TermsLease`, `commit` may validate an inductive or quotient record synchronously in `commit_inner` (`parse.rs:680-690`), which calls `self.t.rewind_nodes(nodes)` (and `native::record` / S5 `builtins::validate` may call `self.t.rewind(base)`). Because `nodes >= self.t.nodes.base_len()` and `base.1 >= self.t.u.levels.base_len()` always hold (the frozen prefix never shrinks during ingest), `Arena::drain_from`, `Arena::truncate`, `TermHints::pop`, and `verified_level_store::rewind` operate strictly on `tail` and already succeed while `leases > 0` (`scope_backend.rs:577`). `commit` never calls `t.freeze()` while `in_flight.is_some()`.

### 4.4 Peak RSS analysis (inferred, to be verified by A/B)

On Mathlib today, peak RSS is 6.2 GiB during post-EOF checking: ≈4.3 GiB retained terms/env (after `release_ingest_tables` frees ≈1.4 GiB) plus 4 workers × up to 432 MiB (`STORE_BYTES = 216 MiB`, oversized threshold `2 * STORE_BYTES`). During streaming near 95% of the stream, `nodes` + `meta` (≈3.4 GiB touched in `base` + ≤0.24 GiB in `tail`), ingest tables (≈1.4 GiB, or ≈0.95 GiB if item 9 removes `dep_graph.owner`), and `env` (≈0.7 GiB) total ≈5.5–5.7 GiB before worker stores. Giving streaming batches a smaller `store_budget` (e.g. `STREAM_STORE_BYTES = 48 MiB`, so 3 workers hold ≈144 MiB) keeps mid-stream RSS around ≈5.8–6.0 GiB (below the 6.2 GiB peak), while warm stores carry over across batches because `context.generation` is constant for the last 95% of Mathlib after `Init`.

## 5. Soundness, error determinism, and unwind safety

1. **Snapshot soundness:** Each streaming batch `B_k` checks jobs `jobs[a..b]` against `(t_k, env_k)` where `t_k` contains all nodes up to dispatch time (≥ all nodes reachable from `jobs[a..b]`) and `env_k` contains all declarations installed up to dispatch time (a superset of declarations before `b`). Every job in `jobs[a..b]` was already checked by `check_dependencies` to reference only declarations installed before its own position, and carries its own `job.context` captured before its installation — the exact same soundness invariant as `flush()` today.
2. **Error determinism:** At most one batch is in flight, and `B_{k+1}` is dispatched only after `B_k` settles with `Ok(())`. If `B_k` fails, `settle_batch` finds the earliest failing job in submission order inside `B_k` (running cold `recheck` if reordered) and `read_inner` stops reading and returns that error immediately; since `B_0..B_{k-1}` all succeeded, it is guaranteed to be the first failing declaration in the export. If the commit thread hits an error `late_err` (syntax, duplicate, dependency, inductive/quotient) before EOF, `read_inner` first settles `in_flight` (returning its error if it failed) and then checks any remaining queued `self.jobs` before returning `late_err`. This guarantees identical verdicts and first-error messages across `KERNEL_THREADS=1` and `KERNEL_THREADS=4` regardless of `STREAM_BATCH`.
3. **Unwind safety:** `read_inner` and `check_queued` hold `InFlightBatch` inside a local scope guard whose `Drop` joins any unjoined worker handles and retires `TermsLease` and `SnapshotLease` (and marks `transaction_failed = true` if unwinding) so no worker thread or lease can ever leak on panic.

## 6. Cheaper serial ingest (companion items)

Overlap alone leaves a floor of `max(ingest_wall, total_cpu / T)`. Cutting the serial commit thread's own 103 G instructions / 22–24 s wall time lowers both the floor and total CPU:

1. **Item 9 (separate experiment):** Replace the LIFO topological schedule with file order, deleting `DepGraph`, `check_dependencies_for` (10.1 G, 10% of commit; 450 MiB `dep_graph.owner`), `reorder_jobs`, and `kahn_lifo_order` (≈−300 lines). If file order is neutral or faster on worker instructions, streaming batches also skip per-batch `reorder_jobs`; if LIFO wins on worker instructions, streaming batches call `reorder_jobs` per batch.
2. **`fast_line` and `import_compound` cleanup (separate measured branch after S2/S3/S5/item 9 and the lead's Verus-strip `#[inline]`):** Dispatch `binder_info` on the opening byte instead of a 4-way literal loop, add `bvar`/`sort`/`il`/`letE`/`proj` to `fast_line` (targeting the ≈4 G JSON fallback), and reduce per-node work in `import_compound` (21.6 G, 21% of commit).

## 7. Expected wall-time gain and basis

All baseline numbers are *measured* (`~/scratch/arena/phase1-report.md`, `~/scratch/arena/vm/vm-profile2/span.txt`, `bx_uuagwf4u`, 4 threads). All projected numbers below are *inferred* and will be gated by the A/B protocol (`bench/kernel-arena/ab.sh`):

| Metric | Measured baseline | Inferred with streaming overlap (`T - 1` workers during ingest) | Basis |
| --- | --- | --- | --- |
| Serial-only ingest phase | 22–24 s | ≈0.8–1.0 s (first `STREAM_BATCH` ramp-up) | 24k–32k / 722k ≈ 3.4–4.4% of stream before Batch 1 dispatches. |
| Checking done during ingest | 0 s CPU | ≈60–66 s CPU (3 workers × ≈20–22 s) | 3 workers run concurrently for the remaining ≈21–23 s of ingest without stalling `commit`. |
| Post-EOF checking phase | ≈35 s wall (≈140–152 s CPU on 4 workers) | ≈20–22 s wall (remaining ≈80–88 s CPU on 4 workers) | 4 cores finish the remaining ≈55–58% of checking after EOF. |
| **Total Mathlib wall time** | **56.7–60.5 s** | **≈42–45 s (≈−13 to −16 s, −22% to −27%)** | `22–23 s ingest + 20–22 s post-EOF`; within ≈2 s of the 4-core CPU floor `(22 + 148) / 4 = 42.5 s`. |
| `instructions:u` | 637.3 G | ≈637–639 G (within ±0.3%; target ≤ +0.1%) | `checking_tables` across ≈14 batches adds ≈0.4 G (+0.06%); smaller streaming `store_budget` will be A/B-swept so instruction delta stays ≤ +0.1%. |
| Peak RSS | 6.2 GiB | ≤ 6.2 GiB (inferred ≈5.8–6.0 GiB) | Bounded `tail` (≤240 MiB typical, 384 MiB cap) + 48 MiB streaming store budget; final batch drops ingest tables first. |

## 8. Proof-shape questions for Fable and Astra

1. Does removing `pending`, `pending_batch`, `defer_submit`, `BATCH` auto-submit, and `impl Drop for Input` — keeping `InFlightBatch` strictly stack-local inside `flush` and `read_inner` — give the full S1 simplification for `Rep` and `RepFailed`?
2. For zero-CoW dense checking snapshots (§4.2), do you prefer updating `Environment::snapshot_for_checking` uniformly (replacing the 12 worker `env.decls().get(&n)` calls with `env.get(n).ok()` and omitting `self.decls` / non-spelling `name_map` when `is_local_only()` builds `dense_decls`), or keeping `snapshot_for_checking` untouched for `flush()` and adding a `read_inner`-only `snapshot_for_streaming`?
3. Are there any proof hazards we missed in running `commit_inner`'s `t.rewind_nodes` / `t.u.rewind` on `tail` while a streaming batch holds `TermsLease` inside `read_inner`?
