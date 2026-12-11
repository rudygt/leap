//! A module's compiles on its compiler worker ([`crate::build::compile_worker`]), which has an elaborator and a store
//! of its own. Once a compile of the module goes to the worker, every later one does, in order, so the worker's
//! compiler states are the ones the command thread's serial compiles would have made. A job carries the module's
//! additions since the last one; the worker returns the extension states its compile changed, transported between the
//! runtimes ([`BranchLeanGraph`]), with its records and messages.
//!
//! The command thread goes on without waiting. It commits a job, replacing each changed state with the job's, once it
//! is done at a command's start, at the module's end, before a discarded environment branch, and before it reads a
//! compiler state or any state some job changed. A commit stages all validation and state preparation before mutating
//! any live state, checks that each state it replaces is the one the job compiled from, and checks that the command
//! thread read none of them while the job was out.
#![forbid(unsafe_code)]
use super::{LeanRecord, Meta, MetaHost, env, lend::Lend, options, proof_graph::BranchLeanGraph};
use crate::core::Core;
use crate::elab::branch_result::{BranchModuleDelta, ModuleMark};
use crate::elab::{CompileErrors, CompileGroup, Elab};
use crate::meta::Meta as NativeMeta;
use crate::name::{Name, Names, Part};
use crate::syntax::Syntax;
use lean_rt::interp::{Rt, Trap};
use lean_rt::obj::Obj;
use rustc_hash::{FxHashMap, FxHashSet};
use std::collections::VecDeque;
use std::sync::mpsc::{Receiver, TryRecvError};
use std::time::Instant;

type R<T> = Result<T, crate::meta::Ex>;

/// A name as its components, which cross between stores.
#[derive(Clone)]
enum Component {
    Str(String),
    Num(u64),
}

fn wire(names: &Names, n: Name) -> Vec<Component> {
    names.parts(n).into_iter().map(|p| match p {
        Part::Str(s) => Component::Str(names.sym_str(s).into()),
        Part::Num(k) => Component::Num(k),
    }).collect()
}

fn unwire(names: &mut Names, w: &[Component]) -> Name {
    w.iter().fold(Name::ANON, |p, c| match c {
        Component::Str(s) => names.str(p, s),
        Component::Num(k) => names.num(p, *k),
    })
}

/// A scope operation transported across stores.
enum WireScopeOp {
    Push,
    Pop,
    Activate(Vec<Component>),
    DelimitsLocal(usize),
}

fn wire_scope_op(names: &Names, op: &env::ScopeOp) -> WireScopeOp {
    match op {
        env::ScopeOp::Push => WireScopeOp::Push,
        env::ScopeOp::Pop => WireScopeOp::Pop,
        env::ScopeOp::Activate(n) => WireScopeOp::Activate(wire(names, *n)),
        env::ScopeOp::DelimitsLocal(d) => WireScopeOp::DelimitsLocal(*d),
    }
}

fn unwire_scope_op(names: &mut Names, op: &WireScopeOp) -> env::ScopeOp {
    match op {
        WireScopeOp::Push => env::ScopeOp::Push,
        WireScopeOp::Pop => env::ScopeOp::Pop,
        WireScopeOp::Activate(w) => env::ScopeOp::Activate(unwire(names, w)),
        WireScopeOp::DelimitsLocal(d) => env::ScopeOp::DelimitsLocal(*d),
    }
}

/// A compile the command thread sends.
pub(crate) struct Job {
    /// The module's additions the worker does not have, as a whole module for the first job.
    delta: (bool, BranchModuleDelta),
    /// Incremental scope operations on the module since the previous job.
    scope_ops: Vec<WireScopeOp>,
    /// The command scope's options at this compile.
    options: options::BranchScopeOptions,
    groups: Vec<(Vec<Vec<Component>>, CompileErrors)>,
    inlines: Vec<(Vec<Component>, u8, bool)>,
    impls: Vec<(Vec<Component>, Vec<Component>)>,
}

/// A compile's effects, as the worker returns them.
pub(crate) struct Done {
    graph: BranchLeanGraph,
    /// The extensions whose live states the compile changed, by index; their states after it are the graph's first
    /// roots.
    changed: Vec<usize>,
    /// The records of the compile's command; their entries are the graph's remaining roots.
    records: Vec<String>,
    messages: Vec<String>,
    /// The worker's time for the job, installing the module's additions included.
    seconds: f64,
}

/// Persistent per-module worker transport memo: pins previously sent roots so their addresses cannot be reused
/// and avoids re-walking unchanged subgraphs on later jobs.
#[derive(Default)]
pub(crate) struct WorkerTransport {
    known_addrs: FxHashSet<usize>,
    pinned_roots: Vec<Obj>,
}

/// A worker: send it a job, receive the job's effects when it is done.
pub(crate) type Worker = Box<dyn FnMut(Job) -> Receiver<Result<Done, String>>>;

/// A job sent and not committed.
struct Pending {
    reply: Receiver<Result<Done, String>>,
    /// The live states it compiled from: the command thread's when it was sent, with the jobs' before it.
    from: env::ExtensionStates,
    /// The command thread's record revision and scope log length when the job was captured.
    from_rev: usize,
    from_scope_len: usize,
    /// The extensions the command thread read while the job was out.
    reads: FxHashSet<usize>,
    /// Serial record index in `e.module_records` where this job's records belong.
    record_slot: usize,
    has_inlines: bool,
    has_impls: bool,
    command: usize,
    row: usize,
}

/// A committed job's records and messages, which the command thread takes outside the runtime.
struct Taken {
    records: Vec<LeanRecord>,
    messages: Vec<String>,
    changed: Vec<usize>,
    from_rev: usize,
    record_slot: usize,
    command: usize,
}

/// A job's timing: its names; capture, wait and commit seconds; the worker's seconds; and from sending to commit.
#[derive(Default)]
struct Row {
    names: String,
    command: usize,
    capture: f64,
    wait: f64,
    commit: f64,
    worker: f64,
    sent: Option<Instant>,
    out: f64,
    records: usize,
    messages: usize,
}

/// The last worker-committed state for an extension, used to re-apply already-accepted prior-command
/// compile commits if term elaboration backtracks across a commit via `restore_environment`.
struct CommittedState {
    epoch: u64,
    prepared: env::PreparedLiveState,
    from_rev: usize,
    from_scope_len: usize,
}

#[derive(Default)]
struct Queue {
    worker: Option<Worker>,
    /// Whether a job went to the worker: every later compile goes there too.
    started: bool,
    /// The command thread compiled after the worker had, or a worker/commit error occurred: the rest of the module's
    /// compiles stay on the command thread.
    stopped: bool,
    /// Nesting depth inside `with_discarded_environment` (e.g. `example`): compiles run inline on the command thread
    /// and are discarded at exit, leaving the worker in sync.
    discarded_depth: usize,
    mark: ModuleMark,
    /// Latest `RECORDS` revision sent to the worker.
    record_rev_mark: usize,
    /// `RECORDS` entry IDs produced by the worker and applied on the command thread (never echoed back).
    worker_record_ids: FxHashSet<u64>,
    /// How many entries of `rt.host.exts.scope_log` have been sent to the worker.
    scope_mark: usize,
    /// The marks the command thread applied before the first job, which that job applies again.
    marks: (Vec<(Name, u8, bool)>, Vec<(Name, Name)>),
    pending: VecDeque<Pending>,
    taken: Vec<Taken>,
    /// Extensions whose read or write on the command thread waits for pending worker jobs (pre-seeded with Lean's
    /// LCNF/IR output extensions, plus any dynamically observed in `done.changed` other than `inline_ext`/`impl_ext`).
    read_wait: FxHashSet<usize>,
    /// `inlineAttrs` and `implementedByAttr` indices: only waited on when a pending job carries `inlines` / `impls`.
    inline_ext: Option<usize>,
    impl_ext: Option<usize>,
    /// Extensions that at least one committed worker job actually changed: checked for command-thread divergence.
    changed: FxHashSet<usize>,
    /// Diagnostic: per-extension wait count and wait seconds triggered by `on_read`.
    wait_by_ext: FxHashMap<usize, (usize, f64)>,
    /// The live states after the last commit.
    committed: Option<env::ExtensionStates>,
    /// Monotonic epoch incremented on each committed job.
    commit_epoch: u64,
    /// Latest committed state per extension index, for re-applying after `restore_environment`.
    committed_states: FxHashMap<usize, CommittedState>,
    /// Incremental replay memo: maps previously transported worker object addresses to their command-thread `Obj`s.
    replayed: FxHashMap<usize, Obj>,
    command: usize,
    rows: Vec<Row>,
    /// Records or messages taken after their command.
    late: usize,
    /// A commit is replacing states: its reads are its own.
    committing: bool,
}

thread_local! {
    static QUEUE: std::cell::RefCell<Queue> = std::cell::RefCell::new(Queue::default());
}

/// Give the module's compiles to `worker` (`None`: no worker).
pub(crate) fn set_worker(worker: Option<Worker>) {
    QUEUE.with(|q| *q.borrow_mut() = Queue { worker, ..Queue::default() });
}

/// Current monotonic compile-commit epoch, recorded by `EnvironmentCheckpoint`.
pub(super) fn commit_epoch() -> u64 {
    QUEUE.with(|q| q.borrow().commit_epoch)
}

/// Re-apply any prior-command compile states committed after `since_epoch` following a backtracking
/// `restore_environment` (never while inside a discarded environment branch).
pub(super) fn reinstall_committed_since<C: Core>(rt: &mut Rt<MetaHost<C>>, since_epoch: u64) {
    QUEUE.with(|q| {
        let q = q.borrow();
        if q.discarded_depth > 0 || q.commit_epoch == since_epoch {
            return;
        }
        for cs in q.committed_states.values() {
            if cs.epoch > since_epoch {
                env::publish_live_state(rt, &cs.prepared, cs.from_rev, cs.from_scope_len);
            }
        }
    });
}

/// RAII guard for `with_discarded_environment`.
pub(in crate::elab) struct DiscardedGuard {
    active: bool,
}

impl Drop for DiscardedGuard {
    fn drop(&mut self) {
        if self.active {
            QUEUE.with(|q| {
                let mut q = q.borrow_mut();
                q.discarded_depth = q.discarded_depth.saturating_sub(1);
            });
        }
    }
}

/// Before entering `with_discarded_environment` (e.g. `example`): flush pending worker jobs so the checkpoint
/// captures all prior commands' committed states, then mark the branch discarded so its compiles run inline and
/// leave the worker untouched.
pub(in crate::elab) fn enter_discarded_environment<C: Core>(e: &mut Elab<C>) -> R<DiscardedGuard> {
    let active = QUEUE.with(|q| {
        let q = q.borrow();
        q.worker.is_some() && !q.stopped
    });
    if !active {
        return Ok(DiscardedGuard { active: false });
    }
    let outer = QUEUE.with(|q| q.borrow().discarded_depth);
    if outer == 0
        && let Some(e) = (e as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>()
    {
        flush(e)?;
    }
    QUEUE.with(|q| q.borrow_mut().discarded_depth += 1);
    Ok(DiscardedGuard { active: true })
}

fn meta_err(Trap(t): Trap) -> crate::meta::Ex {
    crate::meta::Ex::error(format!("a compile on the module's worker: {t}"))
}

/// Compile `groups` on the module's worker when the module's compiles go there. Whether they went.
pub(super) fn on_worker<C: Core>(e: &mut Elab<C>, groups: &[CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)],
    recovering: bool) -> R<bool> {
    let (has_worker, started, stopped, discarded) = QUEUE.with(|q| {
        let q = q.borrow();
        (q.worker.is_some(), q.started, q.stopped, q.discarded_depth > 0)
    });
    if !has_worker || stopped || discarded {
        return Ok(false);
    }
    let Some(e) = (e as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>() else { return Ok(false) };
    // A compile the worker cannot take runs here, after the worker's, and the worker's states are no longer the
    // command thread's.
    if recovering || groups.iter().any(|g| g.realized_for.is_some()) {
        if started {
            flush(e)?;
            QUEUE.with(|q| q.borrow_mut().stopped = true);
        }
        return Ok(false);
    }
    // Before the first job, a batch of marks alone stays here; the first job applies them again.
    if groups.is_empty() && !started {
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            q.marks.0.extend_from_slice(inlines);
            q.marks.1.extend_from_slice(impls);
        });
        return Ok(false);
    }
    let t0 = Instant::now();
    let from_rev = super::record_revision();
    let (from, from_scope_len, scope_ops, options, seed_changed) = {
        let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        let need_seed = QUEUE.with(|q| q.borrow().read_wait.is_empty());
        let seed_changed = if need_seed {
            Some(env::compiler_extension_indices(&mut meta.rt).map_err(meta_err)?)
        } else {
            None
        };
        let from = env::live_states(&meta.rt);
        let scope_mark = QUEUE.with(|q| q.borrow().scope_mark);
        let full_scope = env::scope_log(&meta.rt);
        let from_scope_len = full_scope.len();
        let names = &meta.rt.elab().m.st_ref().names;
        let scope_ops: Vec<WireScopeOp> = full_scope.get(scope_mark..).unwrap_or_default().iter()
            .map(|op| wire_scope_op(names, op)).collect();
        let options = options::BranchScopeOptions::capture(&mut meta.rt).map_err(meta_err)?;
        (from, from_scope_len, scope_ops, options, seed_changed)
    };
    if let Some((indices, inline_ext, impl_ext)) = seed_changed {
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            q.read_wait.extend(indices);
            q.inline_ext = inline_ext;
            q.impl_ext = impl_ext;
        });
    }
    // The command thread changed a state a job had changed, with no job out: it compiled on its own.
    let diverged = QUEUE.with(|q| {
        let q = q.borrow();
        q.pending.is_empty() && q.committed.as_ref().is_some_and(|c| q.changed.iter().any(|i| c.get(i) != from.get(i)))
    });
    if diverged {
        eprintln!("COMPILE_JOB module={} stopped: the command thread changed the compiler's states", e.m.st_ref().names.display(e.module));
        QUEUE.with(|q| q.borrow_mut().stopped = true);
        return Ok(false);
    }
    let (mut all_inlines, mut all_impls) = QUEUE.with(|q| std::mem::take(&mut q.borrow_mut().marks));
    all_inlines.extend_from_slice(inlines);
    all_impls.extend_from_slice(impls);
    let mod_name = e.m.st_ref().names.display(e.module).to_string();
    let (first, delta) = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        let first = !q.started;
        q.started = true;
        q.scope_mark = from_scope_len;
        let prev_rev = if first { 0 } else { q.record_rev_mark };
        let logged = super::records_after(&mod_name, prev_rev);
        let mut records = Vec::with_capacity(logged.len());
        let mut next_rev = prev_rev;
        for l in logged {
            next_rev = next_rev.max(l.id as usize);
            if !q.worker_record_ids.contains(&l.id) {
                records.push((l.layer, l.record.clone()));
            }
        }
        q.record_rev_mark = next_rev;
        let delta = BranchModuleDelta::for_compile(e, first, &mut q.mark, &records);
        (first, delta)
    });
    let names = &e.m.st_ref().names;
    let job = Job {
        delta: (first, delta),
        scope_ops,
        options,
        groups: groups.iter().map(|g| (g.names.iter().map(|&n| wire(names, n)).collect(), g.errors)).collect(),
        inlines: all_inlines.iter().map(|&(n, k, attr)| (wire(names, n), k, attr)).collect(),
        impls: all_impls.iter().map(|&(n, i)| (wire(names, n), wire(names, i))).collect(),
    };
    let has_inlines = !all_inlines.is_empty();
    let has_impls = !all_impls.is_empty();
    let label: Vec<String> = groups.iter().flat_map(|g| g.names.iter().map(|&n| names.display(n))).collect();
    let record_slot = ModuleMark::record_slot(e);
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        let reply = (q.worker.as_mut().expect("the module's compiler worker"))(job);
        let command = q.command;
        let row = q.rows.len();
        q.rows.push(Row { names: label.join(","), command, capture: t0.elapsed().as_secs_f64(), sent: Some(Instant::now()), ..Row::default() });
        q.pending.push_back(Pending { reply, from, from_rev, from_scope_len, reads: FxHashSet::default(), record_slot, has_inlines, has_impls, command, row });
    });
    Ok(true)
}

/// Whether reading extension `index`'s state waits for the jobs out: it is a compiler extension or some job changed it.
/// A read that does not is noted for their commits' check.
pub(in crate::elab::lean_meta) fn reading(index: usize) -> bool {
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        if q.pending.is_empty() || q.committing {
            return false;
        }
        if q.read_wait.contains(&index)
            || (q.inline_ext == Some(index) && q.pending.iter().any(|p| p.has_inlines))
            || (q.impl_ext == Some(index) && q.pending.iter().any(|p| p.has_impls))
        {
            return true;
        }
        for p in q.pending.iter_mut() {
            p.reads.insert(index);
        }
        false
    })
}

/// Before the command thread reads or sets extension `index`'s state: commit the jobs out if the read waits for them
/// ([`reading`]).
pub(in crate::elab::lean_meta) fn on_read<C: Core>(rt: &mut Rt<MetaHost<C>>, index: usize) -> lean_rt::interp::R<()> {
    if reading(index) {
        let t0 = Instant::now();
        let r = commit_states(rt, true);
        let dt = t0.elapsed().as_secs_f64();
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            let entry = q.wait_by_ext.entry(index).or_insert((0, 0.0));
            entry.0 += 1;
            entry.1 += dt;
        });
        r
    } else {
        Ok(())
    }
}

/// Stop the queue and drop any remaining pending jobs after a fatal worker or commit failure so subsequent commands
/// do not re-read a dead channel.
fn abort_queue() {
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.stopped = true;
        q.pending.clear();
    });
}

/// Commit the jobs out, in order, inside the running runtime: all of them, waiting for each (`wait`), or those done.
/// Their records and messages wait for [`take`].
fn commit_states<C: Core>(rt: &mut Rt<MetaHost<C>>, wait: bool) -> lean_rt::interp::R<()> {
    loop {
        let waited = Instant::now();
        let received = QUEUE.with(|q| {
            let q = q.borrow();
            let Some(p) = q.pending.front() else { return None };
            Some(if wait { p.reply.recv().map_err(|_| TryRecvError::Disconnected) } else { p.reply.try_recv() })
        });
        let (p, done) = match received {
            None | Some(Err(TryRecvError::Empty)) => return Ok(()),
            Some(Err(TryRecvError::Disconnected)) => {
                abort_queue();
                return Err(Trap("the compiler worker stopped".into()));
            }
            Some(Ok(res)) => {
                let p = QUEUE.with(|q| q.borrow_mut().pending.pop_front().expect("the job received"));
                match res {
                    Ok(done) => (p, done),
                    Err(e) => {
                        abort_queue();
                        return Err(Trap(e));
                    }
                }
            }
        };
        let wait_seconds = waited.elapsed().as_secs_f64();
        let t = Instant::now();
        let (records, messages) = (done.records.len(), done.messages.len());
        let worker = done.seconds;
        QUEUE.with(|q| q.borrow_mut().committing = true);
        let taken = commit(rt, done, &p);
        QUEUE.with(|q| q.borrow_mut().committing = false);
        let taken = match taken {
            Ok(taken) => taken,
            Err(e) => {
                abort_queue();
                return Err(e);
            }
        };
        let commit_seconds = t.elapsed().as_secs_f64();
        let live = env::live_states(rt);
        QUEUE.with(|q| {
            let mut q = q.borrow_mut();
            q.taken.push(taken);
            let row = &mut q.rows[p.row];
            row.wait = wait_seconds;
            row.commit = commit_seconds;
            row.worker = worker;
            row.out = row.sent.map_or(0.0, |s| s.elapsed().as_secs_f64());
            row.records = records;
            row.messages = messages;
            q.committed = Some(live);
        });
    }
}

/// Replace each state job `p` changed with the job's, having checked that the command thread's is still the one the
/// job compiled from and that the command thread did not read it while the job was out; all records and state
/// preparations are staged and validated before any live state is replaced (atomic commit / rollback on failure).
/// Later jobs out compiled from the replacements.
fn commit<C: Core>(rt: &mut Rt<MetaHost<C>>, done: Done, p: &Pending) -> lean_rt::interp::R<Taken> {
    let live = env::live_states(rt);
    for &i in &done.changed {
        if live.get(&i) != p.from.get(&i) {
            return Err(Trap(format!("extension {i}'s state changed on the command thread while a worker compiled from it")));
        }
        if p.reads.contains(&i) {
            return Err(Trap(format!("the command thread read extension {i}'s state while a worker's compile changed it")));
        }
    }
    let (objs, new_memo) = QUEUE.with(|q| {
        let q = q.borrow();
        done.graph.replay_incremental(rt, &Default::default(), &q.replayed)
    });
    let (states, entries) = objs.split_at(done.changed.len());
    let mut records = Vec::with_capacity(done.records.len());
    for (record, entries) in done.records.into_iter().zip(entries) {
        crate::record::Record::from_json(&mut rt.elab().m.st().names, &crate::json::J::parse(&record))
            .map_err(|e| Trap(format!("a worker's record {record}: {e}")))?;
        records.push(LeanRecord { record, entries: entries.clone().downcast().map_err(Trap)? });
    }
    // Stage all fallible state preparations before publishing any state.
    let mut prepared = Vec::with_capacity(done.changed.len());
    for (&i, state) in done.changed.iter().zip(states) {
        let state: env::State = state.clone().into();
        prepared.push(env::prepare_live_state(rt, i, state)?);
    }
    // Publish infallibly.
    QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.replayed.extend(new_memo);
        q.commit_epoch += 1;
        let epoch = q.commit_epoch;
        for prep in prepared {
            let i = prep.index;
            let state = prep.state.clone();
            env::publish_live_state(rt, &prep, p.from_rev, p.from_scope_len);
            if q.inline_ext != Some(i) && q.impl_ext != Some(i) {
                q.read_wait.insert(i);
            }
            q.changed.insert(i);
            for later in q.pending.iter_mut() {
                later.from.insert(i, state.clone());
            }
            q.committed_states.insert(i, CommittedState {
                epoch,
                prepared: prep,
                from_rev: p.from_rev,
                from_scope_len: p.from_scope_len,
            });
        }
    });
    Ok(Taken { records, messages: done.messages, changed: done.changed, from_rev: p.from_rev, record_slot: p.record_slot, command: p.command })
}

/// At command `k`'s start: commit the jobs done and take their records and messages.
pub(crate) fn at_command(e: &mut Elab<NativeMeta>, k: usize) -> R<()> {
    let pending = QUEUE.with(|q| {
        let mut q = q.borrow_mut();
        q.command = k;
        !q.pending.is_empty()
    });
    if pending {
        let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        commit_states(&mut meta.rt, false).map_err(meta_err)?;
    }
    take(e)
}

/// Commit every job out, waiting for each, and take their records and messages.
pub(crate) fn flush(e: &mut Elab<NativeMeta>) -> R<()> {
    if QUEUE.with(|q| !q.borrow().pending.is_empty()) {
        let mut meta = Meta::enter(e).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        commit_states(&mut meta.rt, true).map_err(meta_err)?;
    }
    take(e)
}

/// Take the committed jobs' records and messages, in their order.
fn take(e: &mut Elab<NativeMeta>) -> R<()> {
    let (mut taken, command) = QUEUE.with(|q| { let mut q = q.borrow_mut(); (std::mem::take(&mut q.taken), q.command) });
    let mut i = 0;
    while i < taken.len() {
        let t = &mut taken[i];
        let records = std::mem::take(&mut t.records);
        let messages = std::mem::take(&mut t.messages);
        let changed = std::mem::take(&mut t.changed);
        let from_rev = t.from_rev;
        let record_slot = t.record_slot;
        let t_cmd = t.command;
        if t_cmd != command && !(records.is_empty() && messages.is_empty()) {
            QUEUE.with(|q| q.borrow_mut().late += 1);
        }
        let splice_slot = (t_cmd != command || e.effects.entries.visible_tagged().next().is_none()).then_some(record_slot);
        let (spliced, logged_ids) = e.take_records_at(records, splice_slot, Some(from_rev))?;
        let max_logged = logged_ids.iter().copied().max().map(|id| id as usize);
        if !logged_ids.is_empty() {
            QUEUE.with(|q| q.borrow_mut().worker_record_ids.extend(logged_ids));
        }
        if spliced > 0 {
            QUEUE.with(|q| {
                let mut q = q.borrow_mut();
                q.mark.note_worker_records(record_slot, spliced);
                for p in q.pending.iter_mut() {
                    if p.record_slot >= record_slot {
                        p.record_slot += spliced;
                    }
                }
            });
            for later in &mut taken[i + 1..] {
                if later.record_slot >= record_slot {
                    later.record_slot += spliced;
                }
            }
        }
        if let Some(new_rev) = max_logged {
            if let Some(mut meta) = Meta::enter(e) {
                for &ext in &changed {
                    env::advance_applied_if_at(&mut meta.rt, ext, from_rev, new_rev);
                }
            }
        }
        for line in messages {
            e.module_messages.push(line);
        }
        i += 1;
    }
    Ok(())
}

/// The module's jobs, one line each, and a summary line.
pub(crate) fn report() -> Vec<String> {
    QUEUE.with(|q| {
        let q = q.borrow();
        let mut lines: Vec<String> = q.rows.iter().map(|r| format!(
            "cmd={} names={} capture={:.4} wait={:.4} commit={:.4} worker={:.4} out={:.4} records={} messages={}",
            r.command, r.names, r.capture, r.wait, r.commit, r.worker, r.out, r.records, r.messages)).collect();
        let sum = |f: fn(&Row) -> f64| q.rows.iter().map(f).sum::<f64>();
        let mut waits: Vec<_> = q.wait_by_ext.iter().map(|(&i, &(n, s))| (s, i, n)).collect();
        waits.sort_by(|a, b| b.0.total_cmp(&a.0));
        let waits_s: Vec<String> = waits.into_iter().take(6).map(|(s, i, n)| format!("{i}:{n}x/{s:.3}s")).collect();
        lines.push(format!("jobs={} capture={:.3} wait={:.3} commit={:.3} worker={:.3} late={} stopped={} waits=[{}] changed={:?}",
            q.rows.len(), sum(|r| r.capture), sum(|r| r.wait), sum(|r| r.commit), sum(|r| r.worker), q.late, q.stopped,
            waits_s.join(","), { let mut c: Vec<_> = q.changed.iter().copied().collect(); c.sort(); c }));
        lines
    })
}

impl Elab<NativeMeta> {
    /// Run `job` on this worker's elaborator: install the module's additions it carries, compile, and take the
    /// extension states the compile changed, the records of its command and its messages.
    pub(crate) fn run_compile_job(&mut self, job: Job, transport: &mut WorkerTransport) -> Result<Done, String> {
        let t0 = Instant::now();
        match job.delta {
            (true, delta) => delta.install_module(self)?,
            (false, delta) => delta.install_more(self)?,
        }
        if !job.scope_ops.is_empty() {
            let ops: Vec<env::ScopeOp> = job.scope_ops.iter().map(|op| unwire_scope_op(&mut self.m.st.names, op)).collect();
            let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
            for op in ops {
                env::scope_op(&mut meta.rt, op);
            }
        }
        let st = &mut self.m.st;
        let groups: Vec<CompileGroup> = job.groups.iter().map(|(names, errors)| CompileGroup {
            names: names.iter().map(|n| unwire(&mut st.names, n)).collect(),
            errors: *errors,
            reference: Syntax::missing(),
            realized_for: None,
        }).collect();
        let inlines: Vec<(Name, u8, bool)> = job.inlines.iter().map(|(n, k, attr)| (unwire(&mut st.names, n), *k, *attr)).collect();
        let impls: Vec<(Name, Name)> = job.impls.iter().map(|(n, i)| (unwire(&mut st.names, n), unwire(&mut st.names, i))).collect();
        let before = {
            let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
            env::caught_up_states(&mut meta.rt).map_err(|Trap(t)| t)?
        };
        let (scope_options, saved_options) = job.options.install();
        let prev_options = std::mem::replace(&mut self.scope.options, scope_options);
        let (records, carried) = saved_options.with(|| {
            env::carried_during(|| self.with_exporting(false, |me| me.lean_meta_compile_records(&groups, &inlines, &impls, false)))
        });
        self.scope.options = prev_options;
        let records = records.map_err(|e| format!("{e:?}"))?;
        let errors = self.command_logged_errors();
        let messages = self.take_module_messages();
        if !errors.is_empty() {
            return Err(format!("the compile logged errors: {}", errors.join("; ")));
        }
        let mut texts = Vec::with_capacity(records.len());
        let mut record_roots: Vec<Obj> = Vec::with_capacity(records.len());
        for r in &records {
            record_roots.push(r.entries.clone().erase());
            texts.push(r.record.clone());
        }
        if !records.is_empty() {
            self.take_records(records).map_err(|e| format!("{e:?}"))?;
        }
        let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
        let rt = &mut meta.rt;
        let after = env::caught_up_states(rt).map_err(|Trap(t)| t)?;
        if let Some(i) = before.keys().find(|i| !after.contains_key(i)) {
            return Err(format!("the compile removed extension {i}'s state"));
        }
        let mut changed = Vec::new();
        let mut roots: Vec<Obj> = Vec::new();
        // The states Lean code changed; the others the host built or cached as it read them.
        for (&i, s1) in after.iter() {
            if carried.contains(&i) && before.get(&i) != Some(s1) {
                changed.push(i);
                roots.push(s1.ref_handle().to_owned());
            }
        }
        roots.extend(record_roots);
        // A closure of a function this runtime added means nothing in the command thread's.
        let local: FxHashSet<u32> = (rt.imported_function_count() as u32..rt.fns.len() as u32).collect();
        let refs: Vec<_> = roots.iter().map(Obj::borrow).collect();
        let graph = match BranchLeanGraph::capture_incremental(rt, &refs, &local, &mut transport.known_addrs) {
            Ok(graph) => graph,
            Err(e) => {
                let names = env::extension_names(rt).map_err(|Trap(t)| t)?;
                let mut refused = Vec::new();
                for (k, r) in refs.iter().enumerate() {
                    if let Err(why) = BranchLeanGraph::capture(rt, std::slice::from_ref(r), &local) {
                        let what = changed.get(k).map_or_else(|| format!("record {}", k - changed.len()),
                            |i| format!("extension {i} {}", names.get(i).map_or("?", String::as_str)));
                        refused.push(format!("{what}: {why}"));
                    }
                }
                return Err(format!("{e} ({})", refused.join("; ")));
            }
        };
        drop(refs);
        transport.pinned_roots.extend(roots);
        Ok(Done { graph, changed, records: texts, messages, seconds: t0.elapsed().as_secs_f64() })
    }
}
