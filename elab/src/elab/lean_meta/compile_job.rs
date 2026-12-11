//! A compile job on a module's compiler worker ([`crate::build::compile_worker`]), which has an elaborator and a store
//! of its own. The command thread sends the job, with the module up to it when the worker has none of it yet; the
//! worker compiles as the command thread would; its effects come back as the Lean objects of the extension states the
//! compile changed, before and after, transported between the runtimes ([`BranchLeanGraph`]), and the command thread
//! replays each change onto its own state with the extension's `replay?`, as `realizeConst` replays a realization's.
use super::{LeanRecord, Meta, env, proof_graph::BranchLeanGraph};
use crate::core::Core;
use crate::elab::branch_result::BranchModuleDelta;
use crate::elab::{CompileErrors, CompileGroup, Elab};
use crate::meta::Meta as NativeMeta;
use crate::name::{Name, Names, Part};
use crate::syntax::Syntax;
use lean_rt::interp::Trap;
use lean_rt::obj::Obj;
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

/// A compile the command thread sends.
pub(crate) struct Job {
    delta: Option<BranchModuleDelta>,
    groups: Vec<(Vec<Vec<Component>>, CompileErrors)>,
    inlines: Vec<(Vec<Component>, u8, bool)>,
    impls: Vec<(Vec<Component>, Vec<Component>)>,
}

/// A compile's effects, as the worker returns them.
pub(crate) struct Done {
    graph: BranchLeanGraph,
    /// The extensions whose states the compile changed, by index: each extension and its states before and after are
    /// the graph's first roots, in threes.
    changed: Vec<usize>,
    /// The records of the compile's command; their entries are the graph's remaining roots.
    records: Vec<String>,
    messages: Vec<String>,
    /// The worker's time for the job, installing the module included.
    pub(crate) seconds: f64,
}

type Worker = Box<dyn FnMut(Job) -> Result<Done, String>>;

thread_local! {
    /// The module's compiler worker, while it takes jobs.
    static WORKER: std::cell::RefCell<Option<Worker>> = const { std::cell::RefCell::new(None) };
    /// Whether the worker has the module up to its last job.
    static SENT: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// The marks the command thread applied before the worker's first job, which that job applies again.
    static MARKS: std::cell::RefCell<(Vec<(Name, u8, bool)>, Vec<(Name, Name)>)> = const { std::cell::RefCell::new((Vec::new(), Vec::new())) };
}

/// Give the module's compiles to `worker` (`None`: no worker).
pub(crate) fn set_worker(worker: Option<Worker>) {
    WORKER.with(|w| *w.borrow_mut() = worker);
    SENT.with(|s| s.set(false));
    MARKS.with(|m| *m.borrow_mut() = Default::default());
}

/// Compile `groups` on the module's worker when it has one and this compile is its first: the worker has the module's
/// exact prefix only then. Whether the worker compiled them.
pub(super) fn on_worker<C: Core>(e: &mut Elab<C>, groups: &[CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)],
    recovering: bool) -> R<bool> {
    if recovering || groups.iter().any(|g| g.realized_for.is_some()) || SENT.with(|s| s.get())
        || !WORKER.with(|w| w.borrow().is_some()) {
        return Ok(false);
    }
    let Some(e) = (e as &mut dyn std::any::Any).downcast_mut::<Elab<NativeMeta>>() else { return Ok(false) };
    // A batch of marks alone stays on the command thread; the first job applies them again.
    if groups.is_empty() {
        MARKS.with(|m| {
            let mut m = m.borrow_mut();
            m.0.extend_from_slice(inlines);
            m.1.extend_from_slice(impls);
        });
        return Ok(false);
    }
    let (mut all_inlines, mut all_impls) = MARKS.with(|m| std::mem::take(&mut *m.borrow_mut()));
    all_inlines.extend_from_slice(inlines);
    all_impls.extend_from_slice(impls);
    let t0 = Instant::now();
    let job = e.compile_job(groups, &all_inlines, &all_impls);
    let captured = t0.elapsed().as_secs_f64();
    SENT.with(|s| s.set(true));
    let t1 = Instant::now();
    let done = WORKER.with(|w| (w.borrow_mut().as_mut().expect("the module's compiler worker"))(job))
        .map_err(|m| crate::meta::Ex::error(format!("compile on the worker: {m}")))?;
    let waited = t1.elapsed().as_secs_f64();
    let t2 = Instant::now();
    let worker_seconds = done.seconds;
    e.commit_compile_job(done)?;
    let committed = t2.elapsed().as_secs_f64();
    let names: Vec<String> = groups.iter().flat_map(|g| g.names.iter().map(|&n| e.m.st_ref().names.display(n))).collect();
    eprintln!("COMPILE_JOB module={} names={} capture={captured:.3}s wait={waited:.3}s worker={worker_seconds:.3}s commit={committed:.3}s",
        e.m.st_ref().names.display(e.module), names.join(","));
    Ok(true)
}

impl Elab<NativeMeta> {
    /// The job compiling `groups` with the marks `inlines` and `impls`, with the module up to here.
    fn compile_job(&self, groups: &[CompileGroup], inlines: &[(Name, u8, bool)], impls: &[(Name, Name)]) -> Job {
        let names = &self.m.st_ref().names;
        Job {
            delta: Some(BranchModuleDelta::at_signature(self)),
            groups: groups.iter().map(|g| (g.names.iter().map(|&n| wire(names, n)).collect(), g.errors)).collect(),
            inlines: inlines.iter().map(|&(n, k, attr)| (wire(names, n), k, attr)).collect(),
            impls: impls.iter().map(|&(n, i)| (wire(names, n), wire(names, i))).collect(),
        }
    }

    /// Run `job` on this worker's elaborator: install the module it carries, compile, and take the extension states
    /// the compile changed, the records of its command and its messages.
    pub(crate) fn run_compile_job(&mut self, job: Job) -> Result<Done, String> {
        let t0 = Instant::now();
        if let Some(delta) = job.delta {
            delta.install_module(self)?;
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
            let meta = Meta::enter(self).ok_or("the worker's meta layer")?;
            env::live_states(&meta.rt)
        };
        let records = self.with_exporting(false, |me| me.lean_meta_compile_records(&groups, &inlines, &impls, false))
            .map_err(|e| format!("{e:?}"))?;
        drop(self.command_logged_errors());
        let messages = self.take_module_messages();
        let mut meta = Meta::enter(self).ok_or("the worker's meta layer")?;
        let rt = &mut meta.rt;
        let after = env::live_states(rt);
        let mut changed = Vec::new();
        let mut roots: Vec<Obj> = Vec::new();
        for (&i, s1) in after.iter() {
            if before.get(&i).is_some_and(|s0| s0 == s1) {
                continue;
            }
            let Some((ext, declared)) = env::modified_extension(rt, i).map_err(|Trap(t)| t)? else {
                return Err(format!("the compile changed extension {i}'s state without modifying it"));
            };
            if !declared.is_empty() {
                eprintln!("COMPILE_JOB extension {i} changed without modifyStateImpl: {declared}");
            }
            if ext.borrow().field(3).is_scalar() {
                return Err(format!("the compile changed extension {i}, which has no replay?"));
            }
            let s0 = env::current_state(rt, ext.borrow(), &before).map_err(|Trap(t)| t)?;
            changed.push(i);
            roots.push(ext);
            roots.push(s0.ref_handle().to_owned());
            roots.push(s1.ref_handle().to_owned());
        }
        let mut texts = Vec::with_capacity(records.len());
        for r in records {
            roots.push(r.entries.erase());
            texts.push(r.record);
        }
        let refs: Vec<_> = roots.iter().map(Obj::borrow).collect();
        let graph = BranchLeanGraph::capture(rt, &refs, &Default::default())?;
        Ok(Done { graph, changed, records: texts, messages, seconds: t0.elapsed().as_secs_f64() })
    }

    /// Take up a worker's compile: replay each changed extension's change onto this runtime's state, then the compile's
    /// records and messages, as if this runtime had compiled.
    fn commit_compile_job(&mut self, done: Done) -> R<()> {
        let err = |Trap(t): Trap| crate::meta::Ex::error(format!("committing a worker's compile: {t}"));
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("a compile without the meta layer"))?;
        let rt = &mut meta.rt;
        let objs = done.graph.replay(rt, &Default::default());
        let live = env::live_states(rt);
        for (k, &i) in done.changed.iter().enumerate() {
            let (ext, s0, s1) = (&objs[3 * k], &objs[3 * k + 1], &objs[3 * k + 2]);
            let replay = ext.borrow().field(3).field(0).to_owned();
            let current = env::current_state(rt, ext.borrow(), &live).map_err(err)?;
            let new = rt.apply_objs(replay, [s0.clone(), s1.clone(), Obj::scalar(0), current.ref_handle().to_owned()])
                .map_err(err)?;
            env::install_live_state(rt, i, new.into()).map_err(err)?;
        }
        let first_entry = 3 * done.changed.len();
        let mut records = Vec::with_capacity(done.records.len());
        for (record, entries) in done.records.into_iter().zip(&objs[first_entry..]) {
            records.push(LeanRecord { record, entries: entries.clone().downcast().map_err(|t| err(Trap(t)))? });
        }
        drop(meta);
        self.take_records(records)?;
        for line in done.messages {
            self.module_messages.push(line);
        }
        Ok(())
    }
}
