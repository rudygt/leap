//! One thread-owned elaborator for declaration bodies in a module.
#![forbid(unsafe_code)]
use super::Elab;
use super::lean_meta::ProofRuntime;
use crate::meta::Meta;
use std::sync::mpsc::{Receiver, Sender, channel};
use std::thread::{Builder, JoinHandle};

#[derive(Default)]
pub(super) struct WorkerCursor {
    pub step: usize,
    pub fn_ids: rustc_hash::FxHashMap<u32, u32>,
    pub remapped_nodes: rustc_hash::FxHashMap<u32, lean_rt::obj::Obj>,
    pub info_verifier: Option<lean_rt::containers::SendVerifier>,
    pub info_pure_cache: crate::elab::lean_meta::PureNodeCache,
}

type Job = Box<dyn FnOnce(&mut Elab<Meta>, &mut WorkerCursor) + Send>;

pub(super) struct ProofWorker {
    jobs: Option<Sender<Job>>,
    thread: Option<JoinHandle<()>>,
}

impl ProofWorker {
    pub(super) fn start<D: 'static>(
        bootstrap: impl FnOnce() -> Result<(Elab<Meta>, D), String> + Send + 'static,
    ) -> Result<Self, String> {
        let (jobs, requests) = channel::<Job>();
        let (ready, started) = channel();
        let thread = Builder::new()
            .name("Lean proof".into())
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(move || {
                let (elab, lifetime) = match bootstrap() {
                    Ok(started) => {
                        let _ = ready.send(Ok(()));
                        started
                    }
                    Err(error) => {
                        let _ = ready.send(Err(error));
                        return;
                    }
                };
                let _lifetime = lifetime;
                let mut elab = elab;
                let mut cursor = WorkerCursor::default();
                for job in requests {
                    job(&mut elab, &mut cursor);
                    elab.reset();
                }
            })
            .map_err(|error| format!("starting a proof worker: {error}"))?;
        started
            .recv()
            .map_err(|_| "the proof worker stopped during startup".to_string())??;
        Ok(Self {
            jobs: Some(jobs),
            thread: Some(thread),
        })
    }

    pub(super) fn start_native(
        runtime: ProofRuntime,
        bootstrap: impl FnOnce() -> Elab<Meta> + Send + 'static,
    ) -> Result<Self, String> {
        Self::start(move || {
            let lifetime = runtime.install()?;
            Ok((bootstrap(), lifetime))
        })
    }

    pub(super) fn submit<T: Send + 'static>(
        &self,
        work: impl FnOnce(&mut Elab<Meta>) -> T + Send + 'static,
    ) -> Result<Receiver<T>, String> {
        self.submit_stateful(move |elab, _| work(elab))
    }

    pub(super) fn submit_stateful<T: Send + 'static>(
        &self,
        work: impl FnOnce(&mut Elab<Meta>, &mut WorkerCursor) -> T + Send + 'static,
    ) -> Result<Receiver<T>, String> {
        let (result, reply) = channel();
        self.jobs
            .as_ref()
            .expect("a live proof worker")
            .send(Box::new(move |elab, cursor| {
                let _ = result.send(work(elab, cursor));
            }))
            .map_err(|_| "the proof worker stopped".to_string())?;
        Ok(reply)
    }
}

impl Drop for ProofWorker {
    fn drop(&mut self) {
        drop(self.jobs.take());
        if let Some(thread) = self.thread.take() {
            let _ = thread.join();
        }
    }
}


use std::collections::VecDeque;
use std::sync::{Arc, Condvar, Mutex};

struct PoolQueue {
    jobs: VecDeque<Job>,
    closed: bool,
    startup_error: Option<String>,
}

/// Multi-worker pool for intra-module proof bodies and stateless frontend linters.
/// Workers share a single work-stealing queue and initialize lazily off the main thread.
pub(super) struct ProofPool {
    queue: Arc<(Mutex<PoolQueue>, Condvar)>,
    max_workers: usize,
    threads: Vec<JoinHandle<Result<(lean_rt::prims::io::Observed, bool), String>>>,
    worker_steps: Vec<Arc<std::sync::atomic::AtomicUsize>>,
}

impl ProofPool {
    pub(super) fn new(max_workers: usize) -> Self {
        Self {
            queue: Arc::new((Mutex::new(PoolQueue { jobs: VecDeque::new(), closed: false, startup_error: None }), Condvar::new())),
            max_workers: max_workers.max(1),
            threads: Vec::new(),
            worker_steps: Vec::new(),
        }
    }

    pub(super) fn needs_worker(&self, in_flight: usize) -> bool {
        if self.threads.len() >= self.max_workers {
            return false;
        }
        self.threads.is_empty() || in_flight > self.threads.len()
    }

    pub(super) fn spawn_worker<D: 'static>(
        &mut self,
        bootstrap: impl FnOnce() -> Result<(Elab<Meta>, D), String> + Send + 'static,
    ) -> Result<(), String> {
        let queue = Arc::clone(&self.queue);
        let idx = self.threads.len();
        let step_progress = Arc::new(std::sync::atomic::AtomicUsize::new(0));
        let worker_step = Arc::clone(&step_progress);
        let handle = Builder::new()
            .name(format!("Lean proof-{idx}"))
            .stack_size(crate::stack::STACK_BYTES)
            .spawn(move || {
                let (mut elab, _lifetime) = match bootstrap() {
                    Ok(started) => started,
                    Err(error) => {
                        // Drop outstanding senders so a caller waiting for the first
                        // job is released even if no worker could enter the module.
                        let (lock, cv) = &*queue;
                        let mut q = lock.lock().expect("proof pool lock");
                        q.startup_error = Some(error.clone());
                        q.closed = true;
                        q.jobs.clear();
                        cv.notify_all();
                        return Err(error);
                    }
                };
                super::lean_meta::record_file_reads(&mut elab);
                let mut cursor = WorkerCursor::default();
                let (lock, cv) = &*queue;
                loop {
                    let job = {
                        let mut q = lock.lock().expect("proof pool lock");
                        loop {
                            if let Some(job) = q.jobs.pop_front() {
                                break Some(job);
                            }
                            if q.closed {
                                break None;
                            }
                            q = cv.wait(q).expect("proof pool condvar");
                        }
                    };
                    let Some(job) = job else { break };
                    job(&mut elab, &mut cursor);
                    worker_step.store(cursor.step, std::sync::atomic::Ordering::Release);
                    if cursor.info_pure_cache.len_roots() > 1024 {
                        cursor.info_pure_cache.clear();
                    }
                    let large_scratch = elab.m.st.ex.local_len() >= (1 << 15);
                    elab.reset();
                    crate::elab::lean_meta::trim_worker_caches(&mut elab);
                    let released_objects = lean_rt::obj::reclaim_unused_small_objects_now() != 0;
                    if large_scratch {
                        elab.m.st.ex.release_unused_pages();
                    }
                    if large_scratch || released_objects {
                        crate::elab::return_freed_memory();
                    }
                }
                super::lean_meta::with_proof_runtime(&mut elab, |rt| {
                    rt.io.take_observed().map(|o| (o, rt.file_name_observed()))
                }).flatten().ok_or_else(|| "missing proof runtime observations".to_string())
            })
            .map_err(|e| format!("spawning proof pool worker: {e}"))?;
        self.threads.push(handle);
        self.worker_steps.push(step_progress);
        Ok(())
    }

    pub(super) fn submit_stateful<T: Send + 'static>(
        &mut self,
        work: impl FnOnce(&mut Elab<Meta>, &mut WorkerCursor) -> T + Send + 'static,
    ) -> Result<Receiver<T>, String> {
        let (result, reply) = channel();
        let (lock, cv) = &*self.queue;
        let mut q = lock.lock().expect("proof pool lock");
        if let Some(error) = &q.startup_error {
            return Err(error.clone());
        }
        q.jobs.push_back(Box::new(move |elab, cursor| {
            let _ = result.send(work(elab, cursor));
        }));
        cv.notify_one();
        Ok(reply)
    }

    pub(super) fn worker_count(&self) -> usize {
        self.threads.len()
    }

    pub(super) fn min_worker_step(&self) -> Option<usize> {
        if self.threads.len() < self.max_workers || self.worker_steps.is_empty() {
            return None;
        }
        self.worker_steps.iter().map(|s| s.load(std::sync::atomic::Ordering::Acquire)).min()
    }
}

impl ProofPool {
    /// File reads and source path observations affect the cached module even
    /// when they only happened in a proof body or a linter.
    pub(super) fn finish(mut self, e: &mut Elab<Meta>) -> Result<(), String> {
        self.close();
        while let Some(thread) = self.threads.pop() {
            let (reads, path) = thread.join().map_err(|_| "proof worker panicked")??;
            super::lean_meta::with_proof_runtime(e, |rt| {
                rt.io.merge_observations(reads);
                if path { rt.set_file_name_observed(true); }
            }).ok_or("missing command runtime")?;
        }
        Ok(())
    }

    fn close(&self) {
        let (lock, cv) = &*self.queue;
        let mut q = lock.lock().expect("proof pool lock");
        q.closed = true;
        cv.notify_all();
    }
}

impl Drop for ProofPool {
    fn drop(&mut self) {
        self.close();
        for thread in self.threads.drain(..) {
            let _ = thread.join();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::branch_terms::{BranchTerms, TermRoots};
    use crate::env::{Const, Env, Kind, Store};
    use crate::expr::E;
    use crate::info::Info;
    use crate::modules::Exported;

    #[test]
    fn worker_owns_its_store_and_returns_terms() {
        let worker = ProofWorker::start(|| {
            Ok((
                Elab::new(Meta::new(
                    Store::empty(),
                    Env::new(Vec::new()),
                    Info::default(),
                )),
                (),
            ))
        })
        .unwrap();
        let result = worker
            .submit(|elab| {
                let name = elab.m.st.names.of("worker.term");
                let expr = elab.m.st.mk(E::Nat(39));
                BranchTerms::capture(
                    &elab.m.st,
                    &TermRoots {
                        names: vec![name],
                        levels: Vec::new(),
                        exprs: vec![expr],
                    },
                )
            })
            .unwrap();
        let mut main = Store::empty();
        main.names.of("main.term");
        let roots = result.recv().unwrap().replay(&mut main);
        assert_eq!(main.names.display(roots.names[0]), "worker.term");
        assert_eq!(main.get(roots.exprs[0]), E::Nat(39));
    }

    #[test]
    fn discarded_job_leaves_the_next_job_at_its_module_baseline() {
        let worker = ProofWorker::start(|| {
            Ok((Elab::new(Meta::new(Store::empty(), Env::new(Vec::new()), Info::default())), ()))
        }).unwrap();
        worker.submit(|e| {
            e.with_discarded_environment(|e| {
                let name = e.m.st.names.of("Proof.worker.temporary");
                let ty = e.m.st.prop();
                let constant = Const { name, lparams: Vec::new(), ty, kind: Kind::Axiom, unsafe_: false };
                e.m.add_const(constant.clone(), Exported::AsIs);
                e.effects.consts.push(constant);
                assert!(e.m.find(name).is_some());
                Ok(())
            }).unwrap();
        }).unwrap().recv().unwrap();
        worker.submit(|e| {
            let name = e.m.st.names.of("Proof.worker.temporary");
            assert!(e.m.find(name).is_none());
            assert!(e.effects.consts.is_empty());
        }).unwrap().recv().unwrap();
    }
}
