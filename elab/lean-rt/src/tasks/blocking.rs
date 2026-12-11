//! Completion of work on another thread is delivered by the owner's event loop.
#![forbid(unsafe_code)]
use super::{block, complete, pending_task, running, spawn};
use crate::interp::{Host, R, Rt, trap};
use crate::prims::uv::UvHandle;
use crate::obj::Obj;
use rustc_hash::FxHashMap;
use std::cell::{Cell, RefCell};
use std::ffi::c_void;
use std::rc::Rc;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

static ACTIVE_BLOCKING_WORKERS: AtomicUsize = AtomicUsize::new(0);

/// Number of `blocking()` worker threads currently executing in this process.
pub fn active_blocking_workers() -> usize {
    ACTIVE_BLOCKING_WORKERS.load(Ordering::Acquire)
}

/// Wait until all `blocking()` worker threads spawned by this process have finished and dropped their captures.
pub fn quiesce_blocking_workers() {
    while ACTIVE_BLOCKING_WORKERS.load(Ordering::Acquire) != 0 {
        std::thread::yield_now();
    }
}

/// Per-module blocking worker scope: blocking jobs spawned by a module thread enter its arena and overlay,
/// and the module drains its own workers on exit, cancellation, or unwind without blocking sibling modules.
pub struct ModuleWorkers {
    arena: Arc<leap_sys::allocator::ModuleArena>,
    overlay: Arc<crate::obj::ModuleOverlay>,
    active: AtomicUsize,
    handles: Mutex<Vec<std::thread::JoinHandle<()>>>,
}

impl ModuleWorkers {
    pub fn new(arena: Arc<leap_sys::allocator::ModuleArena>, overlay: Arc<crate::obj::ModuleOverlay>) -> Self {
        let _host = leap_sys::allocator::enter_process_heap();
        Self { arena, overlay, active: AtomicUsize::new(0), handles: Mutex::new(Vec::new()) }
    }

    /// Bind the calling thread's blocking jobs to this module's scope until the guard drops.
    pub fn enter(self: &Arc<Self>) -> ModuleWorkersGuard {
        let prev = MODULE_WORKERS.with(|m| m.borrow_mut().replace(Arc::clone(self)));
        assert!(prev.is_none(), "a thread enters a module worker scope while in one");
        ModuleWorkersGuard
    }

    /// Join every blocking worker thread spawned for this module, ensuring all captures and thread-local
    /// destructors have completed before the module's overlay or arena tears down.
    pub fn drain(&self) {
        loop {
            let batch: Vec<_> = {
                let _host = leap_sys::allocator::enter_process_heap();
                std::mem::take(&mut *self.handles.lock().expect("module worker handles"))
            };
            if batch.is_empty() {
                break;
            }
            for handle in batch {
                let _ = handle.join();
            }
        }
        debug_assert_eq!(self.active.load(Ordering::Acquire), 0);
    }

    /// Number of blocking workers currently executing for this module.
    pub fn active(&self) -> usize {
        self.active.load(Ordering::Acquire)
    }
}

/// A thread's stay in a [`ModuleWorkers`] scope.
pub struct ModuleWorkersGuard;

impl Drop for ModuleWorkersGuard {
    fn drop(&mut self) {
        MODULE_WORKERS.with(|m| *m.borrow_mut() = None);
    }
}

struct ActiveWorkerGuard {
    module: Option<Arc<ModuleWorkers>>,
}

impl Drop for ActiveWorkerGuard {
    fn drop(&mut self) {
        if let Some(m) = &self.module {
            m.active.fetch_sub(1, Ordering::Release);
        } else {
            ACTIVE_BLOCKING_WORKERS.fetch_sub(1, Ordering::Release);
        }
    }
}

thread_local! {
    /// Completion flags owned by pending libuv async handles on this thread, keyed by handle address.
    static PENDING_WORK: RefCell<FxHashMap<usize, Rc<Cell<bool>>>> = RefCell::new(FxHashMap::default());
    /// The module worker scope of the current module thread, if any.
    static MODULE_WORKERS: RefCell<Option<Arc<ModuleWorkers>>> = const { RefCell::new(None) };
}

enum Outcome<T> {
    Finished(std::thread::Result<T>),
    Abandoned,
}

/// Publish the worker's result to the runtime that submitted it.
pub struct WorkSender<T> {
    outcome: Arc<Mutex<Option<Outcome<T>>>>,
    handle: Option<usize>,
}

impl<T> WorkSender<T> {
    /// Complete the work once and notify the receiver's event loop.
    pub fn finish(mut self, value: T) {
        self.send(Outcome::Finished(Ok(value)));
    }

    fn send(&mut self, outcome: Outcome<T>) {
        let address = self.handle.take().expect("a work result is sent once");
        *self.outcome.lock().unwrap() = Some(outcome);
        // The receiver's loop keeps this handle until its notification is delivered.
        leap_sys::uv::async_send(address);
    }
}

impl<T> Drop for WorkSender<T> {
    fn drop(&mut self) {
        if self.handle.is_some() {
            self.send(Outcome::Abandoned);
        }
    }
}

/// Work submitted to another thread. The runtime blocks only when it needs the result.
pub struct WorkReceiver<T> {
    outcome: Arc<Mutex<Option<Outcome<T>>>>,
    delivered: Rc<Cell<bool>>,
}

impl<T> WorkReceiver<T> {
    pub fn wait<H: Host>(self, rt: &mut Rt<H>) -> R<T> {
        if !self.delivered.get() {
            let fiber = running(rt);
            let active = &mut rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request;
            if active.is_some() {
                return trap("a synchronous callback started a second blocking I/O request");
            }
            *active = Some(Rc::clone(&self.delivered));
            let waited = block(rt);
            rt.tasks.sched.fibers[fiber].as_mut().unwrap().io_request = None;
            waited?;
        }
        let outcome = self.outcome.lock().unwrap().take().expect("the event loop delivered the work result");
        match outcome {
            Outcome::Finished(Ok(value)) => Ok(value),
            Outcome::Finished(Err(panic)) => std::panic::resume_unwind(panic),
            Outcome::Abandoned => trap("background worker dropped its result"),
        }
    }
}

extern "C" fn on_ended(handle: *mut c_void) {
    let handle = UvHandle::of_callback(handle);
    if let Some(delivered) = PENDING_WORK.with(|p| p.borrow_mut().remove(&handle.addr())) {
        delivered.set(true);
    }
    handle.close();
}

/// Create a result channel whose sender can be moved to a worker. The event loop owns the notification until
/// the worker publishes or drops the sender.
pub fn background_work<T: Send + 'static>() -> R<(WorkSender<T>, WorkReceiver<T>)> {
    let handle = match UvHandle::async_handle(on_ended) {
        Ok(h) => h,
        Err(status) => return trap(format!("initializing blocking I/O notification: {status}")),
    };
    let outcome = Arc::new(Mutex::new(None));
    let delivered = Rc::new(Cell::new(false));
    PENDING_WORK.with(|p| p.borrow_mut().insert(handle.addr(), Rc::clone(&delivered)));
    Ok((
        WorkSender { outcome: Arc::clone(&outcome), handle: Some(handle.addr()) },
        WorkReceiver { outcome, delivered },
    ))
}

pub(crate) struct Completion<H: Host> {
    delivered: Rc<Cell<bool>>,
    publish: Box<dyn FnOnce(&mut Rt<H>)>,
}

/// A Lean task supplied by another thread. Publishing its result runs in the creator's host context.
pub fn background_task<H: Host, T: Send + 'static>(
    rt: &mut Rt<H>, value: impl FnOnce(&mut Rt<H>, T) -> R<Obj> + 'static,
) -> R<(WorkSender<T>, Obj)> {
    let (send, receive) = background_work::<T>()?;
    let task = pending_task(rt, Obj::scalar(0));
    let host = H::task_context(rt);
    let holding = task.borrow().to_owned();
    rt.background_tasks.push(Completion {
        delivered: Rc::clone(&receive.delivered),
        publish: Box::new(move |rt| {
            let task = holding.clone();
            spawn(rt, holding, host, move |rt| {
                let result = receive.wait(rt)?;
                let value = value(rt, result)?;
                complete(rt, task.borrow(), value)
            });
        }),
    });
    Ok((send, task))
}

pub(super) fn run_completed<H: Host>(rt: &mut Rt<H>) -> bool {
    let mut ran = false;
    while let Some(i) = rt.background_tasks.iter().position(|work| work.delivered.get()) {
        let work = rt.background_tasks.remove(i);
        (work.publish)(rt);
        ran = true;
    }
    ran
}

fn has_concurrent_work<H: Host>(rt: &Rt<H>) -> bool {
    rt.tasks.sched.fibers.iter().flatten().count() > 1
        || rt.tasks.ready.iter().any(|q| !q.is_empty())
        || !rt.tasks.event_completions.is_empty()
        || !rt.tasks.dependents.is_empty()
        || !rt.background_tasks.is_empty()
        || leap_sys::uv::loop_alive()
}

/// Run a blocking call while the event loop and other tasks can make progress.
pub fn blocking<H: Host, T: Send + 'static>(rt: &mut Rt<H>, f: impl FnOnce() -> T + Send + 'static) -> R<T> {
    let fiber = running(rt);
    if rt.tasks.sched.fibers[fiber].as_ref().unwrap().io_request.is_some() {
        return trap("a synchronous callback started a second blocking I/O request");
    }
    if !has_concurrent_work(rt) {
        return Ok(f());
    }
    let (mut sender, receiver) = background_work::<T>()?;
    crate::obj::note_multithreaded();
    let module_scope = MODULE_WORKERS.with(|m| m.borrow().clone());
    if let Some(m) = &module_scope {
        m.active.fetch_add(1, Ordering::AcqRel);
    } else {
        ACTIVE_BLOCKING_WORKERS.fetch_add(1, Ordering::AcqRel);
    }
    let res = if let Some(m) = module_scope.clone() {
        m.arena.mark_multithreaded();
        let m_for_handle = Arc::clone(&m);
        let run = move || {
            let _guard = ActiveWorkerGuard { module: Some(Arc::clone(&m)) };
            let _arena = m.arena.enter();
            let _overlay = m.overlay.enter();
            let _workers = m.enter();
            sender.send(Outcome::Finished(std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))));
        };
        let _host = leap_sys::allocator::enter_process_heap();
        std::thread::Builder::new().spawn(run).map(|handle| {
            let mut finished = Vec::new();
            {
                let mut guard = m_for_handle.handles.lock().expect("module worker handles");
                let mut i = 0;
                while i < guard.len() {
                    if guard[i].is_finished() {
                        finished.push(guard.swap_remove(i));
                    } else {
                        i += 1;
                    }
                }
                guard.push(handle);
            }
            for h in finished {
                let _ = h.join();
            }
        })
    } else {
        let run = move || {
            let _guard = ActiveWorkerGuard { module: None };
            sender.send(Outcome::Finished(std::panic::catch_unwind(std::panic::AssertUnwindSafe(f))));
        };
        if leap_sys::allocator::in_forked_lane() {
            leap_sys::allocator::spawn_raw_thread_detached(0, run)
        } else {
            std::thread::Builder::new().spawn(run).map(|_| ())
        }
    };
    if let Err(error) = res {
        if let Some(m) = &module_scope {
            m.active.fetch_sub(1, Ordering::Release);
        } else {
            ACTIVE_BLOCKING_WORKERS.fetch_sub(1, Ordering::Release);
        }
        return trap(format!("starting blocking I/O worker: {error}"));
    }
    receiver.wait(rt)
}
