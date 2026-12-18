//! The checking threads. Each is a long-lived thread with a stack of
//! [`super::STACK_BYTES`] that runs one batch worker at a time and then waits
//! for the next, so a thread and its allocator heap serve batch after batch.

use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::mpsc::{channel, Receiver, RecvError, RecvTimeoutError, Sender};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::Duration;

use crate::storage::page_cache::unlock;

/// The value of work handed to a checking thread, received once the work is
/// done.
pub(crate) struct Handle<T>(Mutex<Receiver<T>>);

impl<T> Handle<T> {
    /// Wait for the value; an error when the work panicked.
    pub(super) fn wait(self) -> Result<T, RecvError> {
        self.0.into_inner().unwrap_or_else(PoisonError::into_inner).recv()
    }
    /// The value if it was sent, without waiting.
    #[cfg(test)]
    fn try_value(&self) -> Result<T, std::sync::mpsc::TryRecvError> {
        self.0.lock().unwrap().try_recv()
    }
}

/// Work for a checking thread, run on the thread it was sent to (`deliver`).
enum Task {
    /// A checking worker's run, whose outcome goes to `sender`. The work is declared first, so a task dropped without
    /// being run drops the work's captures before its sender, and so before the receiver can see a disconnect.
    Check { work: super::Work, sender: Sender<super::Outcome> },
    /// Stop an idle checking thread so its thread-local allocator heap is released to the OS.
    Stop,
    /// A test's work and the channel its value goes to (`Checkers::run_test`).
    #[cfg(test)]
    Test(Box<dyn FnOnce(&Pool, &Thread) -> bool + Send>),
}

/// Run `task` on `thread` of `checkers`, then send its value: whether the thread may run later work.
fn deliver(task: Task, checkers: &Checkers, thread: &Thread) -> bool {
    match task {
        Task::Check { work, sender } => send(work.run(), sender, checkers.pool(), thread),
        Task::Stop => false,
        #[cfg(test)]
        Task::Test(task) => task(checkers.pool(), thread),
    }
}

/// Send a work's value from `thread` of `pool`, the work having returned it and whether the thread may run later work.
/// The work's captures are gone when it returns, or when its unwind has left it, while `sender` still holds the channel
/// open: whoever receives the value or the disconnect finds them disposed of.
fn send<T>((value, reusable): (T, bool), sender: Sender<T>, pool: &Pool, thread: &Thread) -> bool {
    // Idle before the value is sent, so that whoever receives it finds
    // this thread available for its next batch.
    if reusable {
        pool.idle(thread);
    }
    let _ = sender.send(value);
    reusable
}

static NEXT_THREAD_ID: AtomicU64 = AtomicU64::new(1);

/// Idle timeout before a sleeping checking thread exits and releases its allocator heap.
const IDLE_TIMEOUT: Duration = Duration::from_secs(2);

/// A checking thread, addressed by the channel of its tasks and a unique identifier.
#[derive(Clone)]
struct Thread(u64, Sender<Task>);

/// Checking threads that serve one work after another.
pub struct Pool {
    /// The idle threads, the most recently idle last.
    idle: Mutex<Vec<Thread>>,
    /// The name of the pool's threads; the process's pool has none, and its threads are named `check`.
    name: Option<String>,
}

/// The checking threads of the process ([`Checkers::Process`]).
static CHECKERS: Pool = Pool::new();

/// The checking threads an input's batches run on (`Input::bind_checkers`), held by the input and by each of the
/// threads.
#[derive(Clone)]
pub enum Checkers {
    /// The process's.
    Process,
    /// A pool of their own ([`pool`]): the checks of the inputs bound to it run on it, and no others do.
    Own(Arc<Pool>),
}

/// A pool of checking threads of its own, named `name`.
pub fn pool(name: String) -> Checkers {
    Checkers::Own(Arc::new(Pool { idle: Mutex::new(Vec::new()), name: Some(name) }))
}

impl Pool {
    const fn new() -> Self {
        Self { idle: Mutex::new(Vec::new()), name: None }
    }

    fn idle(&self, thread: &Thread) {
        let mut idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner);
        idle.push(thread.clone());
        unlock(idle);
    }

    /// Remove `id` from the idle list if still present, returning whether it was removed.
    fn take_idle(&self, id: u64) -> bool {
        let mut idle = self.idle.lock().unwrap_or_else(PoisonError::into_inner);
        let removed = if let Some(pos) = idle.iter().position(|t| t.0 == id) {
            idle.remove(pos);
            true
        } else {
            false
        };
        unlock(idle);
        removed
    }
}

impl Checkers {
    fn pool(&self) -> &Pool {
        match self {
            Checkers::Process => &CHECKERS,
            Checkers::Own(pool) => pool,
        }
    }

    /// Run `work` on the most recently idle thread of the pool, or on a new one
    /// when none is idle. `work` yields its value and whether its thread may run
    /// later work; a thread that may not ends after it. The handle yields the
    /// value, or an error when `work` panicked, which also ends the thread.
    ///
    /// `work`'s captures are disposed of before its handle can observe anything: on return and on unwind before the
    /// value is sent or the sender drops, and when the work is never run, before the sender drops. An error to
    /// start a thread is returned only after the work, never run, has been dropped. A capture `work` returns in its
    /// value lives on in it: the kernel's workers return none of their forks (`worker_run`, `recheck_run`).
    /// Ask every currently idle checking thread in this pool to exit so its allocator heap is returned to the OS.
    pub fn drain_idle(&self) {
        let drained = {
            let mut threads = self.pool().idle.lock().unwrap_or_else(PoisonError::into_inner);
            let out = std::mem::take(&mut *threads);
            unlock(threads);
            out
        };
        for thread in drained {
            let _ = thread.1.send(Task::Stop);
        }
    }

    pub(super) fn run(&self, work: super::Work) -> std::io::Result<Handle<super::Outcome>> {
        let (sender, receiver) = channel();
        self.start(Task::Check { work, sender })?;
        Ok(Handle(Mutex::new(receiver)))
    }

    /// Run a test's `work` as `run` runs a checking worker's.
    #[cfg(test)]
    pub(super) fn run_test<T: Send + 'static>(
        &self,
        work: impl FnOnce() -> (T, bool) + Send + 'static,
    ) -> std::io::Result<Handle<T>> {
        let (sender, receiver) = channel();
        self.start(tests::task(work, sender))?;
        Ok(Handle(Mutex::new(receiver)))
    }

    /// Send `task` to the most recently idle thread of the pool, or to a new one when none is idle; an error to start
    /// a thread is returned only after the task, never run, has been dropped.
    fn start(&self, mut task: Task) -> std::io::Result<()> {
        // Under a test's spawn plan the pool is empty: every work starts a thread.
        #[cfg(test)]
        let idle = !tests::planned();
        #[cfg(not(test))]
        let idle = true;
        while idle {
            let mut threads = self.pool().idle.lock().unwrap_or_else(PoisonError::into_inner);
            let idle = threads.pop();
            unlock(threads);
            let Some(thread) = idle else { break };
            // An idle thread waits for tasks until the process ends. A send fails
            // only to a thread that has ended, and hands the task back, to be tried on the next.
            match thread.1.send(task) {
                Ok(()) => return Ok(()),
                Err(returned) => task = returned.0,
            }
        }
        let (tasks, queue) = channel::<Task>();
        let thread = Thread(NEXT_THREAD_ID.fetch_add(1, Ordering::Relaxed), tasks);
        // The queue is alive, so the send succeeds.
        let _ = thread.1.send(task);
        // A thread that does not start drops its closure, with the queue and the task in it, before the error returns.
        spawn(self.clone(), move |checkers| serve(queue, checkers, thread))
    }
}

/// Deliver the tasks `queue` receives on `thread` of `checkers`, one after another, until one may not be followed,
/// the thread remains idle past [`IDLE_TIMEOUT`], or the queue's senders are gone.
fn serve(queue: Receiver<Task>, checkers: Checkers, thread: Thread) {
    loop {
        match queue.recv_timeout(IDLE_TIMEOUT) {
            Ok(task) => {
                if !deliver(task, &checkers, &thread) {
                    return;
                }
            }
            Err(RecvTimeoutError::Timeout) => {
                if checkers.pool().take_idle(thread.0) {
                    return;
                }
            }
            Err(RecvTimeoutError::Disconnected) => return,
        }
    }
}

/// Start a checking thread of `checkers`, named as their pool's threads are, running `body`.
fn spawn(checkers: Checkers, body: impl FnOnce(Checkers) + Send + 'static) -> std::io::Result<()> {
    #[cfg(test)]
    if !tests::spawn_allowed() {
        drop(body);
        return Err(std::io::Error::other("checking thread start refused by the test"));
    }
    let name = checkers.pool().name.clone().unwrap_or_else(|| "check".into());
    std::thread::Builder::new().name(name).stack_size(super::STACK_BYTES).spawn(move || body(checkers)).map(drop)
}

#[cfg(test)]
pub(super) mod tests {
    use std::cell::Cell;
    use std::sync::mpsc::{channel, Receiver, Sender, TryRecvError};

    thread_local! {
        /// The thread starts this thread's runs may still make, under a test's plan.
        static PLAN: Cell<Option<usize>> = const { Cell::new(None) };
    }

    /// Under a plan, this thread's runs start a thread each, `starts` of them, then fail to start one.
    pub(in crate::parse) fn plan_starts(starts: usize) {
        PLAN.set(Some(starts));
    }

    /// End this thread's plan.
    pub(in crate::parse) fn end_plan() {
        PLAN.set(None);
    }

    pub(super) fn planned() -> bool {
        PLAN.get().is_some()
    }

    /// Whether a thread may start now; under a plan, one start of it.
    pub(super) fn spawn_allowed() -> bool {
        match PLAN.get() {
            None => true,
            Some(0) => false,
            Some(n) => {
                PLAN.set(Some(n - 1));
                true
            }
        }
    }

    /// Work and the channel its value goes to. The work is declared first, so a delivery dropped without being run drops
    /// the work's captures before its sender, as `Task::Check` does.
    struct Delivery<W, T> {
        work: W,
        sender: Sender<T>,
    }

    /// A test's `work`, whose value goes to `sender`, as a task.
    pub(super) fn task<T: Send + 'static>(work: impl FnOnce() -> (T, bool) + Send + 'static, sender: Sender<T>) -> super::Task {
        let delivery = Delivery { work, sender };
        super::Task::Test(Box::new(move |pool, thread| {
            let Delivery { work, sender } = delivery;
            super::send(work(), sender, pool, thread)
        }))
    }

    /// A capture whose drop signals that it began, then waits until the test lets it finish.
    struct Sentinel {
        entered: Sender<()>,
        gate: Receiver<()>,
    }
    impl Drop for Sentinel {
        fn drop(&mut self) {
            let _ = self.entered.send(());
            let _ = self.gate.recv();
        }
    }
    /// A sentinel, the receiver of its signal and the sender of its gate.
    fn sentinel() -> (Sentinel, Receiver<()>, Sender<()>) {
        let (entered, signal) = channel();
        let (open, gate) = channel();
        (Sentinel { entered, gate }, signal, open)
    }

    #[test]
    fn work_runs_on_a_checking_thread_and_panics_disconnect() {
        let name = super::Checkers::Process.run_test(|| (std::thread::current().name().map(str::to_owned), true)).unwrap();
        assert_eq!(name.wait().unwrap().as_deref(), Some("check"));
        let panicked = super::Checkers::Process.run_test(|| -> (u32, bool) { panic!("checking thread test") }).unwrap();
        assert!(panicked.wait().is_err());
        let value = super::Checkers::Process.run_test(|| (7, true)).unwrap();
        assert_eq!(value.wait().unwrap(), 7);
    }

    /// A thread is idle once its work's value is received, so the next work of
    /// its pool runs on it; a thread whose work may not be followed ends.
    #[test]
    fn an_idle_thread_runs_the_next_work() {
        let pool = super::pool("check".into());
        let id = || std::thread::current().id();
        let first = pool.run_test(move || (id(), true)).unwrap().wait().unwrap();
        assert_eq!(pool.run_test(move || (id(), false)).unwrap().wait().unwrap(), first);
        assert_ne!(pool.run_test(move || (id(), true)).unwrap().wait().unwrap(), first);
    }

    /// A work's captures are disposed of before its handle sees its value: while their drop is held, nothing has
    /// arrived.
    #[test]
    fn a_works_captures_are_gone_before_its_value_is_sent() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let handle = pool.run_test(move || {
            drop(capture);
            (5, true)
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert_eq!(handle.wait().unwrap(), 5);
    }

    /// A work that catches a panic of its own returns normally, its captures gone before its value.
    #[test]
    fn a_caught_panic_disposes_of_the_captures_before_the_value() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let handle = pool.run_test(move || {
            let caught = std::panic::catch_unwind(std::panic::AssertUnwindSafe(move || {
                let _held = capture;
                panic!("caught in the work");
            }));
            (caught.is_err(), true)
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(handle.wait().unwrap());
    }

    /// A work whose panic escapes disposes of its captures during the unwind, before its sender disconnects.
    #[test]
    fn an_escaping_panic_disposes_of_the_captures_before_the_disconnect() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let handle = pool.run_test(move || -> (u32, bool) {
            let _held = capture;
            panic!("escaping the work");
        }).unwrap();
        entered.recv().unwrap();
        assert!(matches!(handle.try_value(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(handle.wait().is_err());
    }

    /// A delivery dropped without being run drops its work before its sender.
    #[test]
    fn an_unrun_delivery_drops_its_work_before_its_sender() {
        let (capture, entered, open) = sentinel();
        let (sender, receiver) = channel::<u32>();
        let task = task(move || { drop(capture); (1u32, true) }, sender);
        let dropping = std::thread::spawn(move || drop(task));
        entered.recv().unwrap();
        assert!(matches!(receiver.try_recv(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        dropping.join().unwrap();
        assert!(matches!(receiver.try_recv(), Err(TryRecvError::Disconnected)));
    }

    /// A thread that cannot start returns its error only once the work, never run, is dropped.
    #[test]
    fn a_failed_start_returns_after_the_work_is_dropped() {
        let pool = super::pool("check".into());
        let (capture, entered, open) = sentinel();
        let (returned, outcome) = channel();
        let running = std::thread::spawn(move || {
            plan_starts(0);
            let r = pool.run_test(move || {
                drop(capture);
                (1u32, true)
            });
            end_plan();
            returned.send(r.is_err()).unwrap();
        });
        entered.recv().unwrap();
        assert!(matches!(outcome.try_recv(), Err(TryRecvError::Empty)));
        open.send(()).unwrap();
        assert!(outcome.recv().unwrap());
        running.join().unwrap();
    }

    #[test]
    fn a_pool_s_work_runs_on_its_own_named_threads() {
        let pool = super::pool("own-checker".into());
        let here = || (std::thread::current().name().map(str::to_owned), std::thread::current().id());
        let served: Vec<_> = (0..3).map(|_| pool.run_test(move || (here(), true)).unwrap().wait().unwrap()).collect();
        assert!(served.iter().all(|(name, _)| name.as_deref() == Some("own-checker")));
        // The pool's thread served all three, one after another.
        assert!(served.iter().all(|&(_, id)| id == served[0].1));
        let process = super::Checkers::Process.run_test(move || (here(), true)).unwrap().wait().unwrap();
        assert_eq!(process.0.as_deref(), Some("check"));
        assert_ne!(process.1, served[0].1);
    }

    #[test]
    fn drain_idle_exits_idle_threads_and_pool_recovers() {
        let pool = super::pool("drain-test".into());
        let first = pool.run_test(|| (std::thread::current().id(), true)).unwrap().wait().unwrap();
        pool.drain_idle();
        let second = pool.run_test(|| (std::thread::current().id(), true)).unwrap().wait().unwrap();
        assert_ne!(first, second);
    }
}
