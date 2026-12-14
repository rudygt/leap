//! The publisher's sealed generations and the leases that keep them, in a build process that builds modules on threads
//! (M2a). A generation is a sealed publish epoch: once sealed, nothing writes what is reachable from it (the publisher
//! copies on its next epoch), so threads may read it alongside the publisher. A lease keeps the generation's storage
//! from reclamation; every reader of sealed state holds one, and borrows the state through a [`Snapshot`] it owns.
use std::collections::BTreeMap;
use std::sync::{Arc, Mutex};

/// The generations leased now, each with its count of leases.
#[derive(Default)]
pub struct Generations {
    leased: Mutex<BTreeMap<u64, usize>>,
}

impl Generations {
    pub fn new() -> Arc<Self> {
        Arc::new(Self::default())
    }

    /// A lease on the generation of publish epoch `epoch`.
    pub fn lease(self: &Arc<Self>, epoch: u64) -> Lease {
        let _heap = crate::allocator::enter_process_heap();
        let mut leased = self.leased.lock().expect("generation leases");
        *leased.entry(epoch).or_default() += 1;
        let oldest = leased.keys().next().copied().unwrap_or(u64::MAX);
        drop(leased);
        if crate::allocator::threads_mode() {
            crate::allocator::set_oldest_reader_epoch(oldest);
        }
        Lease { epoch, generations: self.clone() }
    }

    /// The oldest generation a lease holds: storage last visible in an older generation is no reader's.
    pub fn oldest_leased(&self) -> Option<u64> {
        self.leased.lock().expect("generation leases").keys().next().copied()
    }

    /// How many leases are held now.
    pub fn leases(&self) -> usize {
        self.leased.lock().expect("generation leases").values().sum()
    }
}

/// A lease on a generation: its storage stays while the lease lives.
pub struct Lease {
    epoch: u64,
    generations: Arc<Generations>,
}

impl Lease {
    /// The leased generation's publish epoch.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// Another lease on the same generation, for a reader of its own (a queued job, a worker, a pending result).
    pub fn share(&self) -> Lease {
        self.generations.lease(self.epoch)
    }
}

impl Drop for Lease {
    fn drop(&mut self) {
        let _heap = crate::allocator::enter_process_heap();
        let mut leased = self.generations.leased.lock().expect("generation leases");
        let count = leased.get_mut(&self.epoch).expect("a leased generation");
        *count -= 1;
        if *count == 0 {
            leased.remove(&self.epoch);
        }
        let oldest = leased.keys().next().copied().unwrap_or(u64::MAX);
        drop(leased);
        if crate::allocator::threads_mode() {
            crate::allocator::set_oldest_reader_epoch(oldest);
        }
    }
}

/// Sealed state at a lease's generation. The state is reachable only through a borrow of the snapshot, which cannot
/// outlive it, nor so the lease it owns:
///
/// ```compile_fail
/// fn escape(snapshot: leap_sys::generation::Snapshot<u64>) -> &'static u64 {
///     snapshot.view()
/// }
/// ```
pub struct Snapshot<T: ?Sized + 'static> {
    sealed: *const T,
    /// True when `sealed` is a process-heap `Box<T>` created by `Publisher::dispatch` that must be freed on drop.
    owned: bool,
    lease: Lease,
}

impl<T: ?Sized + 'static> Drop for Snapshot<T> {
    fn drop(&mut self) {
        if self.owned {
            let _heap = crate::allocator::enter_process_heap();
            // SAFETY: `Publisher::dispatch` allocated `self.sealed` via `Box::into_raw(Box::new(sealed))`
            // in the process heap, and `Snapshot::enter` / `Snapshot::view` ensure no borrow outlives `self`.
            drop(unsafe { Box::from_raw(self.sealed as *mut T) });
        }
    }
}

// SAFETY: the state is sealed at the lease's generation: no thread writes it or what it reaches after the seal, so a
// thread reading it races with no writer, and the lease keeps its storage while the snapshot lives.
unsafe impl<T: ?Sized + Sync + 'static> Send for Snapshot<T> {}
// SAFETY: as for `Send`: the snapshot only hands out shared borrows of state no thread writes.
unsafe impl<T: ?Sized + Sync + 'static> Sync for Snapshot<T> {}

impl<T: ?Sized + 'static> Snapshot<T> {
    /// # Safety
    /// `sealed` was sealed at `lease`'s generation: from the seal on, nothing writes it or what it reaches, and its
    /// storage is reclaimed only once no lease on the generation remains.
    pub unsafe fn new(lease: Lease, sealed: &T) -> Self {
        Self { sealed, owned: false, lease }
    }

    /// A borrow of the state, for as long as the snapshot lives:
    ///
    /// ```
    /// fn first(snapshot: &leap_sys::generation::Snapshot<[u64]>) -> Option<&u64> {
    ///     snapshot.view().first()
    /// }
    /// ```
    pub fn view(&self) -> &T {
        // SAFETY: `new`'s contract keeps the state alive and unwritten while the snapshot, and so its lease, lives.
        unsafe { &*self.sealed }
    }

    pub fn lease(&self) -> &Lease {
        &self.lease
    }
}

/// A value the publisher froze for the module threads it dispatches ([`freeze`]): never written again, and freed only
/// after [`retire`], once no lease remains on a generation that could have handed it out.
pub struct Frozen<T: 'static> {
    value: &'static T,
}

impl<T: 'static> Frozen<T> {
    /// The frozen value, for the readers holding a lease on a generation dispatched before its retirement.
    pub fn get(&self) -> &'static T {
        self.value
    }
}

/// Freeze `value` in the process heap for the module threads dispatched from the next seal on.
pub fn freeze<T: 'static>(value: T) -> Frozen<T> {
    let _heap = crate::allocator::enter_process_heap();
    Frozen { value: Box::leak(Box::new(value)) }
}

/// A retired frozen value: dropped once no lease remains on a generation up to `epoch`.
struct RetiredValue {
    epoch: u64,
    ptr: *mut (),
    drop: unsafe fn(*mut ()),
}

// SAFETY: a retired value is unreachable to the publisher, which alone drops it ([`reclaim_retired`]); module threads
// only read it, under leases that [`reclaim_retired`] waits out.
unsafe impl Send for RetiredValue {}

static RETIRED: Mutex<Vec<RetiredValue>> = Mutex::new(Vec::new());

/// Retire a frozen value the publisher holds no more (its write after a seal copied it): only module threads dispatched
/// until now, under leases on generations up to the current publish epoch, can still read it.
pub fn retire<T: 'static>(frozen: Frozen<T>) {
    unsafe fn drop_box<T>(ptr: *mut ()) {
        // SAFETY: `ptr` is the `Box<T>` `freeze` leaked, retired once and dropped once.
        drop(unsafe { Box::from_raw(ptr as *mut T) });
    }
    let _heap = crate::allocator::enter_process_heap();
    let value = RetiredValue { epoch: crate::allocator::publish_epoch(), ptr: frozen.value as *const T as *mut (), drop: drop_box::<T> };
    RETIRED.lock().expect("retired values").push(value);
}

/// Drop every retired value no lease can reach any more, on the publisher (at each dispatch). Returns how many remain.
pub fn reclaim_retired(generations: &Generations) -> usize {
    let oldest = generations.oldest_leased().unwrap_or(u64::MAX);
    let (ready, remaining) = {
        let _heap = crate::allocator::enter_process_heap();
        let mut retired = RETIRED.lock().expect("retired values");
        let (ready, kept): (Vec<_>, Vec<_>) = std::mem::take(&mut *retired).into_iter().partition(|r| r.epoch < oldest);
        *retired = kept;
        (ready, retired.len())
    };
    for value in ready {
        // SAFETY: no lease remains on a generation up to the epoch the value was retired at, so no module thread that
        // could borrow it runs, and the publisher retired it once it held it no more.
        unsafe { (value.drop)(value.ptr) };
    }
    remaining
}

/// The value of a sealed `RefCell`, read without its borrow flag. Nothing borrows a sealed cell mutably after the seal
/// (the publisher replaces the value on its next epoch, in its own shell), and writing the flag would write sealed
/// state, from every module thread that reads it.
pub fn sealed_ref<T>(cell: &'static std::cell::RefCell<T>) -> &'static T {
    // SAFETY: a sealed cell is never borrowed mutably again, so no `&mut T` exists while this reference lives.
    unsafe { cell.try_borrow_unguarded() }.expect("a sealed RefCell borrowed mutably at the seal")
}

/// The publisher: the one thread of a build process that writes the state the module threads read. From each seal on it
/// writes nothing the sealed generation reaches; its next write copies on the new epoch (M1's write discipline, which
/// the zygote write watch checks), and nothing is reclaimed while a lease on the generation lives. That discipline is
/// what makes the shells it snapshots readable from other threads.
pub struct Publisher {
    generations: Arc<Generations>,
    _thread: std::marker::PhantomData<*mut ()>,
}

/// A read-only copy of a publisher's shell ([`Publisher::snapshot`]), or its sealed shell itself
/// ([`Publisher::sealed`]): bytes no thread writes while the enclosing [`Snapshot`] lives.
pub struct Shell<T: 'static> {
    ptr: *const T,
    /// True when `ptr` is a process-heap `Box<MaybeUninit<T>>` allocated by `Publisher::snapshot`;
    /// dropping frees only the raw byte buffer (without running `T::drop`).
    owned: bool,
}

// SAFETY: a shell points to bytes no thread writes while the enclosing `Snapshot` lives. Its readers, the module
// threads' views, read it as a forked lane reads what it inherited: they neither borrow its cells nor take its
// counted references, so that a shell of a type that is not `Sync` is read alike from every thread.
unsafe impl<T: 'static> Send for Shell<T> {}
// SAFETY: as for `Send`.
unsafe impl<T: 'static> Sync for Shell<T> {}

impl<T: 'static> Drop for Shell<T> {
    fn drop(&mut self) {
        if self.owned {
            let _heap = crate::allocator::enter_process_heap();
            // SAFETY: `Publisher::snapshot` allocated `self.ptr` as `Box<MaybeUninit<T>>` in the process heap;
            // freeing it as `MaybeUninit<T>` reclaims the copy's bytes without running `T::drop`.
            drop(unsafe { Box::from_raw(self.ptr as *mut std::mem::MaybeUninit<T>) });
        }
    }
}

impl<T: 'static> Shell<T> {
    /// The shell. What it reaches stays as the generation sealed it while the enclosing [`Snapshot`] (and its lease) lives.
    pub fn get(&self) -> &'static T {
        // SAFETY: the shell's bytes stay alive and unwritten while the enclosing `Snapshot::enter` runs.
        unsafe { &*self.ptr }
    }
}

impl Publisher {
    pub fn new() -> Self {
        crate::allocator::hold_published_pages();
        Self { generations: Generations::new(), _thread: std::marker::PhantomData }
    }

    pub fn generations(&self) -> &Arc<Generations> {
        &self.generations
    }

    /// A read-only copy of `shell`'s bytes for the module dispatched at the next seal, allocated in the process
    /// heap and reclaimed (without running `T::drop`) when that module's [`Snapshot`] drops.
    pub fn snapshot<T: 'static>(&self, shell: &T) -> Shell<T> {
        let _heap = crate::allocator::enter_process_heap();
        let copy = Box::into_raw(Box::new(std::mem::MaybeUninit::<T>::uninit()));
        // SAFETY: a byte copy into `MaybeUninit<T>` storage that is never dropped as `T`: the copy owns nothing,
        // the original keeps owning what both reach, and `Shell::drop` reclaims only the raw buffer after the module ends.
        unsafe { std::ptr::copy_nonoverlapping(shell as *const T, (*copy).as_mut_ptr(), 1) };
        Shell { ptr: copy as *const T, owned: true }
    }

    /// A shell the publisher already holds sealed at a stable address (one it moves to a fresh one on its next epoch,
    /// as the meta layer's runtime).
    pub fn sealed<T: 'static>(&self, shell: &T) -> Shell<T> {
        Shell { ptr: shell, owned: false }
    }

    /// A module's dispatch over what the publisher sealed last: `sealed`, with a lease on its generation. Called after
    /// the seal that follows the snapshots `sealed` holds.
    pub fn dispatch<S: 'static>(&self, sealed: S) -> Snapshot<S> {
        let lease = self.generations.lease(crate::allocator::publish_epoch());
        let _heap = crate::allocator::enter_process_heap();
        Snapshot { sealed: Box::into_raw(Box::new(sealed)), owned: true, lease }
    }
}

impl<T: ?Sized + 'static> Snapshot<T> {
    /// Run `f` over the sealed state while the snapshot's lease lives: what `f` makes of it (a module's structures,
    /// over the sealed layers they borrow) does not outlive it.
    pub fn enter<R>(self, f: impl FnOnce(&'static T) -> R) -> R {
        // SAFETY: `new`'s or `Publisher::dispatch`'s contract keeps the state alive and unwritten while the lease lives,
        // which is until `f` returns.
        let r = f(unsafe { &*self.sealed });
        drop(self);
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn leaked_snapshot(generations: &Arc<Generations>, epoch: u64, values: &[u64]) -> Snapshot<[u64]> {
        let sealed: &'static [u64] = Box::leak(values.to_vec().into_boxed_slice());
        // SAFETY: `sealed` is a leaked immutable slice never written or freed after creation.
        unsafe { Snapshot::new(generations.lease(epoch), sealed) }
    }

    #[test]
    fn a_retired_value_is_dropped_once_no_lease_up_to_its_epoch_remains() {
        static DROPS: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        struct Counted;
        impl Drop for Counted {
            fn drop(&mut self) {
                DROPS.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
        let generations = Generations::new();
        let lease = generations.lease(crate::allocator::publish_epoch());
        let frozen = freeze(Counted);
        let _read: &'static Counted = frozen.get();
        retire(frozen);
        reclaim_retired(&generations);
        assert_eq!(DROPS.load(std::sync::atomic::Ordering::Relaxed), 0, "a lease up to the retirement keeps the value");
        drop(lease);
        reclaim_retired(&generations);
        assert_eq!(DROPS.load(std::sync::atomic::Ordering::Relaxed), 1, "dropped once its last reader's lease is gone");
    }

    #[test]
    fn leases_pin_their_generation_until_the_last_is_dropped() {
        let generations = Generations::new();
        let a = generations.lease(3);
        let b = generations.lease(5);
        let c = a.share();
        assert_eq!(generations.oldest_leased(), Some(3));
        assert_eq!(generations.leases(), 3);
        drop(a);
        assert_eq!(generations.oldest_leased(), Some(3), "a shared lease keeps the generation");
        drop(c);
        assert_eq!(generations.oldest_leased(), Some(5));
        drop(b);
        assert_eq!(generations.oldest_leased(), None);
    }

    #[test]
    fn a_snapshot_crosses_threads_with_its_lease() {
        let generations = Generations::new();
        let snapshot = leaked_snapshot(&generations, 1, &[1, 2, 3]);
        let sum = std::thread::spawn(move || snapshot.view().iter().sum::<u64>()).join().unwrap();
        assert_eq!(sum, 6);
        assert_eq!(generations.leases(), 0, "the snapshot's lease ends with it");
    }

    #[test]
    fn cancelled_dispatch_releases_its_lease_while_publisher_and_reader_run() {
        use std::sync::{Barrier, atomic::{AtomicBool, Ordering}};

        let generations = Generations::new();
        let reader_snap = leaked_snapshot(&generations, 1, &[10, 20, 30]);
        let cancelled_snap = leaked_snapshot(&generations, 2, &[10, 20, 30]);
        assert_eq!(generations.leases(), 2);

        let started = Arc::new(Barrier::new(2));
        let proceed = Arc::new(Barrier::new(2));
        let stop_pub = Arc::new(AtomicBool::new(false));

        let r_started = started.clone();
        let r_proceed = proceed.clone();
        let reader = std::thread::spawn(move || {
            reader_snap.enter(|slice| {
                r_started.wait();
                r_proceed.wait();
                slice.iter().sum::<u64>()
            })
        });

        let p_gens = generations.clone();
        let p_stop = stop_pub.clone();
        let publisher = std::thread::spawn(move || {
            let mut epoch = 3u64;
            while !p_stop.load(Ordering::Acquire) {
                let lease = p_gens.lease(epoch);
                epoch += 1;
                drop(lease);
                std::thread::yield_now();
            }
        });

        started.wait();
        // Cancel the queued dispatch before any module thread enters it.
        drop(cancelled_snap);
        assert_eq!(generations.oldest_leased(), Some(1), "reader's lease on generation 1 stays pinned");
        proceed.wait();
        assert_eq!(reader.join().unwrap(), 60);
        stop_pub.store(true, Ordering::Release);
        publisher.join().unwrap();
        assert_eq!(generations.leases(), 0, "no leases remain after reader and cancelled dispatch end");
    }

    #[test]
    fn ordinary_module_teardown_releases_arena_and_lease_while_publisher_and_reader_run() {
        use std::sync::{Barrier, atomic::{AtomicBool, Ordering}};

        let generations = Generations::new();
        let reader_snap = leaked_snapshot(&generations, 1, &[7, 8, 9]);
        let module_snap = leaked_snapshot(&generations, 2, &[7, 8, 9]);

        let started = Arc::new(Barrier::new(2));
        let proceed = Arc::new(Barrier::new(2));
        let stop_pub = Arc::new(AtomicBool::new(false));

        let r_started = started.clone();
        let r_proceed = proceed.clone();
        let reader = std::thread::spawn(move || {
            reader_snap.enter(|slice| {
                r_started.wait();
                r_proceed.wait();
                slice.iter().sum::<u64>()
            })
        });

        let p_gens = generations.clone();
        let p_stop = stop_pub.clone();
        let publisher = std::thread::spawn(move || {
            let mut epoch = 3u64;
            while !p_stop.load(Ordering::Acquire) {
                let lease = p_gens.lease(epoch);
                epoch += 1;
                drop(lease);
                std::thread::yield_now();
            }
        });

        started.wait();
        let arena = Arc::new(crate::allocator::ModuleArena::new().expect("module arena"));
        let mod_arena = arena.clone();
        let module = std::thread::spawn(move || {
            let _in = mod_arena.enter();
            module_snap.enter(|slice| {
                let mut local: Vec<u64> = slice.to_vec();
                local.push(100);
                assert!(mod_arena.contains(local.as_ptr() as *const u8));
                local.iter().sum::<u64>()
            })
        });
        assert_eq!(module.join().unwrap(), 124);
        drop(arena);
        assert_eq!(generations.oldest_leased(), Some(1), "reader's lease stays pinned after module teardown");
        proceed.wait();
        assert_eq!(reader.join().unwrap(), 24);
        stop_pub.store(true, Ordering::Release);
        publisher.join().unwrap();
        assert_eq!(generations.leases(), 0);
    }

    #[test]
    fn partial_init_unwind_releases_arena_and_lease_while_publisher_and_reader_run() {
        use std::sync::{Barrier, atomic::{AtomicBool, Ordering}};

        let generations = Generations::new();
        let reader_snap = leaked_snapshot(&generations, 1, &[3, 4, 5]);
        let failing_snap = leaked_snapshot(&generations, 2, &[3, 4, 5]);

        let started = Arc::new(Barrier::new(2));
        let proceed = Arc::new(Barrier::new(2));
        let stop_pub = Arc::new(AtomicBool::new(false));

        let r_started = started.clone();
        let r_proceed = proceed.clone();
        let reader = std::thread::spawn(move || {
            reader_snap.enter(|slice| {
                r_started.wait();
                r_proceed.wait();
                slice.iter().sum::<u64>()
            })
        });

        let p_gens = generations.clone();
        let p_stop = stop_pub.clone();
        let publisher = std::thread::spawn(move || {
            let mut epoch = 3u64;
            while !p_stop.load(Ordering::Acquire) {
                let lease = p_gens.lease(epoch);
                epoch += 1;
                drop(lease);
                std::thread::yield_now();
            }
        });

        started.wait();
        let arena = Arc::new(crate::allocator::ModuleArena::new().expect("module arena"));
        let mod_arena = arena.clone();
        let failing = std::thread::spawn(move || {
            mod_arena.run_catching(|| {
                failing_snap.enter(|slice| {
                    let scratch: Vec<u64> = slice.to_vec();
                    assert!(mod_arena.contains(scratch.as_ptr() as *const u8));
                    std::panic::resume_unwind(Box::new("simulated partial-initialization failure"));
                });
            })
        });
        let err = failing.join().unwrap().expect_err("partial-init thread unwound as expected");
        assert!(err.contains("simulated partial-initialization failure"), "unexpected panic: {err}");
        // Both the module arena's thread guard and the snapshot's lease must have unwound cleanly.
        drop(arena);
        assert_eq!(generations.oldest_leased(), Some(1), "failing module released generation 2 while reader kept 1");
        proceed.wait();
        assert_eq!(reader.join().unwrap(), 12);
        stop_pub.store(true, Ordering::Release);
        publisher.join().unwrap();
        assert_eq!(generations.leases(), 0);
    }
}
