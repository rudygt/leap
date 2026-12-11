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
        *self.leased.lock().expect("generation leases").entry(epoch).or_default() += 1;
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
    lease: Lease,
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
        Self { sealed, lease }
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
/// ([`Publisher::sealed`]): bytes no thread writes or frees.
pub struct Shell<T: 'static>(*const T);

// SAFETY: a shell points to bytes no thread writes or frees. Its readers, the module threads' views, read it as a forked
// lane reads what it inherited: they neither borrow its cells nor take its counted references, so that a shell of a
// type that is not `Sync` is read alike from every thread.
unsafe impl<T: 'static> Send for Shell<T> {}
// SAFETY: as for `Send`.
unsafe impl<T: 'static> Sync for Shell<T> {}

impl<T: 'static> Clone for Shell<T> {
    fn clone(&self) -> Self { *self }
}

impl<T: 'static> Copy for Shell<T> {}

impl<T: 'static> Shell<T> {
    /// The shell. What it reaches stays as the generation sealed it while a lease on the generation lives, which the
    /// reader holds by reaching the shell through a [`Snapshot`] it entered.
    pub fn get(self) -> &'static T {
        // SAFETY: a shell's bytes are leaked or sealed, never written nor freed.
        unsafe { &*self.0 }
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

    /// A read-only copy of `shell`'s bytes, never dropped, for the threads dispatched at the next seal: the shell of
    /// state the publisher keeps writing in place (its stack's build context), whose sealed parts the copy reaches.
    /// Taken right before the seal; the module threads read only the parts a lane would.
    pub fn snapshot<T: 'static>(&self, shell: &T) -> Shell<T> {
        let _published = crate::allocator::enter_zygote_shared();
        let copy: Box<std::mem::MaybeUninit<T>> = Box::new(std::mem::MaybeUninit::uninit());
        let copy = Box::leak(copy);
        // SAFETY: a byte copy into storage of `T`'s layout that is never dropped: the copy owns nothing, and the
        // original keeps owning what both reach.
        unsafe { std::ptr::copy_nonoverlapping(shell as *const T, copy.as_mut_ptr(), 1) };
        Shell(copy.as_ptr())
    }

    /// A shell the publisher already holds sealed at a stable address (one it moves to a fresh one on its next epoch,
    /// as the meta layer's runtime).
    pub fn sealed<T: 'static>(&self, shell: &T) -> Shell<T> {
        Shell(shell)
    }

    /// A module's dispatch over what the publisher sealed last: `sealed`, with a lease on its generation. Called after
    /// the seal that follows the snapshots `sealed` holds.
    pub fn dispatch<S: 'static>(&self, sealed: S) -> Snapshot<S> {
        crate::allocator::check_no_private_words(&sealed);
        let lease = self.generations.lease(crate::allocator::publish_epoch());
        let _published = crate::allocator::enter_zygote_shared();
        Snapshot { sealed: Box::leak(Box::new(sealed)), lease }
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
        let sealed: &'static [u64] = Box::leak(vec![1, 2, 3].into_boxed_slice());
        // SAFETY: a leaked slice, written by no one.
        let snapshot = unsafe { Snapshot::new(generations.lease(1), sealed) };
        let sum = std::thread::spawn(move || snapshot.view().iter().sum::<u64>()).join().unwrap();
        assert_eq!(sum, 6);
        assert_eq!(generations.leases(), 0, "the snapshot's lease ends with it");
    }

    #[test]
    fn cancelled_dispatch_releases_its_lease_while_publisher_and_reader_run() {
        use std::sync::{Barrier, atomic::{AtomicBool, Ordering}};

        let generations = Generations::new();
        let sealed_g1: &'static [u64] = Box::leak(vec![10, 20, 30].into_boxed_slice());
        // SAFETY: leaked slice, never written after creation.
        let reader_snap = unsafe { Snapshot::new(generations.lease(1), sealed_g1) };
        // SAFETY: leaked slice, never written after creation.
        let cancelled_snap = unsafe { Snapshot::new(generations.lease(2), sealed_g1) };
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
        let sealed: &'static [u64] = Box::leak(vec![7, 8, 9].into_boxed_slice());
        // SAFETY: leaked slice, never written after creation.
        let reader_snap = unsafe { Snapshot::new(generations.lease(1), sealed) };
        // SAFETY: leaked slice, never written after creation.
        let module_snap = unsafe { Snapshot::new(generations.lease(2), sealed) };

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
        let sealed: &'static [u64] = Box::leak(vec![3, 4, 5].into_boxed_slice());
        // SAFETY: leaked slice, never written after creation.
        let reader_snap = unsafe { Snapshot::new(generations.lease(1), sealed) };
        // SAFETY: leaked slice, never written after creation.
        let failing_snap = unsafe { Snapshot::new(generations.lease(2), sealed) };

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
