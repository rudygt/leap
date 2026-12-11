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
unsafe impl<T: ?Sized + 'static> Send for Snapshot<T> {}
// SAFETY: as for `Send`: the snapshot only hands out shared borrows of state no thread writes.
unsafe impl<T: ?Sized + 'static> Sync for Snapshot<T> {}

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
}
