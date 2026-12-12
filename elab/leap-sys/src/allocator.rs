//! Mimalloc tuning, a heap of its own for each tier of a lanes build, and page collection.

extern crate libmimalloc_sys;

use std::sync::atomic::{AtomicBool, Ordering};

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct WwRange {
    pub(crate) start: usize,
    pub(crate) end: usize,
    pub(crate) kind: u8,
    pub(crate) _pad: [u8; 7],
}

#[repr(C)]
#[derive(Clone, Copy)]
pub(crate) struct WwFaultEntry {
    pub(crate) page: usize,
    pub(crate) offset_in_page: u16,
    pub(crate) kind: u8,
    pub(crate) nframes: u8,
    pub(crate) phase: u8,
    pub(crate) _pad: [u8; 3],
    pub(crate) frames: [usize; 14],
}

#[repr(C)]
#[derive(Clone, Copy, Default)]
pub(crate) struct WwSummary {
    pub(crate) attempt_id: u64,
    pub(crate) base_addr: usize,
    pub(crate) text_start: usize,
    pub(crate) text_end: usize,
    pub(crate) nranges: usize,
    pub(crate) watched_bytes: usize,
    pub(crate) total_faults: usize,
    pub(crate) recorded: usize,
    pub(crate) overflow_unprotects: usize,
    pub(crate) unexpected_efaults: usize,
    pub(crate) rearm_overflow: bool,
}

// SAFETY: these functions are defined by `allocator.c`, `write_watch.c`, `profile.c`, and `libmimalloc-sys`.
unsafe extern "C" {
    safe fn leap_configure_build_allocator();
    safe fn leap_allocator_prepare_private_heap();
    safe fn leap_allocator_prepare_publish_arena();
    safe fn leap_allocator_seal_publish_for_fork();
    safe fn leap_allocator_publish_epoch() -> u64;
    safe fn leap_allocator_pub_alloc_pages(size: usize) -> *mut u8;
    safe fn leap_allocator_retire_published(addr: usize, size: usize, dedicated_pages: bool);
    safe fn leap_allocator_pub_retired_generations() -> usize;
    safe fn leap_allocator_pub_retired_bytes() -> usize;
    safe fn leap_allocator_pub_swap_owner(owner: u8) -> u16;
    safe fn leap_allocator_pub_or_kind(kind_flag: u8) -> u16;
    safe fn leap_allocator_pub_restore_owner(prev: u16);
    safe fn leap_allocator_pub_census_run(
        out_path: *const libc::c_char,
        phase: *const libc::c_char,
        installed: u64,
        forks: u64,
        active_pids: *const i32,
        n_active_pids: usize,
        do_reachability: bool,
    );
    safe fn leap_allocator_pub_base() -> usize;
    #[cfg(test)]
    safe fn leap_allocator_pub_ded_base() -> usize;
    safe fn leap_allocator_pub_size() -> usize;
    safe fn leap_allocator_pub_used() -> usize;
    safe fn leap_allocator_pub_payload() -> usize;
    safe fn leap_allocator_pub_seal_slack() -> usize;
    safe fn leap_allocator_pub_released() -> usize;
    safe fn leap_allocator_pub_region_stats(out: *mut PubRegionStats);
    safe fn leap_allocator_priv_used() -> usize;
    safe fn leap_allocator_pub_sealed() -> usize;
    pub(crate) safe fn leap_allocator_register_append_region(start: usize, end: usize) -> usize;
    pub(crate) safe fn leap_allocator_advance_append_region(handle: usize, new_sealed_end: usize);
    pub(crate) safe fn leap_allocator_unregister_append_region(handle: usize);
    pub(crate) safe fn leap_allocator_overlaps_append_region(start: usize, end: usize) -> bool;
    pub(crate) safe fn leap_allocator_pub_unsealed_tails(out_lo: *mut usize, out_hi: *mut usize, max: usize) -> usize;
    safe fn leap_allocator_pub_release_simp();
    safe fn leap_allocator_pub_release_inst();
    safe fn leap_allocator_pub_release_views();
    safe fn leap_allocator_pub_drain_reclaimable();
    safe fn leap_allocator_pub_pin_bulk_regions();
    safe fn leap_allocator_lane_start() -> usize;
    safe fn leap_allocator_lane_end() -> usize;
    safe fn leap_allocator_in_publish() -> bool;
    safe fn leap_allocator_before_fork();
    safe fn leap_allocator_after_fork_parent();
    safe fn leap_allocator_after_fork();
    safe fn leap_allocator_join_fresh_heap();
    safe fn leap_allocator_hold_published_pages();
    safe fn leap_allocator_threads_mode() -> bool;
    safe fn leap_allocator_module_arena_new(out_base: *mut usize, out_end: *mut usize) -> bool;
    safe fn leap_allocator_module_arena_enter(base: usize, end: usize);
    safe fn leap_allocator_module_arena_set_mt(base: usize);
    safe fn leap_allocator_module_arena_leave();
    safe fn leap_allocator_module_arena_reset(base: usize, end: usize);
    safe fn leap_allocator_module_arena_destroy(base: usize, end: usize);
    safe fn leap_allocator_module_arena_used(base: usize) -> usize;
    safe fn leap_allocator_proc_heap_enter() -> bool;
    safe fn leap_allocator_proc_heap_leave();
    unsafe fn leap_allocator_check_no_private_words(ptr: *const u8, len: usize);
    safe fn mi_collect(force: bool);
    safe fn leap_allocator_collect_default_heap(force: bool);
    safe fn leap_allocator_getdents64(fd: libc::c_int, buf: *mut u8, len: usize) -> isize;
    safe fn leap_allocator_list_tids(out: *mut i32, max: usize) -> usize;
    safe fn leap_allocator_current_tid() -> i32;
    safe fn leap_allocator_static_tls_bytes() -> usize;
    safe fn leap_allocator_private_start() -> usize;
    safe fn leap_allocator_private_end() -> usize;
    pub(crate) safe fn leap_allocator_dontfork_meta_ranges(out_lo: *mut usize, out_hi: *mut usize, max: usize) -> usize;
    safe fn leap_allocator_set_zygote_default_private();
    safe fn leap_allocator_set_zygote_default_shared();
    safe fn leap_allocator_swap_private() -> u8;
    safe fn leap_allocator_swap_shared() -> u8;
    safe fn leap_allocator_swap_dense() -> u8;
    safe fn leap_allocator_swap_dedicated_pages() -> u8;
    safe fn leap_allocator_swap_ephemeral() -> u8;
    safe fn leap_allocator_swap_simp() -> u8;
    safe fn leap_allocator_swap_inst() -> u8;
    safe fn leap_allocator_swap_views() -> u8;
    safe fn leap_allocator_set_shared_addr_space(on: bool);
    safe fn leap_allocator_set_oldest_reader_epoch(epoch: u64);
    safe fn leap_allocator_oldest_reader_epoch() -> u64;
    safe fn leap_allocator_restore_mode(prev: u8);
    safe fn leap_allocator_spawn_raw_thread(entry: extern "C" fn(usize), arg: usize, stack_size: usize, detached: bool) -> usize;
    safe fn leap_allocator_join_raw_thread(handle: usize);
    safe fn leap_profile_after_fork();
    safe fn leap_profile_flush();
    pub(crate) safe fn leap_ww_register_current_thread();
    pub(crate) safe fn leap_ww_init_state(text_start: usize, text_end: usize);
    pub(crate) safe fn leap_ww_next_attempt_id() -> u64;
    pub(crate) safe fn leap_ww_collect_thread_exclusions(out_lo: *mut usize, out_hi: *mut usize, max: usize) -> usize;
    pub(crate) safe fn leap_ww_is_active() -> bool;
    pub(crate) safe fn leap_ww_nranges() -> usize;
    pub(crate) safe fn leap_ww_base_nranges() -> usize;
    pub(crate) safe fn leap_ww_claim_logged_init() -> bool;
    pub(crate) safe fn leap_ww_copy_ranges(out: *mut WwRange, max: usize) -> usize;
    pub(crate) safe fn leap_ww_set_base_ranges(ranges: *const WwRange, count: usize, watched_bytes: usize);
    pub(crate) safe fn leap_ww_rearm_zygote_dirty();
    pub(crate) safe fn leap_ww_arm_zygote_base_if_inactive();
    pub(crate) safe fn leap_ww_install_ranges_and_arm(
        merged: *const WwRange, merged_count: usize, watched_bytes: usize,
        cur_pub_sealed: usize, watch_zygote: bool, use_base: bool,
        newly_found: *const WwRange, newly_count: usize,
    );
    pub(crate) safe fn leap_ww_on_fork_child_early();
    pub(crate) safe fn leap_ww_in_child_reset(attempt_id: u64, watch_lane: bool);
    pub(crate) safe fn leap_ww_arm_lane();
    pub(crate) safe fn leap_ww_arm_zygote(use_base: bool);
    pub(crate) safe fn leap_ww_disarm();
    pub(crate) safe fn leap_ww_set_phase(phase: u8);
    pub(crate) safe fn leap_ww_note_unexpected_efault();
    pub(crate) safe fn leap_ww_handle_segv(addr: usize, context: *const libc::c_void) -> bool;
    pub(crate) safe fn leap_ww_finish_snapshot(out: *mut WwSummary) -> bool;
    pub(crate) safe fn leap_ww_get_entry(idx: usize, out: *mut WwFaultEntry) -> bool;
    pub(crate) safe fn leap_ww_format_dladdr(ip: usize, buf: *mut u8, cap: usize) -> usize;
    #[cfg(test)]
    pub(crate) safe fn leap_ww_total_faults() -> usize;
    #[cfg(test)]
    pub(crate) safe fn leap_ww_install_test_segv_handler();
    #[cfg(test)]
    pub(crate) safe fn leap_allocator_pub_alloc(size: usize, align: usize) -> *mut u8;
    #[cfg(test)]
    pub(crate) safe fn leap_allocator_test_write_u64(addr: usize, val: u64);
    #[cfg(test)]
    pub(crate) safe fn leap_allocator_test_read_u64(addr: usize) -> u64;
}

/// In a build instrumented for profile-guided optimisation, start a forked child's own profile counts; nothing
/// otherwise (`profile.c`).
pub fn profile_after_fork() {
    leap_profile_after_fork();
}

/// In a build instrumented for profile-guided optimisation, write this process's profile counts now (before an exit
/// that runs no exit handlers); nothing otherwise (`profile.c`).
pub fn profile_flush() {
    leap_profile_flush();
}

static BASE_FROZEN: AtomicBool = AtomicBool::new(false);
static ZYGOTE_ROUTING: AtomicBool = AtomicBool::new(false);
static IN_FORKED_LANE: AtomicBool = AtomicBool::new(false);
static PRIV_BASE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static PRIV_SIZE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static OLD_PRIV_BASE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static OLD_PRIV_END: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static PUB_BASE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static PUB_SIZE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static LANE_BASE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
static LANE_SIZE: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

thread_local! {
    /// The module arena the current thread allocates from ([`ModuleArena::enter`]): `(base, end)`, or zeros on a thread
    /// that works for no module.
    static MODULE_ARENA: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
    /// True only on the publisher thread while routing through `priv_arena`/`pub_arena` (`freeze_base`..`after_fork`).
    static TLS_ZYGOTE_ROUTING: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// True in a forked lane or inside a module thread's arena (`after_fork` or `ModuleArena::enter`).
    static TLS_IN_LANE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    /// `(base, size)` of the current forked lane or module thread arena for 2-instruction `is_lane_ptr`.
    static TLS_LANE_RANGE: std::cell::Cell<(usize, usize)> = const { std::cell::Cell::new((0, 0)) };
    /// File mappings opened by threads working for the current module, unmapped in [`ModuleArena::drop`].
    static MODULE_MAPPINGS: std::cell::RefCell<Option<std::sync::Arc<std::sync::Mutex<Vec<(usize, usize)>>>>> =
        const { std::cell::RefCell::new(None) };
}

/// Whether the current thread works for a module of a build that builds modules on threads ([`ModuleArena::enter`]).
/// Such a thread reads the publisher's sealed state as a forked lane reads what it inherited: it neither routes to the
/// publisher's arenas nor copies on epoch.
#[inline(always)]
pub fn in_module_thread() -> bool {
    MODULE_ARENA.with(|a| a.get().0 != 0)
}

/// A module thread freeing the publisher's private `addr`: a stale pointer, reported with the stack that freed it.
// SAFETY: symbol name is unique to `leap-sys` and matches the `extern` declaration in `allocator.c:816`.
#[unsafe(no_mangle)]
extern "C" fn leap_allocator_module_free_foreign_report(addr: usize) {
    eprintln!("leap: a module thread frees the publisher's private {addr:#x}\n{}", std::backtrace::Backtrace::force_capture());
    std::process::abort();
}

/// From now on, publish-arena pages are kept when released ([`pub_release_pages`]): threads of this process read sealed
/// generations, which a page the publisher no longer reaches may still belong to. Reclamation of retired storage is
/// what replaces the release.
pub fn hold_published_pages() {
    leap_allocator_hold_published_pages();
}

/// Whether this process is running a threaded build (`LEAP_BUILD_THREADS`).
pub fn threads_mode() -> bool {
    leap_allocator_threads_mode()
}

/// A module's arena: every allocation of the threads that work for the module, unmapped whole when it is dropped,
/// which is after those threads have been joined (their thread-local destructors may still read it).
pub struct ModuleArena {
    base: usize,
    end: usize,
    /// The threads in the arena now.
    threads: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    /// File mappings opened by threads working for this module, unmapped after all threads join.
    mappings: std::sync::Arc<std::sync::Mutex<Vec<(usize, usize)>>>,
}

const MAX_POOLED_MODULE_ARENAS: usize = 8;

static MODULE_ARENA_POOL: std::sync::Mutex<Vec<ModuleArena>> = std::sync::Mutex::new(Vec::new());

/// Unmap every pooled [`ModuleArena`] (called at build end so process mappings stay flat).
pub fn drain_module_arena_pool() {
    let drained = {
        let _host = enter_process_heap();
        let mut pool = MODULE_ARENA_POOL.lock().unwrap_or_else(|e| e.into_inner());
        std::mem::take(&mut *pool)
    };
    drop(drained);
}

impl ModuleArena {
    pub fn new() -> std::io::Result<Self> {
        let (mut base, mut end) = (0usize, 0usize);
        if !leap_allocator_module_arena_new(&mut base, &mut end) {
            return Err(std::io::Error::other("reserving a module arena"));
        }
        let _host = enter_process_heap();
        Ok(Self { base, end, threads: Default::default(), mappings: Default::default() })
    }

    /// Acquire a clean module arena, reusing a reset arena from the pool when available to avoid
    /// per-module 4 GiB `mmap`/`munmap` TLB shootdowns.
    pub fn acquire() -> std::io::Result<Self> {
        let pooled = {
            let _host = enter_process_heap();
            MODULE_ARENA_POOL.lock().unwrap_or_else(|e| e.into_inner()).pop()
        };
        match pooled {
            Some(arena) => Ok(arena),
            None => Self::new(),
        }
    }

    /// Recycle a finished module's arena after its thread has been joined. Unmaps any module file
    /// mappings, resets the slab metadata while keeping a 16 MiB warm prefix, and returns the arena
    /// to the pool (or unmaps it if the pool is full or another reference remains).
    pub fn recycle(arena: std::sync::Arc<Self>) {
        let Ok(mut arena) = std::sync::Arc::try_unwrap(arena) else {
            return;
        };
        assert_eq!(arena.threads.load(Ordering::Acquire), 0, "a module arena recycled while a thread allocates from it");
        arena.unmap_recorded_mappings();
        leap_allocator_module_arena_reset(arena.base, arena.end);
        let _host = enter_process_heap();
        let mut pool = MODULE_ARENA_POOL.lock().unwrap_or_else(|e| e.into_inner());
        if pool.len() < MAX_POOLED_MODULE_ARENAS {
            pool.push(arena);
        }
    }

    fn unmap_recorded_mappings(&mut self) {
        let mappings = std::mem::take(&mut *self.mappings.lock().expect("module mappings"));
        for (begin, size) in mappings {
            // SAFETY: every `(begin, size)` was recorded by a thread of this module via `record_module_mapping`
            // and is unmapped once here after all threads of the module have exited and run TLS destructors.
            unsafe { libc::munmap(begin as *mut libc::c_void, size); }
        }
    }

    /// Switch this module arena to locked multi-threaded mode before a second thread enters it.
    pub fn mark_multithreaded(&self) {
        leap_allocator_module_arena_set_mt(self.base);
    }

    /// The calling thread allocates from this arena and works for its module until the guard is dropped.
    pub fn enter(&self) -> ModuleArenaGuard {
        if self.threads.fetch_add(1, Ordering::AcqRel) > 0 {
            leap_allocator_module_arena_set_mt(self.base);
        }
        let mappings = {
            let _host = enter_process_heap();
            self.mappings.clone()
        };
        leap_allocator_module_arena_enter(self.base, self.end);
        MODULE_ARENA.with(|a| a.set((self.base, self.end)));
        TLS_LANE_RANGE.with(|r| r.set((self.base, self.end - self.base)));
        TLS_IN_LANE.with(|l| l.set(true));
        MODULE_MAPPINGS.with(|m| {
            let prev = m.borrow_mut().replace(mappings);
            assert!(prev.is_none(), "a thread enters a module arena while in one");
        });
        ModuleArenaGuard { threads: self.threads.clone(), _thread: std::marker::PhantomData }
    }

    /// Run `f` inside this arena, catching any unwind before leaving the arena so libunwind's
    /// exception object and panic payload are freed into this arena rather than across threads.
    /// Any caught panic message is copied onto the process heap before returning `Err`.
    pub fn run_catching<R>(&self, f: impl FnOnce() -> R) -> Result<R, String> {
        match self.run_catching_outcome(f) {
            ModuleOutcome::Ok(v) => Ok(v),
            ModuleOutcome::Exit(code) => Err({
                let _host = enter_process_heap();
                format!("module thread exited with code {code}")
            }),
            ModuleOutcome::Panic(msg) => Err(msg),
        }
    }

    pub fn run_catching_outcome<R>(&self, f: impl FnOnce() -> R) -> ModuleOutcome<R> {
        let _in = self.enter();
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)) {
            Ok(v) => ModuleOutcome::Ok(v),
            Err(payload) => {
                if let Some(&ModuleThreadExit(code)) = payload.downcast_ref::<ModuleThreadExit>() {
                    drop(payload);
                    return ModuleOutcome::Exit(code);
                }
                let msg = {
                    let _host = enter_process_heap();
                    if let Some(s) = payload.downcast_ref::<&str>() {
                        (*s).to_string()
                    } else if let Some(s) = payload.downcast_ref::<String>() {
                        s.clone()
                    } else {
                        String::from("module thread panicked")
                    }
                };
                drop(payload);
                ModuleOutcome::Panic(msg)
            }
        }
    }

    /// Bytes the arena handed out so far, freed ones included.
    pub fn used(&self) -> usize { leap_allocator_module_arena_used(self.base) }

    /// Whether `ptr` lies in this arena.
    pub fn contains(&self, ptr: *const u8) -> bool { (ptr as usize).wrapping_sub(self.base) < self.end - self.base }
}

impl Drop for ModuleArena {
    fn drop(&mut self) {
        assert_eq!(self.threads.load(Ordering::Acquire), 0, "a module arena dropped while a thread allocates from it");
        self.unmap_recorded_mappings();
        leap_allocator_module_arena_destroy(self.base, self.end);
    }
}

/// Record a file mapping `(begin, size)` created on a thread of the current module so [`ModuleArena::drop`]
/// unmaps it once every thread of the module has exited and run its thread-local destructors.
///
/// # Safety
/// `(begin, size)` must be a live mapping owned exclusively by this module and unmapped nowhere else.
pub unsafe fn record_module_mapping(begin: usize, size: usize) {
    let _host = enter_process_heap();
    MODULE_MAPPINGS.with(|m| {
        if let Some(list) = m.borrow().as_ref() {
            list.lock().expect("module mappings").push((begin, size));
        }
    });
}

/// A thread's stay in a module arena ([`ModuleArena::enter`]).
pub struct ModuleArenaGuard {
    threads: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    _thread: std::marker::PhantomData<*mut ()>,
}

impl Drop for ModuleArenaGuard {
    fn drop(&mut self) {
        MODULE_MAPPINGS.with(|m| {
            let _host = enter_process_heap();
            *m.borrow_mut() = None;
        });
        MODULE_ARENA.with(|a| a.set((0, 0)));
        TLS_LANE_RANGE.with(|r| r.set((LANE_BASE.load(Ordering::Relaxed), LANE_SIZE.load(Ordering::Relaxed))));
        TLS_IN_LANE.with(|l| l.set(IN_FORKED_LANE.load(Ordering::Relaxed)));
        leap_allocator_module_arena_leave();
        self.threads.fetch_sub(1, Ordering::AcqRel);
    }
}

/// Temporarily route allocations to the dedicated process-shared slab (`proc_arena`, separate from the
/// publisher-private `priv_arena`) while mutating process-global tables or calling `dlopen`.
/// `in_module_thread()` stays unchanged while held; nestable.
pub struct ProcessHeapGuard {
    active: bool,
    _thread: std::marker::PhantomData<*mut ()>,
}

pub fn enter_process_heap() -> ProcessHeapGuard {
    let active = leap_allocator_proc_heap_enter();
    ProcessHeapGuard { active, _thread: std::marker::PhantomData }
}

impl Drop for ProcessHeapGuard {
    fn drop(&mut self) {
        if self.active {
            leap_allocator_proc_heap_leave();
        }
    }
}

/// Conservative scan of initialized words in `words` in every build: aborts if any word falls inside the
/// publisher's private arena `[priv_base, priv_end)`.
pub fn check_no_private_words(words: &[usize]) {
    // SAFETY: `words` is a valid aligned slice of `words.len() * size_of::<usize>()` initialized bytes.
    unsafe { leap_allocator_check_no_private_words(words.as_ptr() as *const u8, std::mem::size_of_val(words)) };
}

/// The `MADV_DONTFORK` user-slice span of the zygote's private heap: never mapped by any forked lane.
pub fn private_arena() -> (usize, usize) {
    (leap_allocator_private_start(), leap_allocator_private_end())
}

/// The old zygote-private `PROT_NONE` guard span recorded in a forked lane for root validation.
pub fn old_private_arena() -> (usize, usize) {
    (OLD_PRIV_BASE.load(Ordering::Acquire), OLD_PRIV_END.load(Ordering::Acquire))
}

/// The zygote's publish arena as `(base, sealed_end, arena_end)`.
/// `[base, sealed_end)` is the sealed dense region; `[sealed_end, ded_base)` and
/// `[ded_sealed, arena_end)` are the unsealed tails available for future zygote publishes.
pub fn publish_arena_bounds() -> (usize, usize, usize) {
    let base = leap_allocator_pub_base();
    if base == 0 {
        return (0, 0, 0);
    }
    let sealed = leap_allocator_pub_sealed();
    let end = base.saturating_add(leap_allocator_pub_size());
    (base, sealed, end)
}

/// Per-region cursor, live-byte, and released-byte counters across the six publish sub-regions.
#[repr(C)]
#[derive(Clone, Copy, Debug, Default)]
pub struct PubRegionStats {
    pub dense_used: usize,
    pub ded_used: usize,
    pub ded_released: usize,
    pub eph_used: usize,
    pub eph_live: usize,
    pub eph_released: usize,
    pub simp_used: usize,
    pub simp_released: usize,
    pub inst_used: usize,
    pub inst_released: usize,
    pub views_used: usize,
    pub views_released: usize,
    pub bulk_pins: usize,
    pub priv_small_live: usize,
    pub priv_small_chunks_bytes: usize,
    pub priv_large_bytes: usize,
    pub priv_large_by_owner: [usize; 16],
}

/// Snapshot of per-region publish cursor, live-byte, and released-byte counters.
pub fn pub_region_stats() -> PubRegionStats {
    let mut out = PubRegionStats::default();
    leap_allocator_pub_region_stats(&mut out);
    out
}

/// Whether this process is a zygote that froze its base ([`freeze_base`]).
pub fn base_frozen() -> bool {
    BASE_FROZEN.load(Ordering::Relaxed)
}

/// Tune mimalloc's purge delay for build, kernel, and LSP processes.
pub fn configure_build_allocator() {
    leap_configure_build_allocator();
}

/// Right before `fork()` in the zygote: switch off the `MADV_DONTFORK` private theap so the child inherits
/// a mapped default theap. Pair with [`after_fork_parent`] in the parent.
pub fn before_fork() {
    leap_allocator_before_fork();
}

/// Right after `fork()` in the parent zygote: restore the pre-fork default theap.
pub fn after_fork_parent() {
    leap_allocator_after_fork_parent();
}

/// In a forked child: the calling thread allocates from a heap in an arena of its own (the one its parent prepared,
/// [`freeze_base`], or a fresh one), so that what it allocates does not copy the pages it inherited.
pub fn after_fork() {
    let old_lo = PRIV_BASE.swap(0, Ordering::AcqRel);
    let old_sz = PRIV_SIZE.swap(0, Ordering::AcqRel);
    OLD_PRIV_BASE.store(old_lo, Ordering::Release);
    OLD_PRIV_END.store(old_lo.saturating_add(old_sz), Ordering::Release);
    ZYGOTE_ROUTING.store(false, Ordering::Relaxed);
    TLS_ZYGOTE_ROUTING.with(|z| z.set(false));
    leap_allocator_after_fork();
    let llo = leap_allocator_lane_start();
    let lhi = leap_allocator_lane_end();
    assert!(llo != 0 && lhi > llo, "post-fork lane arena reservation failed");
    LANE_BASE.store(llo, Ordering::Release);
    LANE_SIZE.store(lhi - llo, Ordering::Release);
    TLS_LANE_RANGE.with(|r| r.set((llo, lhi - llo)));
    IN_FORKED_LANE.store(true, Ordering::Release);
    TLS_IN_LANE.with(|l| l.set(true));
}

/// In the zygote, once, on the thread that forks its lanes, before the first fork: what it allocated so far is the
/// base its lanes share. Prepares the `MADV_DONTFORK` private arena and the append-only publish arena.
pub fn freeze_base() {
    assert!(!BASE_FROZEN.swap(true, Ordering::Relaxed), "the base is frozen once");
    leap_allocator_prepare_private_heap();
    leap_allocator_prepare_publish_arena();
    let priv_lo = leap_allocator_private_start();
    let priv_hi = leap_allocator_private_end();
    assert!(priv_lo != 0 && priv_hi > priv_lo, "zygote private arena reservation failed");
    let pub_lo = leap_allocator_pub_base();
    let pub_sz = leap_allocator_pub_size();
    assert!(pub_lo != 0 && pub_sz > 0, "zygote publish arena reservation failed");
    PRIV_BASE.store(priv_lo, Ordering::Release);
    PRIV_SIZE.store(priv_hi - priv_lo, Ordering::Release);
    PUB_BASE.store(pub_lo, Ordering::Release);
    PUB_SIZE.store(pub_sz, Ordering::Release);
    ZYGOTE_ROUTING.store(true, Ordering::Release);
    TLS_ZYGOTE_ROUTING.with(|z| z.set(true));
}

/// Seal the publish arena's current tail page before `fork()` so future publishes allocate on fresh pages.
pub fn seal_publish_for_fork() {
    leap_allocator_seal_publish_for_fork();
}

/// Monotonic fork epoch for the zygote's publish arena (stored in `MADV_DONTFORK` `PrivState`).
#[inline(always)]
pub fn publish_epoch() -> u64 {
    leap_allocator_publish_epoch()
}

/// List numeric thread IDs from `/proc/self/task` without heap/mimalloc allocations.
pub fn list_process_tids(buf: &mut [i32]) -> usize {
    leap_allocator_list_tids(buf.as_mut_ptr(), buf.len())
}

/// Current Linux thread ID (`gettid`) without heap allocations.
pub fn current_tid() -> i32 {
    leap_allocator_current_tid()
}

/// Exact static TLS bytes across loaded ELF objects (`PT_TLS` `p_memsz`, rounded up to 4 KiB).
pub fn static_tls_bytes() -> usize {
    leap_allocator_static_tls_bytes()
}

/// Whether allocations on the current thread are currently routed to the zygote's publish arena.
#[inline(always)]
pub fn in_publish_mode() -> bool {
    zygote_routing() && leap_allocator_in_publish()
}

/// Bytes consumed so far in the append-only publish arena.
pub fn pub_used_bytes() -> usize {
    leap_allocator_pub_used()
}

/// Requested payload bytes allocated in the publish arena (excluding alignment/header/seal slack).
pub fn pub_payload_bytes() -> usize {
    leap_allocator_pub_payload()
}

/// Cumulative bytes abandoned to 4 KiB page sealing before forks in the publish arena.
pub fn pub_seal_slack_bytes() -> usize {
    leap_allocator_pub_seal_slack()
}

/// Cumulative dedicated publish-arena bytes released via `MADV_DONTNEED` + `PROT_NONE`.
pub fn pub_released_bytes() -> usize {
    leap_allocator_pub_released()
}

/// Whether `LEAP_PUB_TRACE` diagnostic logging is enabled (cached once before `freeze_base()`).
pub fn pub_trace() -> bool {
    static TRACE: std::sync::OnceLock<bool> = std::sync::OnceLock::new();
    *TRACE.get_or_init(|| std::env::var_os("LEAP_PUB_TRACE").is_some())
}

/// Allocate dedicated whole 4 KiB pages in `pub_arena` that can later be retired with
/// [`retire_published_generation`] (`dedicated_pages = true`).
pub fn pub_alloc_pages(size: usize) -> *mut u8 {
    leap_allocator_pub_alloc_pages(size)
}

/// Retire a superseded published generation (`addr`, `len` bytes) after removing it from current
/// lookup (plan.md §4). Preserves storage reachable by older snapshots and live readers; when
/// `dedicated_pages` is true for a page-aligned exclusive range unreachable from all zygote roots,
/// immediately releases its physical pages back to the OS.
#[inline(always)]
pub fn retire_published_generation(addr: usize, len: usize, dedicated_pages: bool) {
    if zygote_routing() && len > 0 {
        leap_allocator_retire_published(addr, len, dedicated_pages);
    }
}

/// Convenience wrapper for retiring a superseded published value `T`.
#[inline(always)]
pub fn retire_published<T>(ptr: *const T, dedicated_pages: bool) {
    retire_published_generation(ptr as usize, std::mem::size_of::<T>(), dedicated_pages);
}

/// Convenience wrapper for retiring a superseded published slice `&[T]`.
#[inline(always)]
pub fn retire_published_slice<T>(slice: &[T], dedicated_pages: bool) {
    retire_published_generation(slice.as_ptr() as usize, std::mem::size_of_val(slice), dedicated_pages);
}

/// Number of superseded published generations retired so far in this zygote.
pub fn pub_retired_generations() -> usize {
    leap_allocator_pub_retired_generations()
}

/// Cumulative bytes of superseded published generations retired so far in this zygote.
pub fn pub_retired_bytes() -> usize {
    leap_allocator_pub_retired_bytes()
}

/// Owner scope IDs for `LEAP_PUB_CENSUS` attribution (`0 = unknown` is tracked explicitly).
pub const PUB_OWNER_FREEZE_BASE: u8 = 1;
pub const PUB_OWNER_RESTORE_ENTER: u8 = 2;
pub const PUB_OWNER_RESTORE_ENTRIES: u8 = 3;
pub const PUB_OWNER_RESTORE_CONSTS: u8 = 4;
pub const PUB_OWNER_RESTORE_KERNEL: u8 = 5;
pub const PUB_OWNER_RESTORE_RECORDS: u8 = 6;
pub const PUB_OWNER_RESTORE_WARM: u8 = 7;
pub const PUB_OWNER_COMPILE_MODULE: u8 = 8;
pub const PUB_OWNER_INFO_PREPARE: u8 = 9;
pub const PUB_OWNER_ABSORB_LEARNED: u8 = 10;
pub const PUB_OWNER_FORK_SEAL: u8 = 11;

/// Allocation-mechanism flags OR'd into the high byte of the census owner tag.
pub const PUB_KIND_THAW: u8 = 0x01;
pub const PUB_KIND_EPOCH: u8 = 0x02;
pub const PUB_KIND_CLONE: u8 = 0x04;

/// RAII guard restoring the previous `pub_arena` census owner/kind tag on drop.
pub struct PubOwnerGuard(u16);

impl Drop for PubOwnerGuard {
    #[inline(always)]
    fn drop(&mut self) {
        leap_allocator_pub_restore_owner(self.0);
    }
}

/// Tag `pub_arena` allocations in the current dynamic scope with subsystem `owner`.
#[inline(always)]
pub fn enter_pub_owner(owner: u8) -> PubOwnerGuard {
    PubOwnerGuard(leap_allocator_pub_swap_owner(owner))
}

/// Tag `pub_arena` allocations in the current dynamic scope with allocation-kind bit `flag`.
#[inline(always)]
pub fn enter_pub_kind(flag: u8) -> PubOwnerGuard {
    PubOwnerGuard(leap_allocator_pub_or_kind(flag))
}

/// Run the zygote byte census (`LEAP_PUB_CENSUS`, plan.md §4) and append one JSON record to `out_path`.
pub fn pub_census_run(
    out_path: &std::path::Path,
    phase: &str,
    installed: u64,
    forks: u64,
    active_pids: &[i32],
    do_reachability: bool,
) {
    use std::os::unix::ffi::OsStrExt;
    let Ok(c_out) = std::ffi::CString::new(out_path.as_os_str().as_bytes()) else { return };
    let Ok(c_phase) = std::ffi::CString::new(phase) else { return };
    leap_allocator_pub_census_run(
        c_out.as_ptr(),
        c_phase.as_ptr(),
        installed,
        forks,
        active_pids.as_ptr(),
        active_pids.len(),
        do_reachability,
    );
}

/// High-water address of the publish arena sealed before the last `fork()` (pages below are read-only).
#[inline(always)]
pub fn pub_sealed() -> usize {
    leap_allocator_pub_sealed()
}

/// Whether this process is a frozen zygote routing allocations through `priv_arena`/`pub_arena`.
#[inline(always)]
pub fn zygote_routing() -> bool {
    TLS_ZYGOTE_ROUTING.with(|z| z.get())
}

/// Whether this process is a forked lane routing allocations through its own post-fork `lane_arena`.
#[inline(always)]
pub fn in_forked_lane() -> bool {
    TLS_IN_LANE.with(|l| l.get()) || IN_FORKED_LANE.load(Ordering::Relaxed)
}

/// Fast-path check whether `ptr` belongs to the forked lane's post-fork `lane_arena`, or to the current module thread's
/// arena.
#[inline(always)]
pub fn is_lane_ptr(ptr: *const u8) -> bool {
    let (base, size) = TLS_LANE_RANGE.with(|r| r.get());
    if base != 0 {
        return (ptr as usize).wrapping_sub(base) < size;
    }
    let gbase = LANE_BASE.load(Ordering::Relaxed);
    gbase != 0 && (ptr as usize).wrapping_sub(gbase) < LANE_SIZE.load(Ordering::Relaxed)
}

/// Fast-path check whether `ptr` belongs to the `MADV_DONTFORK` zygote-private arena.
#[inline(always)]
pub fn is_priv_ptr(ptr: *const u8) -> bool {
    let base = PRIV_BASE.load(Ordering::Relaxed);
    let size = PRIV_SIZE.load(Ordering::Relaxed);
    base != 0 && (ptr as usize).wrapping_sub(base) < size
}

/// Fast-path check whether `ptr` lies in the pre-fork zygote-private `PROT_NONE` range (in a lane).
#[inline(always)]
pub fn is_old_priv_ptr(ptr: *const u8) -> bool {
    let lo = OLD_PRIV_BASE.load(Ordering::Relaxed);
    let hi = OLD_PRIV_END.load(Ordering::Relaxed);
    let a = ptr as usize;
    lo != 0 && a >= lo && a < hi
}

/// Bytes consumed from the zygote-private arena (`MADV_DONTFORK`).
pub fn priv_used_bytes() -> usize {
    leap_allocator_priv_used()
}

/// Fast-path check whether `ptr` belongs to the append-only publish arena.
#[inline(always)]
pub fn is_pub_ptr(ptr: *const u8) -> bool {
    let base = PUB_BASE.load(Ordering::Relaxed);
    let size = PUB_SIZE.load(Ordering::Relaxed);
    base != 0 && (ptr as usize).wrapping_sub(base) < size
}

/// Switch the zygote's default heap to its `MADV_DONTFORK` private heap (for supervisor state and scratch).
pub fn set_zygote_default_private() {
    leap_allocator_set_zygote_default_private();
}

/// Restore the zygote's default heap to its inheritable shared heap.
pub fn set_zygote_default_shared() {
    leap_allocator_set_zygote_default_shared();
}

/// Temporarily route allocations to the zygote's `MADV_DONTFORK` private heap or publish arena;
/// restores the previous routing mode on drop (unlimited nesting depth, thread-bound `!Send`).
pub struct ZygoteHeapGuard(u8, std::marker::PhantomData<*mut ()>);

impl Drop for ZygoteHeapGuard {
    #[inline]
    fn drop(&mut self) {
        leap_allocator_restore_mode(self.0);
    }
}

/// Route allocations on the current thread to the zygote's `MADV_DONTFORK` private heap until dropped.
#[inline]
pub fn enter_zygote_private() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_private(), std::marker::PhantomData)
}

/// Route allocations on the current thread to the zygote's publish arena (inheriting any active
/// scoped reclaimable sub-region `pub_eph`/`pub_simp`/`pub_inst`/`pub_views`) until dropped.
#[inline]
pub fn enter_zygote_shared() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_shared(), std::marker::PhantomData)
}

/// Force allocations on the current thread to the immortal 2 MiB THP `pub_dense` sub-region even
/// when nested inside a scoped reclaimable sub-region (`pub_simp` / `pub_inst` / `pub_views`).
#[inline]
pub fn enter_zygote_dense() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_dense(), std::marker::PhantomData)
}

/// Enable or disable shared-address-space epoch gating (M2a) for published-memory reclamation.
pub fn set_shared_addr_space(on: bool) {
    leap_allocator_set_shared_addr_space(on);
}

/// Advance the oldest live reader epoch for M2a shared-address-space reclamation.
pub fn set_oldest_reader_epoch(epoch: u64) {
    leap_allocator_set_oldest_reader_epoch(epoch);
}

pub fn oldest_reader_epoch() -> u64 {
    leap_allocator_oldest_reader_epoch()
}

/// Like [`enter_zygote_shared`], placing allocations of at least 4 KiB on dedicated whole pages
/// and smaller allocations in the per-page live-counted ephemeral publish region, so
/// [`retire_published_generation`] with `dedicated_pages = true` can release them back to the OS
/// once the exclusive zygote owner replaces the generation.
#[inline]
pub fn enter_zygote_dedicated_pages() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_dedicated_pages(), std::marker::PhantomData)
}

/// Route allocations on the current thread to the per-4KiB-page live-counted ephemeral publish
/// region (`pub_eph`) until dropped.
#[inline]
pub fn enter_zygote_ephemeral() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_ephemeral(), std::marker::PhantomData)
}

/// Route `Info::simp_data` allocations to the bulk-reclaimable `pub_simp` region until dropped.
#[inline]
pub fn enter_zygote_simp() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_simp(), std::marker::PhantomData)
}

/// Route `Info::inst_trie` overlay allocations to the bulk-reclaimable `pub_inst` region until dropped.
#[inline]
pub fn enter_zygote_inst() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_inst(), std::marker::PhantomData)
}

/// Route `Views::project_views` checkpoint allocations to the bulk-reclaimable `pub_views` region until dropped.
#[inline]
pub fn enter_zygote_views() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_views(), std::marker::PhantomData)
}

/// Bulk-reclaim all previously allocated `pub_simp` pages (`MADV_DONTNEED` + `PROT_NONE`) after
/// `finish_async_restage_simp` replaces `Info::simp_data` with a flat mapped `simp-N.bin`.
pub fn pub_release_simp() {
    if zygote_routing() {
        leap_allocator_pub_release_simp();
    }
}

/// Bulk-reclaim all previously allocated `pub_inst` pages (`MADV_DONTNEED` + `PROT_NONE`) after
/// `finish_async_restage_inst` replaces `Info::inst_trie` with a flat mapped `inst-N.bin`.
pub fn pub_release_inst() {
    if zygote_routing() {
        leap_allocator_pub_release_inst();
    }
}

/// Bulk-reclaim all previously allocated `pub_views` pages (`MADV_DONTNEED` + `PROT_NONE`) after
/// `Views::project_views` clears its cached project checkpoints.
pub fn pub_release_views() {
    if zygote_routing() {
        leap_allocator_pub_release_views();
    }
}

/// Drain any deferred epoch-gated published retirements whose retire epoch is strictly older than
/// the oldest active reader epoch.
pub fn pub_drain_reclaimable() {
    if zygote_routing() {
        leap_allocator_pub_drain_reclaimable();
    }
}

/// Pin current prefixes of `pub_simp`, `pub_inst`, and `pub_views` when a kept zygote context
/// (`CtxRef::Kept`) captures `Info` for the process lifetime.
pub fn pub_pin_bulk_regions() {
    if zygote_routing() {
        leap_allocator_pub_pin_bulk_regions();
    }
}

/// At the start of a thread of a forked child or of a zygote with a frozen base, before the thread allocates: it
/// allocates from the heap the process's forking thread does ([`after_fork`], [`freeze_base`]). In any other process
/// it changes nothing.
pub fn join_fresh_heap() {
    leap_allocator_join_fresh_heap();
}

/// Return freed allocator pages to the OS (`mi_collect`).
pub fn collect(force: bool) {
    if zygote_routing() || in_forked_lane() {
        return;
    }
    mi_collect(force);
}

/// Return the calling thread's freed pages of its current heap to the OS.
pub fn collect_default_heap(force: bool) {
    leap_allocator_collect_default_heap(force);
}

/// Read directory entry names (excluding `.` and `..`) using `getdents64` into a Rust `Vec<u8>`,
/// avoiding `libc::opendir`'s internal `malloc` (which bypasses Rust's `GlobalAlloc` in a frozen zygote).
pub fn read_dir_names(dir: &std::path::Path) -> std::io::Result<Vec<std::ffi::OsString>> {
    use std::os::fd::AsRawFd;
    use std::os::unix::ffi::OsStringExt;
    use std::os::unix::fs::OpenOptionsExt;
    let f = std::fs::OpenOptions::new()
        .read(true)
        .custom_flags(libc::O_DIRECTORY | libc::O_CLOEXEC)
        .open(dir)?;
    let fd = f.as_raw_fd();
    let mut buf = [0u8; 4096];
    let mut out = Vec::new();
    loop {
        let n = leap_allocator_getdents64(fd, buf.as_mut_ptr(), buf.len());
        if n < 0 {
            return Err(std::io::Error::last_os_error());
        }
        if n == 0 {
            break;
        }
        let mut off = 0usize;
        let end = n as usize;
        while off + 19 <= end {
            let reclen = u16::from_ne_bytes([buf[off + 16], buf[off + 17]]) as usize;
            if reclen < 19 || off + reclen > end {
                break;
            }
            let name_slice = &buf[off + 19..off + reclen];
            let nul = name_slice.iter().position(|&b| b == 0).unwrap_or(name_slice.len());
            let name = &name_slice[..nul];
            if name != b"." && name != b".." {
                out.push(std::ffi::OsString::from_vec(name.to_vec()));
            }
            off += reclen;
        }
    }
    Ok(out)
}

static RAW_THREADS: std::sync::Mutex<Vec<Option<Box<dyn FnOnce() + Send + 'static>>>> =
    std::sync::Mutex::new(Vec::new());

extern "C" fn raw_thread_trampoline(id: usize) {
    let f = {
        let mut slots = RAW_THREADS.lock().unwrap_or_else(|e| e.into_inner());
        slots.get_mut(id).and_then(Option::take)
    };
    if let Some(f) = f {
        f();
    }
}

fn stash_raw_thread(f: Box<dyn FnOnce() + Send + 'static>) -> usize {
    let mut slots = RAW_THREADS.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(idx) = slots.iter().position(Option::is_none) {
        slots[idx] = Some(f);
        idx
    } else {
        let idx = slots.len();
        slots.push(Some(f));
        idx
    }
}

fn unstash_raw_thread(id: usize) {
    let mut slots = RAW_THREADS.lock().unwrap_or_else(|e| e.into_inner());
    if let Some(slot) = slots.get_mut(id) {
        *slot = None;
    }
}

/// Handle to a joinable raw OS thread spawned without Rust std's stack-overflow guard registry.
pub struct RawThread(usize);

impl RawThread {
    pub fn join(mut self) {
        if self.0 != 0 {
            leap_allocator_join_raw_thread(self.0);
            self.0 = 0;
        }
    }
}

impl Drop for RawThread {
    fn drop(&mut self) {
        if self.0 != 0 {
            leap_allocator_join_raw_thread(self.0);
            self.0 = 0;
        }
    }
}

/// Spawn a joinable raw pthread with `stack_size` (0 for OS default), bypassing `std::thread`'s
/// global `GUARD_PAGE_RANGES` vector in pre-freeze mimalloc memory.
pub fn spawn_raw_thread(stack_size: usize, f: impl FnOnce() + Send + 'static) -> std::io::Result<RawThread> {
    let id = stash_raw_thread(Box::new(f));
    let handle = leap_allocator_spawn_raw_thread(raw_thread_trampoline, id, stack_size, false);
    if handle == 0 {
        unstash_raw_thread(id);
        return Err(std::io::Error::other("pthread_create failed"));
    }
    Ok(RawThread(handle))
}

/// Spawn a detached raw pthread with `stack_size` (0 for OS default), bypassing `std::thread`'s
/// global `GUARD_PAGE_RANGES` vector in pre-freeze mimalloc memory.
pub fn spawn_raw_thread_detached(stack_size: usize, f: impl FnOnce() + Send + 'static) -> std::io::Result<()> {
    let id = stash_raw_thread(Box::new(f));
    let ok = leap_allocator_spawn_raw_thread(raw_thread_trampoline, id, stack_size, true);
    if ok == 0 {
        unstash_raw_thread(id);
        return Err(std::io::Error::other("pthread_create failed"));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::{Read, Write};

    fn smaps_perms_and_rss_kib(addr: usize) -> Option<(String, usize)> {
        let smaps = std::fs::read_to_string("/proc/self/smaps").ok()?;
        let mut matched: Option<String> = None;
        for line in smaps.lines() {
            if let Some((range, rest)) = line.split_once(' ') {
                if let Some((a, b)) = range.split_once('-') {
                    if let (Ok(lo), Ok(hi)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16)) {
                        if addr >= lo && addr < hi {
                            let perms = rest.split_whitespace().next().unwrap_or("").to_string();
                            matched = Some(perms);
                            continue;
                        } else if matched.is_some() {
                            break;
                        }
                    }
                }
            }
            if let Some(ref perms) = matched {
                if let Some(rest) = line.strip_prefix("Rss:") {
                    let rss = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
                    return Some((perms.clone(), rss));
                }
            }
        }
        None
    }

    fn run_in_single_thread_subproc(test_name: &str) -> bool {
        if std::env::var_os("LEAP_SYS_FORK_TEST_CHILD").is_some() {
            return false;
        }
        let exe = std::env::current_exe().expect("current test exe");
        let status = std::process::Command::new(exe)
            .env("LEAP_SYS_FORK_TEST_CHILD", "1")
            .args(["--exact", test_name, "--test-threads=1"])
            .status()
            .expect("spawn single-threaded fork test");
        assert!(status.success(), "{test_name} failed in single-threaded subprocess: {status}");
        true
    }

    #[test]
    fn pub_release_pages_preserves_parked_lane_and_publishes_replacement() {
        if run_in_single_thread_subproc("allocator::tests::pub_release_pages_preserves_parked_lane_and_publishes_replacement") {
            return;
        }
        // Isolate `freeze_base()` in a forked child so other tests in this process stay untouched.
        let zpid = match crate::process::fork_child_pidfd("mem-rule1-zygote").expect("fork zygote") {
            Some((pid, _pidfd)) => pid,
            None => {
                crate::process::set_env_var("LEAP_DEBUG_RET_PROT_NONE", "1");
                freeze_base();
                set_zygote_default_private();
                let gen1 = pub_alloc_pages(8192) as usize;
                assert_ne!(gen1, 0);
                assert_eq!(gen1 & 4095, 0);
                let g1_a = 0x1111_2222_3333_4444u64;
                let g1_b = 0x5555_6666_7777_8888u64;
                leap_allocator_test_write_u64(gen1, g1_a);
                leap_allocator_test_write_u64(gen1 + 4096, g1_b);
                seal_publish_for_fork();

                let (mut ready_r, mut ready_w) = std::io::pipe().expect("ready pipe");
                let (mut go_r, mut go_w) = std::io::pipe().expect("go pipe");
                let (mut res1_r, mut res1_w) = std::io::pipe().expect("res1 pipe");

                let lane1 = match crate::process::fork_child_pidfd("mem-rule1-lane1").expect("fork lane1") {
                    Some((pid, _fd)) => pid,
                    None => {
                        after_fork();
                        drop(ready_r);
                        drop(go_w);
                        drop(res1_r);
                        ready_w.write_all(&[1]).expect("signal ready");
                        let mut b = [0u8; 1];
                        go_r.read_exact(&mut b).expect("wait go");
                        let a = leap_allocator_test_read_u64(gen1);
                        let c = leap_allocator_test_read_u64(gen1 + 4096);
                        res1_w.write_all(&a.to_ne_bytes()).expect("write a");
                        res1_w.write_all(&c.to_ne_bytes()).expect("write b");
                        crate::process::exit_now(0);
                    }
                };
                drop(ready_w);
                drop(go_r);
                drop(res1_w);

                // Wait until lane 1 is forked and parked with gen1 mapped.
                let mut b = [0u8; 1];
                ready_r.read_exact(&mut b).expect("lane1 ready");

                // Publish gen2 and release unreachable gen1 pages via MADV_DONTNEED + PROT_NONE.
                let gen2 = pub_alloc_pages(8192) as usize;
                let g2_a = 0xAAAA_BBBB_CCCC_DDDDu64;
                let g2_b = 0xEEEE_FFFF_0123_4567u64;
                leap_allocator_test_write_u64(gen2, g2_a);
                leap_allocator_test_write_u64(gen2 + 4096, g2_b);
                retire_published_generation(gen1, 8192, true);
                assert!(pub_released_bytes() >= 8192);

                let (perms, rss_kib) = smaps_perms_and_rss_kib(gen1).expect("gen1 smaps");
                assert_eq!(perms, "---p", "released gen1 must be PROT_NONE in zygote");
                assert_eq!(rss_kib, 0, "released gen1 must have 0 KiB RSS in zygote");

                seal_publish_for_fork();

                // Fork lane 2: must see gen2 intact and gen1 PROT_NONE.
                let (mut res2_r, mut res2_w) = std::io::pipe().expect("res2 pipe");
                let lane2 = match crate::process::fork_child_pidfd("mem-rule1-lane2").expect("fork lane2") {
                    Some((pid, _fd)) => pid,
                    None => {
                        after_fork();
                        drop(res2_r);
                        let (p, _) = smaps_perms_and_rss_kib(gen1).expect("lane2 gen1 smaps");
                        assert_eq!(p, "---p", "new lane must inherit released gen1 as PROT_NONE");
                        let a = leap_allocator_test_read_u64(gen2);
                        let c = leap_allocator_test_read_u64(gen2 + 4096);
                        res2_w.write_all(&a.to_ne_bytes()).expect("write g2a");
                        res2_w.write_all(&c.to_ne_bytes()).expect("write g2b");
                        crate::process::exit_now(0);
                    }
                };
                drop(res2_w);
                let mut buf2 = [0u8; 16];
                res2_r.read_exact(&mut buf2).expect("read lane2");
                assert_eq!(u64::from_ne_bytes(buf2[..8].try_into().unwrap()), g2_a);
                assert_eq!(u64::from_ne_bytes(buf2[8..16].try_into().unwrap()), g2_b);

                // Wake parked lane 1: its old generation must still be readable and intact.
                go_w.write_all(&[1]).expect("wake lane1");
                let mut buf1 = [0u8; 16];
                res1_r.read_exact(&mut buf1).expect("read lane1");
                assert_eq!(u64::from_ne_bytes(buf1[..8].try_into().unwrap()), g1_a);
                assert_eq!(u64::from_ne_bytes(buf1[8..16].try_into().unwrap()), g1_b);

                let s1 = crate::process::wait_status(crate::process::wait(lane1).expect("reap lane1"));
                let s2 = crate::process::wait_status(crate::process::wait(lane2).expect("reap lane2"));
                assert!(s1.success() && s2.success());
                crate::process::exit_now(0);
            }
        };
        let status = crate::process::wait_status(crate::process::wait(zpid).expect("reap zygote"));
        assert!(status.success(), "mem-rule1-zygote failed: {status:?}");
    }

    #[test]
    fn pub_census_tracks_live_mixed_and_dead_pages() {
        if run_in_single_thread_subproc("allocator::tests::pub_census_tracks_live_mixed_and_dead_pages") {
            return;
        }
        #[inline(never)]
        fn alloc_dead_and_released() {
            {
                let _ow = enter_pub_owner(PUB_OWNER_RESTORE_RECORDS);
                let p = pub_alloc_pages(4096) as usize;
                leap_allocator_test_write_u64(p, 0x3333_4444);
            }
            {
                let _ow = enter_pub_owner(PUB_OWNER_INFO_PREPARE);
                let p = pub_alloc_pages(4096);
                leap_allocator_test_write_u64(p as usize, 0x5555_6666);
                retire_published_generation(p as usize, 4096, true);
            }
        }
        #[inline(never)]
        fn alloc_mixed() -> usize {
            let _sh = enter_zygote_shared();
            let _ow = enter_pub_owner(PUB_OWNER_COMPILE_MODULE);
            let p = leap_allocator_pub_alloc(64, 8) as usize;
            leap_allocator_test_write_u64(p, 0x7777_8888);
            let dead_small = leap_allocator_pub_alloc(128, 8) as usize;
            leap_allocator_test_write_u64(dead_small, 0x9999_aaaa);
            p
        }
        #[inline(never)]
        fn scrub_stack() {
            let buf = [0u64; 1024];
            std::hint::black_box(&buf);
        }
        let out_path = std::env::temp_dir().join(format!("leap-pub-census-test-{}.jsonl", std::process::id()));
        let _ = std::fs::remove_file(&out_path);
        let zpid = match crate::process::fork_child_pidfd("pub-census-test").expect("fork census test") {
            Some((pid, _pidfd)) => pid,
            None => {
                crate::process::set_env_var("LEAP_PUB_CENSUS", &out_path);
                freeze_base();
                set_zygote_default_private();
                let live_page = {
                    let _ow = enter_pub_owner(PUB_OWNER_RESTORE_CONSTS);
                    let p = pub_alloc_pages(4096) as usize;
                    leap_allocator_test_write_u64(p, 0x1111_2222);
                    p
                };
                alloc_dead_and_released();
                let live_small = alloc_mixed();
                scrub_stack();
                seal_publish_for_fork();
                pub_census_run(&out_path, "test_sample", 42, 7, &[], true);
                std::hint::black_box((live_page, live_small));
                crate::process::exit_now(0);
            }
        };
        let status = crate::process::wait_status(crate::process::wait(zpid).expect("reap census test"));
        assert!(status.success(), "pub-census-test child failed: {status:?}");
        let raw = std::fs::read_to_string(&out_path).expect("read census jsonl");
        let _ = std::fs::remove_file(&out_path);
        assert!(raw.contains("\"phase\":\"test_sample\""), "missing phase: {raw}");
        assert!(raw.contains("\"liveOnly\":1"), "expected 1 live-only page: {raw}");
        assert!(raw.contains("\"mixed\":1"), "expected 1 mixed page: {raw}");
        assert!(raw.contains("\"deadWhole\":1"), "expected 1 dead-whole page: {raw}");
        assert!(raw.contains("\"released\":1"), "expected 1 released page: {raw}");
        assert!(raw.contains("\"owner\":\"restore_consts\""), "missing restore_consts owner: {raw}");
        assert!(raw.contains("\"owner\":\"restore_records\""), "missing restore_records owner: {raw}");
        assert!(raw.contains("\"owner\":\"compile_module\""), "missing compile_module owner: {raw}");
    }

    #[test]
    fn a_module_thread_allocates_from_its_arena_which_unmaps_whole() {
        let arena = ModuleArena::new().unwrap();
        let (inside, outside) = std::thread::scope(|scope| scope.spawn(|| {
            let outside = Box::new(7u64);
            let _in = arena.enter();
            assert!(in_module_thread() && !zygote_routing());
            let small = vec![1u8; 100];
            let large = vec![2u8; 1 << 20];
            // SAFETY: allocates 64 bytes from this thread's active module arena via the C allocator override.
            let c = unsafe { libc::malloc(64) } as *const u8;
            let inside = arena.contains(small.as_ptr()) && arena.contains(large.as_ptr()) && arena.contains(c);
            // SAFETY: `c` was returned by `libc::malloc(64)` above and is freed once while still in the same arena.
            unsafe { libc::free(c as *mut libc::c_void) };
            drop((small, large));
            // A pointer from before the thread entered the arena is not the module's to free: it is left alone.
            let outside_in = arena.contains(&*outside as *const u64 as *const u8);
            std::mem::forget(outside);
            (inside, outside_in)
        }).join().unwrap());
        assert!(inside && !outside);
        assert!(!in_module_thread());
        assert!(arena.used() > 1 << 20);
        let base = arena.base;
        drop(arena);
        let mapped = std::fs::read_to_string("/proc/self/maps").unwrap().lines()
            .any(|l| usize::from_str_radix(l.split('-').next().unwrap(), 16).unwrap() == base);
        assert!(!mapped, "the module arena is unmapped");
    }

    #[test]
    fn priv_small_slab_reclaims_empty_chunks_and_recycles() {
        if run_in_single_thread_subproc("allocator::tests::priv_small_slab_reclaims_empty_chunks_and_recycles") {
            return;
        }
        let zpid = match crate::process::fork_child_pidfd("priv-slab-reclaim").expect("fork slab test") {
            Some((pid, _pidfd)) => pid,
            None => {
                crate::process::set_env_var("LEAP_DEBUG_RET_PROT_NONE", "1");
                freeze_base();
                set_zygote_default_private();
                // Round-trip every small size class + realloc.
                let mut check: Vec<Vec<u8>> = Vec::new();
                for &sz in &[16usize, 24, 32, 48, 64, 96, 128, 256, 512, 1024, 4096, 8192, 16384, 70000] {
                    let mut v = vec![(sz & 0xFF) as u8; sz];
                    v.push(0xAB);
                    check.push(v);
                }
                for (i, &sz) in [16usize, 24, 32, 48, 64, 96, 128, 256, 512, 1024, 4096, 8192, 16384, 70000].iter().enumerate() {
                    assert_eq!(check[i].len(), sz + 1);
                    assert_eq!(check[i][0], (sz & 0xFF) as u8);
                    assert_eq!(check[i][sz], 0xAB);
                }
                drop(check);
                // Burst 1: allocate ~8 MiB of 64-byte boxes, then drop all of them.
                {
                    let mut boxes: Vec<Box<[u64; 8]>> = Vec::with_capacity(131072);
                    for i in 0u64..131072 {
                        boxes.push(Box::new([i; 8]));
                    }
                    assert_eq!(boxes[12345][0], 12345);
                }
                let used_after_burst1 = priv_used_bytes();
                // Burst 2: allocate ~8 MiB of 256-byte boxes — must reuse recycled 64 KiB chunks
                // from burst 1 rather than growing `priv_used_bytes()` by another 8 MiB.
                {
                    let mut boxes: Vec<Box<[u64; 32]>> = Vec::with_capacity(32768);
                    for i in 0u64..32768 {
                        boxes.push(Box::new([i; 32]));
                    }
                    assert_eq!(boxes[20000][31], 20000);
                }
                let used_after_burst2 = priv_used_bytes();
                assert!(
                    used_after_burst2 <= used_after_burst1 + 2 * 1024 * 1024,
                    "small-slab chunks were not recycled: burst1={} MiB, burst2={} MiB",
                    used_after_burst1 >> 20,
                    used_after_burst2 >> 20,
                );
                crate::process::exit_now(0);
            }
        };
        let status = crate::process::wait_status(crate::process::wait(zpid).expect("reap slab test"));
        assert!(status.success(), "priv-slab-reclaim child failed: {status:?}");
    }

    #[test]
    fn dedicated_pages_guard_reclaims_interior_retired_generation() {
        if run_in_single_thread_subproc("allocator::tests::dedicated_pages_guard_reclaims_interior_retired_generation") {
            return;
        }
        let zpid = match crate::process::fork_child_pidfd("ded-pages-retire").expect("fork ded test") {
            Some((pid, _pidfd)) => pid,
            None => {
                crate::process::set_env_var("LEAP_DEBUG_RET_PROT_NONE", "1");
                freeze_base();
                set_zygote_default_private();
                let (interior_ptr, map_bytes) = {
                    let _ded = enter_zygote_dedicated_pages();
                    let mut m: std::collections::HashMap<u64, u64> = std::collections::HashMap::with_capacity(1024);
                    for i in 0u64..1024 {
                        m.insert(i, i * 3);
                    }
                    let ptr = m.iter().next().map_or(0, |(k, _)| k as *const u64 as usize);
                    let bytes = m.capacity() * std::mem::size_of::<(u64, u64)>();
                    std::mem::forget(m);
                    (ptr, bytes)
                };
                assert_ne!(interior_ptr, 0);
                let ded_base = leap_allocator_pub_ded_base();
                assert!(
                    interior_ptr >= ded_base,
                    "dedicated-page alloc should reside in dedicated region >= {ded_base:#x}, got {interior_ptr:#x}"
                );
                seal_publish_for_fork();
                let rel_before = pub_released_bytes();
                retire_published_generation(interior_ptr, map_bytes, true);
                let rel_after = pub_released_bytes();
                assert!(
                    rel_after >= rel_before + 16384,
                    "expected dedicated-page HashMap release >= 16 KiB, got before={rel_before} after={rel_after}"
                );
                // Second retire of the same pointer must be an idempotent no-op (no double-release).
                retire_published_generation(interior_ptr, map_bytes, true);
                assert_eq!(pub_released_bytes(), rel_after);
                // Retiring a page-aligned interior pointer of a small non-dedicated dense allocation
                // with `dedicated_pages = true` must NOT release or disturb the shared dense page.
                let (dense_aligned, probe) = {
                    let _sh = enter_zygote_shared();
                    let mut v: Vec<u64> = vec![0xDEAD_BEEF; 1024]; // 8 KiB in dense mode (not dedicated)
                    let base = v.as_ptr() as usize;
                    assert!(base < ded_base, "dense alloc should reside below ded_base");
                    let aligned = (base + 4095) & !4095;
                    let idx = (aligned - base) / 8;
                    v[idx] = 0xCAFE_BABE;
                    let probe_addr = &v[idx] as *const u64 as usize;
                    std::mem::forget(v);
                    (aligned, probe_addr)
                };
                assert_eq!(dense_aligned & 4095, 0);
                retire_published_generation(dense_aligned, 4096, true);
                assert_eq!(pub_released_bytes(), rel_after, "must not release non-dedicated dense page");
                assert_eq!(leap_allocator_test_read_u64(probe), 0xCAFE_BABE);
                crate::process::exit_now(0);
            }
        };
        let status = crate::process::wait_status(crate::process::wait(zpid).expect("reap ded test"));
        assert!(status.success(), "ded-pages-retire child failed: {status:?}");
    }

    #[test]
    fn ephemeral_and_bulk_regions_reclaim_pin_and_respect_shared_gate() {
        if run_in_single_thread_subproc("allocator::tests::ephemeral_and_bulk_regions_reclaim_pin_and_respect_shared_gate") {
            return;
        }
        let zpid = match crate::process::fork_child_pidfd("eph-bulk-reclaim").expect("fork eph test") {
            Some((pid, _pidfd)) => pid,
            None => {
                crate::process::set_env_var("LEAP_DEBUG_RET_PROT_NONE", "1");
                freeze_base();
                set_zygote_default_private();
                // 1. Two small allocations sharing one 4 KiB page in `pub_eph`: retiring only the
                //    first leaves the page live; retiring both + seal releases the page.
                let (p1, p2) = {
                    let _eph = enter_zygote_ephemeral();
                    let b1 = Box::new([0x1111_2222_3333_4444u64; 8]);
                    let b2 = Box::new([0x5555_6666_7777_8888u64; 8]);
                    let a1 = &*b1 as *const [u64; 8] as usize;
                    let a2 = &*b2 as *const [u64; 8] as usize;
                    std::mem::forget((b1, b2));
                    (a1, a2)
                };
                assert_eq!(p1 >> 12, p2 >> 12, "two 64-byte eph allocs should share one 4 KiB page");
                seal_publish_for_fork();
                let rel0 = pub_released_bytes();
                retire_published_generation(p1, 64, true);
                assert_eq!(pub_released_bytes(), rel0, "page must stay live while second alloc is active");
                assert_eq!(leap_allocator_test_read_u64(p2), 0x5555_6666_7777_8888u64);
                retire_published_generation(p2, 64, true);
                assert!(pub_released_bytes() >= rel0 + 4096, "page must release once live count hits 0");

                // 2. Bulk `pub_simp`: alloc A, pin (simulating CtxRef::Kept), alloc B, release ->
                //    A stays readable while B (>= 2 MiB) is released.
                let pa = {
                    let _simp = enter_zygote_simp();
                    let _inner = enter_zygote_shared(); // must inherit pub_simp!
                    let b = Box::new([0xAAAA_BBBB_CCCC_DDDDu64; 8]);
                    let a = &*b as *const [u64; 8] as usize;
                    std::mem::forget(b);
                    a
                };
                pub_pin_bulk_regions();
                let (p_small, pb) = {
                    let _simp = enter_zygote_simp();
                    let s = Box::new([0x1111u64; 8]);
                    let ps = &*s as *const [u64; 8] as usize;
                    // Cross past the pinned 2 MiB unit so bulk release has a full unpinned 2 MiB unit.
                    let big = vec![0x9999_8888_7777_6666u64; 300_000].into_boxed_slice();
                    let pb = big.as_ptr() as usize;
                    std::mem::forget((s, big));
                    (ps, pb)
                };
                assert!(p_small < pa + 4096, "pin must not waste cursor space before next alloc");
                // Shared-address-space gate with oldest reader at 0 suppresses release across
                // bulk, dedicated-page, and ephemeral retire paths.
                let ded_held = pub_alloc_pages(4096) as usize;
                leap_allocator_test_write_u64(ded_held, 0x1234_5678_9ABC_DEF0u64);
                seal_publish_for_fork();
                let cur_epoch = publish_epoch();
                let rel1 = pub_released_bytes();
                set_shared_addr_space(true);
                set_oldest_reader_epoch(cur_epoch);
                pub_release_simp();
                retire_published_generation(ded_held, 4096, true);
                assert_eq!(pub_released_bytes(), rel1, "shared-address-space gate must hold release");
                assert_eq!(leap_allocator_test_read_u64(pb), 0x9999_8888_7777_6666u64);
                assert_eq!(leap_allocator_test_read_u64(ded_held), 0x1234_5678_9ABC_DEF0u64);
                // Advancing the oldest live reader past `cur_epoch` WITH shared-address-space mode
                // still enabled allows both bulk and dedicated-page reclamation while keeping pinned A intact.
                set_oldest_reader_epoch(cur_epoch + 1);
                pub_release_simp();
                retire_published_generation(ded_held, 4096, true);
                assert!(pub_released_bytes() >= rel1 + (2 << 20) + 4096,
                    "advancing oldest reader with shared-addr-space on must release bulk + ded");
                assert_eq!(leap_allocator_test_read_u64(pa), 0xAAAA_BBBB_CCCC_DDDDu64);
                assert_eq!(pub_region_stats().bulk_pins, 1);
                set_shared_addr_space(false);

                // 2b. Deferred epoch-gated reclamation under shared_addr_space = true:
                //     retire a pub_ded and pub_eph allocation while a reader holds the current epoch,
                //     verify they stay resident, then advance oldest_reader_epoch past the retire epoch
                //     and verify pub_drain_reclaimable releases both.
                set_shared_addr_space(true);
                let pin_ep = publish_epoch();
                set_oldest_reader_epoch(pin_ep);
                let p_ded = {
                    let _ded = enter_zygote_dedicated_pages();
                    let v = vec![0x7777_6666_5555_4444u64; 1024].into_boxed_slice();
                    let a = v.as_ptr() as usize;
                    std::mem::forget(v);
                    a
                };
                let p_eph = {
                    let _eph = enter_zygote_ephemeral();
                    let b = Box::new([0x3333_2222_1111_0000u64; 8]);
                    let a = &*b as *const [u64; 8] as usize;
                    std::mem::forget(b);
                    a
                };
                seal_publish_for_fork();
                let rel_before = pub_released_bytes();
                let retire_ep = publish_epoch();
                set_oldest_reader_epoch(retire_ep);
                retire_published_generation(p_ded, 8192, true);
                retire_published_generation(p_eph, 64, true);
                pub_drain_reclaimable();
                assert_eq!(pub_released_bytes(), rel_before, "deferred retire must wait while reader holds retire_ep");
                assert_eq!(leap_allocator_test_read_u64(p_ded), 0x7777_6666_5555_4444u64);
                assert_eq!(leap_allocator_test_read_u64(p_eph), 0x3333_2222_1111_0000u64);
                set_oldest_reader_epoch(retire_ep + 1);
                pub_drain_reclaimable();
                assert!(pub_released_bytes() >= rel_before + 8192 + 4096, "advancing oldest reader epoch must release deferred ded + eph");
                set_shared_addr_space(false);

                // 3. Unsealed tails cover all 6 sub-regions and exclude retired/sealed prefixes.
                let mut tlo = [0usize; 8];
                let mut thi = [0usize; 8];
                let tn = leap_allocator_pub_unsealed_tails(tlo.as_mut_ptr(), thi.as_mut_ptr(), tlo.len());
                assert_eq!(tn, 6, "expected 6 publish sub-region unsealed tails");
                crate::process::exit_now(0);
            }
        };
        let status = crate::process::wait_status(crate::process::wait(zpid).expect("reap eph test"));
        assert!(status.success(), "eph-bulk-reclaim child failed: {status:?}");
    }

    #[test]
    fn module_arena_recycle_resets_and_reuses_address() {
        let a1 = std::sync::Arc::new(ModuleArena::acquire().expect("acquire arena 1"));
        let base1 = a1.base;
        let initial_used = a1.used();
        std::thread::scope(|s| s.spawn(|| {
            let _in = a1.enter();
            let v: Vec<u64> = (0..10_000).collect();
            assert!(a1.contains(v.as_ptr() as *const u8));
            assert_eq!(v[9999], 9999);
            drop(v);
        }).join().unwrap());
        assert!(a1.used() > initial_used);
        ModuleArena::recycle(a1);
        let a2 = std::sync::Arc::new(ModuleArena::acquire().expect("acquire arena 2"));
        assert_eq!(a2.base, base1, "recycled arena should be reused without remapping");
        assert_eq!(a2.used(), initial_used, "recycled arena cursor should be reset to header end");
        std::thread::scope(|s| s.spawn(|| {
            let _in = a2.enter();
            let v: Vec<u64> = (0..4_000).collect();
            assert!(a2.contains(v.as_ptr() as *const u8));
            assert_eq!(v[3999], 3999);
        }).join().unwrap());
        ModuleArena::recycle(a2);
        drain_module_arena_pool();
    }
}

/// Unwind payload used by `IO.Process.exit` / `IO.Process.forceExit` inside a module thread so one
/// module's exit ends only that module's lane without terminating sibling module threads.
pub struct ModuleThreadExit(pub i32);

/// Outcome of running a module inside its [`ModuleArena`].
pub enum ModuleOutcome<R> {
    Ok(R),
    Exit(i32),
    Panic(String),
}
