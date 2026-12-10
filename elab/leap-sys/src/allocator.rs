//! Mimalloc tuning, a heap of its own for each tier of a lanes build, and page collection.

use std::sync::atomic::{AtomicBool, Ordering};

// SAFETY: these take no pointers and are defined by `allocator.c` and `libmimalloc-sys`.
unsafe extern "C" {
    safe fn leap_configure_build_allocator();
    safe fn leap_allocator_prepare_private_heap();
    safe fn leap_allocator_prepare_publish_arena();
    safe fn leap_allocator_seal_publish_for_fork();
    safe fn leap_allocator_publish_epoch() -> u64;
    safe fn leap_allocator_pub_alloc(size: usize, align: usize) -> *mut u8;
    safe fn leap_allocator_pub_base() -> usize;
    safe fn leap_allocator_pub_size() -> usize;
    safe fn leap_allocator_pub_used() -> usize;
    safe fn leap_allocator_priv_used() -> usize;
    safe fn leap_allocator_pub_sealed() -> usize;
    safe fn leap_allocator_priv_alloc(size: usize, align: usize) -> *mut u8;
    safe fn leap_allocator_priv_zalloc(size: usize, align: usize) -> *mut u8;
    safe fn leap_allocator_priv_free(addr: usize);
    safe fn leap_allocator_priv_realloc(ptr: *mut u8, old_size: usize, new_size: usize, align: usize) -> *mut u8;
    safe fn leap_allocator_lane_alloc(size: usize, align: usize) -> *mut u8;
    safe fn leap_allocator_lane_zalloc(size: usize, align: usize) -> *mut u8;
    safe fn leap_allocator_lane_free(addr: usize);
    safe fn leap_allocator_lane_realloc(ptr: *mut u8, old_size: usize, new_size: usize, align: usize) -> *mut u8;
    safe fn leap_allocator_lane_start() -> usize;
    safe fn leap_allocator_lane_end() -> usize;
    safe fn leap_allocator_mode() -> u8;
    safe fn leap_allocator_in_publish() -> bool;
    safe fn leap_allocator_before_fork();
    safe fn leap_allocator_after_fork_parent();
    safe fn leap_allocator_after_fork();
    safe fn leap_allocator_join_fresh_heap();
    safe fn mi_collect(force: bool);
    safe fn leap_allocator_collect_default_heap(force: bool);
    safe fn leap_allocator_getdents64(fd: libc::c_int, buf: *mut u8, len: usize) -> isize;
    safe fn leap_allocator_list_tids(out: *mut i32, max: usize) -> usize;
    safe fn leap_allocator_current_tid() -> i32;
    safe fn leap_allocator_static_tls_bytes() -> usize;
    safe fn leap_allocator_private_start() -> usize;
    safe fn leap_allocator_private_end() -> usize;
    safe fn leap_allocator_set_zygote_default_private();
    safe fn leap_allocator_set_zygote_default_shared();
    safe fn leap_allocator_swap_private() -> u8;
    safe fn leap_allocator_swap_shared() -> u8;
    safe fn leap_allocator_restore_mode(prev: u8);
    safe fn leap_allocator_spawn_raw_thread(entry: extern "C" fn(usize), arg: usize, stack_size: usize, detached: bool) -> usize;
    safe fn leap_allocator_join_raw_thread(handle: usize);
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

/// The `MADV_DONTFORK` user-slice span of the zygote's private heap: never mapped by any forked lane.
pub fn private_arena() -> (usize, usize) {
    (leap_allocator_private_start(), leap_allocator_private_end())
}

/// The old zygote-private `PROT_NONE` guard span recorded in a forked lane for root validation.
pub fn old_private_arena() -> (usize, usize) {
    (OLD_PRIV_BASE.load(Ordering::Acquire), OLD_PRIV_END.load(Ordering::Acquire))
}

/// The zygote's publish arena as `(base, sealed_end, arena_end)`.
/// `[base, sealed_end)` is frozen and shared with live lanes; `[sealed_end, arena_end)` is the
/// unsealed tail available for future zygote publishes.
pub fn publish_arena_bounds() -> (usize, usize, usize) {
    let base = leap_allocator_pub_base();
    if base == 0 {
        return (0, 0, 0);
    }
    let sealed = leap_allocator_pub_sealed();
    let end = base.saturating_add(leap_allocator_pub_size());
    (base, sealed, end)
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
    leap_allocator_after_fork();
    let llo = leap_allocator_lane_start();
    let lhi = leap_allocator_lane_end();
    assert!(llo != 0 && lhi > llo, "post-fork lane arena reservation failed");
    LANE_BASE.store(llo, Ordering::Release);
    LANE_SIZE.store(lhi - llo, Ordering::Release);
    IN_FORKED_LANE.store(true, Ordering::Release);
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
    ZYGOTE_ROUTING.load(Ordering::Relaxed) && leap_allocator_in_publish()
}

/// Bytes consumed so far in the append-only publish arena.
pub fn pub_used_bytes() -> usize {
    leap_allocator_pub_used()
}

/// High-water address of the publish arena sealed before the last `fork()` (pages below are read-only).
#[inline(always)]
pub fn pub_sealed() -> usize {
    leap_allocator_pub_sealed()
}

/// Whether this process is a frozen zygote routing allocations through `priv_arena`/`pub_arena`.
#[inline(always)]
pub fn zygote_routing() -> bool {
    ZYGOTE_ROUTING.load(Ordering::Relaxed)
}

/// Current thread's zygote allocation mode (`0` = mimalloc, `1` = `priv_arena`, `2` = `pub_arena`).
#[inline(always)]
pub(crate) fn alloc_mode() -> u8 {
    leap_allocator_mode()
}

/// Whether this process is a forked lane routing allocations through its own post-fork `lane_arena`.
#[inline(always)]
pub(crate) fn in_forked_lane() -> bool {
    IN_FORKED_LANE.load(Ordering::Acquire)
}

/// Fast-path check whether `ptr` belongs to the forked lane's post-fork `lane_arena`.
#[inline(always)]
pub fn is_lane_ptr(ptr: *const u8) -> bool {
    let base = LANE_BASE.load(Ordering::Relaxed);
    let size = LANE_SIZE.load(Ordering::Relaxed);
    base != 0 && (ptr as usize).wrapping_sub(base) < size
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

/// Allocate from the `MADV_DONTFORK` zygote-private arena.
#[inline]
pub(crate) fn priv_alloc(size: usize, align: usize) -> *mut u8 {
    leap_allocator_priv_alloc(size, align)
}

/// Zeroed allocate from the `MADV_DONTFORK` zygote-private arena.
#[inline]
pub(crate) fn priv_zalloc(size: usize, align: usize) -> *mut u8 {
    leap_allocator_priv_zalloc(size, align)
}

/// Free a block previously allocated from the `MADV_DONTFORK` zygote-private arena.
#[inline]
pub(crate) fn priv_free(ptr: *mut u8) {
    leap_allocator_priv_free(ptr as usize);
}

#[inline]
pub(crate) fn priv_realloc(ptr: *mut u8, old_size: usize, new_size: usize, align: usize) -> *mut u8 {
    leap_allocator_priv_realloc(ptr, old_size, new_size, align)
}

#[inline]
pub(crate) fn lane_alloc(size: usize, align: usize) -> *mut u8 {
    leap_allocator_lane_alloc(size, align)
}

#[inline]
pub(crate) fn lane_zalloc(size: usize, align: usize) -> *mut u8 {
    leap_allocator_lane_zalloc(size, align)
}

#[inline]
pub(crate) fn lane_free(ptr: *mut u8) {
    leap_allocator_lane_free(ptr as usize);
}

#[inline]
pub(crate) fn lane_realloc(ptr: *mut u8, old_size: usize, new_size: usize, align: usize) -> *mut u8 {
    leap_allocator_lane_realloc(ptr, old_size, new_size, align)
}

/// Allocate from the append-only publish arena (returns null if full or uninitialized).
#[inline]
pub(crate) fn pub_alloc(size: usize, align: usize) -> *mut u8 {
    leap_allocator_pub_alloc(size, align)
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

/// Route allocations on the current thread to the zygote's append-only publish arena until dropped.
#[inline]
pub fn enter_zygote_shared() -> ZygoteHeapGuard {
    ZygoteHeapGuard(leap_allocator_swap_shared(), std::marker::PhantomData)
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
    let mut buf = vec![0u8; 32 * 1024];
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
