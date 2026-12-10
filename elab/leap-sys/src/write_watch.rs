//! Write-protect diagnostic mode (`LEAP_WRITE_WATCH`) for proving a frozen shared base under forks.
//!
//! When enabled (`lane`, `zygote`, `zygote-base`, `zygote-shared`, or `all`), every inherited anonymous mapping
//! (and non-DSO private file mapping) is marked `PROT_READ` after fork (and in the zygote while any lane is live:
//! everything it had mapped at its last fork, or with `zygote-base` only its pre-freeze base). Any
//! write triggers `SIGSEGV`, which [`handle_segv`] intercepts in an async-signal-safe, allocation-free,
//! lock-free path: it flips the faulting 4 KiB page back to `PROT_READ | PROT_WRITE`, records the
//! faulting instruction and frame-pointer stack into a dedicated `mmap` buffer, and resumes execution.

use std::collections::HashMap;
use std::ffi::CStr;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::Path;
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicUsize, Ordering};

const PAGE_SIZE: usize = 4096;
const MAX_RANGES: usize = 4096;
const MAX_ENTRIES: usize = 131_072;
const MAX_FRAMES: usize = 14;
const ARCH_GET_FS: libc::c_int = 0x1003;

/// Which processes watch writes to shared pages.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    Off,
    Lane,
    /// The zygote alone, against only its pre-freeze base.
    ZygoteBase,
    /// The zygote alone, for its writes to every page a live lane maps: its base and what it added since.
    Zygote,
    /// Both lanes (against everything inherited) and the zygote (against everything a live lane maps).
    All,
}

impl Mode {
    pub fn watch_lane(self) -> bool {
        matches!(self, Mode::Lane | Mode::All)
    }

    pub fn watch_zygote(self) -> bool {
        matches!(self, Mode::ZygoteBase | Mode::Zygote | Mode::All)
    }
}

pub fn mode() -> Mode {
    static MODE: OnceLock<Mode> = OnceLock::new();
    *MODE.get_or_init(|| match std::env::var("LEAP_WRITE_WATCH").ok().as_deref() {
        Some("lane") => Mode::Lane,
        Some("zygote-base") => Mode::ZygoteBase,
        Some("zygote" | "zygote-shared") => Mode::Zygote,
        Some("all" | "both" | "1" | "true") => Mode::All,
        _ => Mode::Off,
    })
}

pub fn enabled() -> bool {
    mode() != Mode::Off
}

#[repr(C)]
#[derive(Clone, Copy)]
struct WatchedRange {
    start: usize,
    end: usize,
    /// 0 = mimalloc, 1 = heap, 2 = anon, 3 = file
    kind: u8,
    _pad: [u8; 7],
}

#[repr(C)]
#[derive(Clone, Copy)]
struct FaultEntry {
    page: usize,
    offset_in_page: u16,
    kind: u8,
    nframes: u8,
    phase: u8,
    _pad: [u8; 3],
    frames: [usize; MAX_FRAMES],
}

#[repr(C)]
struct WatchState {
    active: AtomicBool,
    phase: AtomicU8,
    logged_init: AtomicBool,
    base_addr: usize,
    text_start: usize,
    text_end: usize,
    stack_low: usize,
    stack_high: usize,
    nranges: usize,
    watched_bytes: usize,
    base_nranges: usize,
    base_watched_bytes: usize,
    use_base: AtomicBool,
    total_faults: AtomicUsize,
    recorded: AtomicUsize,
    overflow_unprotects: AtomicUsize,
    ranges: [WatchedRange; MAX_RANGES],
    base_ranges: [WatchedRange; MAX_RANGES],
    entries: [FaultEntry; MAX_ENTRIES],
}

const STATE_BYTES: usize = size_of::<WatchState>();

static STATE_PTR: AtomicPtr<WatchState> = AtomicPtr::new(std::ptr::null_mut());
static ZYGOTE_ACTIVE: AtomicBool = AtomicBool::new(false);
static MAIN_ALT_LO: AtomicUsize = AtomicUsize::new(0);
static MAIN_ALT_HI: AtomicUsize = AtomicUsize::new(0);
static MAIN_FS_BASE: AtomicUsize = AtomicUsize::new(0);

#[cold]
#[inline(never)]
unsafe fn touch_uninit_pages_slow(ptr: *mut u8, len: usize) {
    let mut off = 0usize;
    while off < len {
        // SAFETY: `[ptr, ptr + len)` is a freshly allocated uninitialized buffer owned by the caller.
        unsafe { ptr.add(off).write_volatile(0) };
        off = off.saturating_add(PAGE_SIZE);
    }
    // SAFETY: `len > 0`, so `ptr + len - 1` is the last byte of the allocation.
    unsafe { ptr.add(len - 1).write_volatile(0) };
}

#[inline]
unsafe fn touch_uninit_pages(ptr: *mut u8, len: usize) {
    if !ZYGOTE_ACTIVE.load(Ordering::Relaxed) || ptr.is_null() || len == 0 {
        return;
    }
    // SAFETY: caller guarantees `[ptr, ptr + len)` is valid uninitialized memory.
    unsafe { touch_uninit_pages_slow(ptr, len) };
}

/// Mimalloc global allocator wrapper that, only while the zygote's write-watch is armed, touches
/// one byte per 4 KiB page of freshly allocated uninitialized memory so any reuse of a `PROT_READ`
/// shared page faults through [`handle_segv`] (recording the write) instead of causing a subsequent
/// `read()`/`getdents64()` syscall to fail with `EFAULT`.
pub struct WatchedMiMalloc;

// SAFETY: delegates directly to mimalloc's aligned allocator entry points (or in a frozen zygote,
// to the `MADV_DONTFORK` private arena / append-only publish arena so shared pages stay untouched).
unsafe impl core::alloc::GlobalAlloc for WatchedMiMalloc {
    #[inline]
    unsafe fn alloc(&self, layout: core::alloc::Layout) -> *mut u8 {
        if crate::allocator::zygote_routing() {
            match crate::allocator::alloc_mode() {
                1 => {
                    let p = crate::allocator::priv_alloc(layout.size(), layout.align());
                    if !p.is_null() {
                        return p;
                    }
                }
                2 => {
                    let p = crate::allocator::pub_alloc(layout.size(), layout.align());
                    if !p.is_null() {
                        return p;
                    }
                }
                _ => {}
            }
        }
        let ptr = unsafe { libmimalloc_sys::mi_malloc_aligned(layout.size(), layout.align()) as *mut u8 };
        unsafe { touch_uninit_pages(ptr, layout.size()) };
        ptr
    }

    #[inline]
    unsafe fn alloc_zeroed(&self, layout: core::alloc::Layout) -> *mut u8 {
        if crate::allocator::zygote_routing() {
            match crate::allocator::alloc_mode() {
                1 => {
                    let p = crate::allocator::priv_zalloc(layout.size(), layout.align());
                    if !p.is_null() {
                        return p;
                    }
                }
                2 => {
                    let p = crate::allocator::pub_alloc(layout.size(), layout.align());
                    if !p.is_null() {
                        return p;
                    }
                }
                _ => {}
            }
        }
        let ptr = unsafe { libmimalloc_sys::mi_zalloc_aligned(layout.size(), layout.align()) as *mut u8 };
        unsafe { touch_uninit_pages(ptr, layout.size()) };
        ptr
    }

    #[inline]
    unsafe fn dealloc(&self, ptr: *mut u8, _layout: core::alloc::Layout) {
        if crate::allocator::zygote_routing() {
            if crate::allocator::is_priv_ptr(ptr) {
                crate::allocator::priv_free(ptr);
            }
            // Publish-arena and pre-freeze mimalloc blocks are shared with live lanes; freeing a
            // pre-freeze block would write its mimalloc page header and CoW-fault the base.
            return;
        }
        if crate::allocator::is_pub_ptr(ptr) || crate::allocator::is_priv_ptr(ptr) {
            return;
        }
        if crate::allocator::in_forked_lane() && crate::allocator::is_base_mimalloc(ptr) {
            return;
        }
        unsafe { libmimalloc_sys::mi_free(ptr as *mut core::ffi::c_void) };
    }

    #[inline]
    unsafe fn realloc(&self, ptr: *mut u8, layout: core::alloc::Layout, new_size: usize) -> *mut u8 {
        let routing = crate::allocator::zygote_routing();
        let from_pub = crate::allocator::is_pub_ptr(ptr);
        let from_base_in_lane = !routing && crate::allocator::in_forked_lane()
            && (crate::allocator::is_base_mimalloc(ptr) || crate::allocator::is_priv_ptr(ptr));
        if routing || from_pub || from_base_in_lane {
            let from_priv = routing && crate::allocator::is_priv_ptr(ptr);
            let out = unsafe { self.alloc(core::alloc::Layout::from_size_align_unchecked(new_size, layout.align())) };
            if !out.is_null() {
                let copy = layout.size().min(new_size);
                if copy > 0 {
                    // SAFETY: `ptr` and `out` are distinct valid allocations of at least `copy` bytes.
                    unsafe { core::ptr::copy_nonoverlapping(ptr, out, copy) };
                }
                if from_priv {
                    crate::allocator::priv_free(ptr);
                }
            }
            return out;
        }
        let out = unsafe {
            libmimalloc_sys::mi_realloc_aligned(ptr as *mut core::ffi::c_void, new_size, layout.align()) as *mut u8
        };
        if !out.is_null() && new_size > layout.size() {
            unsafe { touch_uninit_pages(out.add(layout.size()), new_size - layout.size()) };
        }
        out
    }
}

/// Record the calling thread's alternate signal stack and TLS base (`fs_base`) so `before_fork`
/// excludes them from `PROT_READ` in `Mode::Zygote` (where the initial `main` thread stays alive
/// waiting in `join()` and can still receive `SIGCHLD`).
pub fn register_current_thread() {
    if !enabled() {
        return;
    }
    if let Some((lo, hi)) = current_alt_stack() {
        MAIN_ALT_LO.store(lo, Ordering::Release);
        MAIN_ALT_HI.store(hi, Ordering::Release);
    }
    let fs = current_fs_base();
    if fs != 0 {
        MAIN_FS_BASE.store(fs, Ordering::Release);
    }
}

fn state_alloc_len() -> usize {
    STATE_BYTES.next_multiple_of(PAGE_SIZE)
}

fn ensure_state() -> *mut WatchState {
    let cur = STATE_PTR.load(Ordering::Acquire);
    if !cur.is_null() {
        return cur;
    }
    let len = state_alloc_len();
    // SAFETY: allocates a private anonymous zero-initialized mapping for `WatchState`.
    let raw = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            len,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
            -1,
            0,
        )
    };
    assert!(raw != libc::MAP_FAILED, "allocating write_watch state");
    let ptr = raw.cast::<WatchState>();
    let (base_addr, text_start, text_end) = executable_bounds();
    let (stack_low, stack_high) = main_stack_bounds();
    // SAFETY: freshly mapped zeroed memory exclusively owned here before publishing to `STATE_PTR`.
    unsafe {
        (*ptr).base_addr = base_addr;
        (*ptr).text_start = text_start;
        (*ptr).text_end = text_end;
        (*ptr).stack_low = stack_low;
        (*ptr).stack_high = stack_high;
    }
    STATE_PTR.store(ptr, Ordering::Release);
    ptr
}

fn executable_bounds() -> (usize, usize, usize) {
    let mut info: libc::Dl_info = unsafe { std::mem::zeroed() };
    let sym = ensure_state as *const libc::c_void;
    let base = if unsafe { libc::dladdr(sym, &mut info) } != 0 {
        info.dli_fbase as usize
    } else {
        0
    };
    let mut lo = usize::MAX;
    let mut hi = 0usize;
    if let Ok(maps) = std::fs::read_to_string("/proc/self/maps") {
        let exe = std::fs::read_link("/proc/self/exe").ok();
        let exe_str = exe.as_ref().and_then(|p| p.to_str());
        for line in maps.lines() {
            let mut parts = line.split_whitespace();
            let Some(range) = parts.next() else { continue };
            let Some(perms) = parts.next() else { continue };
            if !perms.contains('x') {
                continue;
            }
            let _offset = parts.next();
            let _dev = parts.next();
            let _inode = parts.next();
            let path = parts.next().unwrap_or("");
            if exe_str.is_some_and(|e| path == e) {
                if let Some((a, b)) = range.split_once('-') {
                    if let (Ok(a), Ok(b)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16)) {
                        lo = lo.min(a);
                        hi = hi.max(b);
                    }
                }
            }
        }
    }
    if lo == usize::MAX {
        (base, 0, 0)
    } else {
        (base, lo, hi)
    }
}

fn main_stack_bounds() -> (usize, usize) {
    // SAFETY: queries current thread's stack bounds via `pthread_getattr_np`.
    unsafe {
        let mut attr: libc::pthread_attr_t = std::mem::zeroed();
        if libc::pthread_getattr_np(libc::pthread_self(), &mut attr) != 0 {
            return (0, 0);
        }
        let (mut low, mut size) = (std::ptr::null_mut::<libc::c_void>(), 0usize);
        libc::pthread_attr_getstack(&attr, &mut low, &mut size);
        libc::pthread_attr_destroy(&mut attr);
        let lo = low as usize;
        (lo, lo.saturating_add(size))
    }
}

fn current_alt_stack() -> Option<(usize, usize)> {
    // SAFETY: queries current thread's alternate signal stack.
    unsafe {
        let mut old: libc::stack_t = std::mem::zeroed();
        if libc::sigaltstack(std::ptr::null(), &mut old) == 0 && !old.ss_sp.is_null() && old.ss_size > 0 {
            let lo = old.ss_sp as usize;
            return Some((lo, lo.saturating_add(old.ss_size)));
        }
    }
    None
}

fn current_fs_base() -> usize {
    let mut fs_base: usize = 0;
    // SAFETY: `ARCH_GET_FS` writes the current thread's x86-64 FS base into `fs_base`.
    unsafe {
        libc::syscall(libc::SYS_arch_prctl, ARCH_GET_FS, &mut fs_base as *mut usize);
    }
    fs_base
}

fn is_dso_or_exe(path: &str, exe: Option<&str>) -> bool {
    if exe.is_some_and(|e| path == e) {
        return true;
    }
    path.ends_with(".so")
        || path.contains(".so.")
        || path.starts_with("/usr/")
        || path.starts_with("/lib/")
        || path.starts_with("/lib64/")
        || path.contains("/.rustup/")
        || path.contains("/.elan/")
        || path.contains("/native/")
}

fn overlaps(a_start: usize, a_end: usize, b_start: usize, b_end: usize) -> bool {
    a_start < b_end && b_start < a_end
}

fn active_ranges(state: &WatchState) -> &[WatchedRange] {
    if state.use_base.load(Ordering::Acquire) {
        &state.base_ranges[..state.base_nranges]
    } else {
        &state.ranges[..state.nranges]
    }
}

fn set_prot_ranges(state: &WatchState, prot: libc::c_int) {
    for &r in active_ranges(state) {
        if r.end > r.start {
            // SAFETY: `r.start..r.end` is a page-aligned VMA snapshotted from `/proc/self/maps`.
            unsafe {
                libc::mprotect(r.start as *mut libc::c_void, r.end - r.start, prot);
            }
        }
    }
}

/// Called in the zygote right before `fork()` of a lane.
///
/// Temporarily unprotects any currently watched zygote mappings so the child does not inherit
/// `PROT_READ` before `allocator_after_fork()`, then snapshots all current watchable `rw-p` VMAs.
pub fn before_fork() {
    if !enabled() {
        return;
    }
    let ptr = ensure_state();
    // SAFETY: single-threaded zygote owns `WatchState` outside signal delivery.
    let state = unsafe { &mut *ptr };
    ZYGOTE_ACTIVE.store(false, Ordering::Release);
    if state.active.swap(false, Ordering::AcqRel) {
        set_prot_ranges(state, libc::PROT_READ | libc::PROT_WRITE);
    }
    if mode() == Mode::ZygoteBase && state.nranges > 0 {
        // Keep the frozen-base snapshot from the first fork (unprotected across `fork()` so the
        // child never inherits `PROT_READ`, then re-armed in the parent by `arm_zygote()`).
        return;
    }

    let state_lo = ptr as usize;
    let state_hi = state_lo + state_alloc_len();
    let alt = current_alt_stack();
    let fs_base = current_fs_base();
    let stack_probe = (&state_lo as *const usize) as usize;
    let exe = std::fs::read_link("/proc/self/exe").ok();
    let exe_str = exe.as_ref().and_then(|p| p.to_str());

    let maps = std::fs::read_to_string("/proc/self/maps").expect("/proc/self/maps");
    let mut nranges = 0usize;
    let mut watched_bytes = 0usize;
    let mut excluded_vmas = 0usize;
    let mut excluded_bytes = 0usize;
    let mut prev_dso_rw_end = 0usize;
    let mut prev_guard_end = 0usize;

    for line in maps.lines() {
        let mut parts = line.split_whitespace();
        let Some(range) = parts.next() else { continue };
        let Some(perms) = parts.next() else { continue };
        let _offset = parts.next();
        let _dev = parts.next();
        let _inode = parts.next();
        let path = parts.next().unwrap_or("");
        let Some((a, b)) = range.split_once('-') else { continue };
        let (Ok(start), Ok(end)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16)) else {
            continue;
        };
        if perms != "rw-p" {
            prev_dso_rw_end = 0;
            // Glibc pthread stacks (including cached stacks from earlier worker threads) and Rust's
            // per-thread `sigaltstack` are anonymous `rw-p` VMAs immediately preceded by a 4 KiB
            // anonymous `---p` guard page. Never write-protect them.
            prev_guard_end = if perms == "---p" && path.is_empty() && end.saturating_sub(start) == PAGE_SIZE {
                end
            } else {
                0
            };
            continue;
        }
        let len = end.saturating_sub(start);

        // Exclude DSO/executable `.data` and any immediately-following anonymous `.bss` VMA.
        if !path.is_empty() && !path.starts_with('[') && is_dso_or_exe(path, exe_str) {
            prev_dso_rw_end = end;
            excluded_vmas += 1;
            excluded_bytes += len;
            continue;
        }
        let is_adjacent_bss = path.is_empty() && start == prev_dso_rw_end;
        prev_dso_rw_end = 0;
        let is_guarded_thread_stack = path.is_empty() && start == prev_guard_end;
        prev_guard_end = 0;

        let main_alt_lo = MAIN_ALT_LO.load(Ordering::Acquire);
        let main_alt_hi = MAIN_ALT_HI.load(Ordering::Acquire);
        let main_fs_base = MAIN_FS_BASE.load(Ordering::Acquire);
        let is_excluded = is_adjacent_bss
            || is_guarded_thread_stack
            || overlaps(start, end, state_lo, state_hi)
            || (state.stack_high > state.stack_low && overlaps(start, end, state.stack_low, state.stack_high))
            || (start <= stack_probe && stack_probe < end)
            || alt.is_some_and(|(alo, ahi)| overlaps(start, end, alo, ahi))
            || (main_alt_hi > main_alt_lo && overlaps(start, end, main_alt_lo, main_alt_hi))
            || (fs_base != 0 && start <= fs_base && fs_base < end)
            || (main_fs_base != 0 && start <= main_fs_base && main_fs_base < end)
            || matches!(path, "[stack]" | "[vvar]" | "[vdso]" | "[vsyscall]" | "[vvar_vclock]");

        if is_excluded {
            excluded_vmas += 1;
            excluded_bytes += len;
            continue;
        }

        let kind = if path == "[anon:mimalloc]" {
            0u8
        } else if path == "[heap]" {
            1u8
        } else if path.is_empty() || path.starts_with("[anon:") {
            2u8
        } else {
            3u8
        };

        // Mimalloc v3's global VA-to-page radix directory (`_mi_page_map`: 2 MiB top-level table +
        // 64 KiB null submap at `pm + 0x200000`, with `*(usize*)pm == pm + 0x200000`). Linux often
        // merges adjacent 64 KiB `[anon:mimalloc]` submaps into the same VMA, so we split out only
        // the 2 MiB `[pm, pm + 0x200000)` directory and keep `sub0` and all adjacent submaps watched.
        let pm_direct = crate::allocator::page_map_base();
        let page_map_range: Option<(usize, usize)> = if pm_direct != 0
            && overlaps(start, end, pm_direct, pm_direct.saturating_add(0x20_0000))
        {
            Some((start.max(pm_direct), end.min(pm_direct.saturating_add(0x20_0000))))
        } else {
            None
        };

        if let Some((pm_start, pm_end)) = page_map_range {
            excluded_vmas += 1;
            excluded_bytes += pm_end - pm_start;
            for (seg_start, seg_end) in [(start, pm_start), (pm_end, end)] {
                if seg_end > seg_start && nranges < MAX_RANGES {
                    state.ranges[nranges] = WatchedRange { start: seg_start, end: seg_end, kind, _pad: [0; 7] };
                    nranges += 1;
                    watched_bytes += seg_end - seg_start;
                }
            }
        } else if nranges < MAX_RANGES {
            state.ranges[nranges] = WatchedRange { start, end, kind, _pad: [0; 7] };
            nranges += 1;
            watched_bytes += len;
        }
    }

    // Also exclude populated 64 KiB level-2 `_mi_page_map` submaps covering the high Linux `mmap`
    // region (`>= 0x4000_0000_0000`), where fresh lane OS mappings register their pages. All
    // zygote arenas (`0x2000...`) and their submaps remain watched.
    let pm_base = crate::allocator::page_map_base();
    if pm_base != 0 {
        // Use `mincore` on the 2 MiB `_mi_page_map` (512 pages) so we only inspect already-resident
        // pages without faulting in demand-zero pages, and collect every populated 64 KiB level-2
        // submap covering the high Linux `mmap` region (`>= 0x4000_0000_0000`, `idx >= 0x20000`).
        const PM_PAGES: usize = 0x20_0000 / PAGE_SIZE;
        let mut vec = [0u8; PM_PAGES];
        // SAFETY: `pm_base..pm_base + 0x20_0000` is a valid page-aligned VMA of `PM_PAGES` pages.
        let rc = unsafe { libc::mincore(pm_base as *mut libc::c_void, 0x20_0000, vec.as_mut_ptr()) };
        let mut submaps: Vec<(usize, usize)> = Vec::new();
        if rc == 0 {
            for page in 0..PM_PAGES {
                if (vec[page] & 1) == 0 {
                    continue;
                }
                let base_ptr = (pm_base + page * PAGE_SIZE) as *const usize;
                for slot in 0..(PAGE_SIZE / size_of::<usize>()) {
                    // SAFETY: `base_ptr.add(slot)` lies within a resident page of `_mi_page_map`.
                    let sub = unsafe { *base_ptr.add(slot) };
                    if sub != 0 {
                        submaps.push((sub, sub + 0x1_0000));
                    }
                }
            }
        }
        // The arena the zygote prepared for its children is each child's own memory: the child allocates from it,
        // and the zygote does not touch it again.
        let (prepared_lo, prepared_hi) = crate::allocator::prepared_arena();
        if prepared_hi > prepared_lo {
            submaps.push((prepared_lo, prepared_hi));
        }
        // The zygote's `MADV_DONTFORK` private arena is never mapped by any forked lane.
        let (priv_lo, priv_hi) = crate::allocator::private_arena();
        if priv_hi > priv_lo {
            submaps.push((priv_lo, priv_hi));
        }
        submaps.sort_unstable();
        submaps.dedup();
        for (ex_lo, ex_hi) in submaps {
            let mut i = 0;
            while i < nranges {
                let r = state.ranges[i];
                if (r.kind == 0 || r.kind == 2) && overlaps(r.start, r.end, ex_lo, ex_hi) {
                    let cut_lo = r.start.max(ex_lo);
                    let cut_hi = r.end.min(ex_hi);
                    watched_bytes = watched_bytes.saturating_sub(cut_hi - cut_lo);
                    excluded_bytes += cut_hi - cut_lo;
                    let left = (r.start, cut_lo);
                    let right = (cut_hi, r.end);
                    match (left.1 > left.0, right.1 > right.0) {
                        (true, true) => {
                            state.ranges[i] = WatchedRange { start: left.0, end: left.1, kind: r.kind, _pad: [0; 7] };
                            if nranges < MAX_RANGES {
                                state.ranges[nranges] = WatchedRange { start: right.0, end: right.1, kind: r.kind, _pad: [0; 7] };
                                nranges += 1;
                            }
                        }
                        (true, false) => {
                            state.ranges[i] = WatchedRange { start: left.0, end: left.1, kind: r.kind, _pad: [0; 7] };
                        }
                        (false, true) => {
                            state.ranges[i] = WatchedRange { start: right.0, end: right.1, kind: r.kind, _pad: [0; 7] };
                        }
                        (false, false) => {
                            nranges -= 1;
                            state.ranges[i] = state.ranges[nranges];
                            continue;
                        }
                    }
                }
                i += 1;
            }
        }
    }

    state.ranges[..nranges].sort_unstable_by_key(|r| r.start);
    state.nranges = nranges;
    state.watched_bytes = watched_bytes;
    if state.base_nranges == 0 {
        state.base_ranges[..nranges].copy_from_slice(&state.ranges[..nranges]);
        state.base_nranges = nranges;
        state.base_watched_bytes = watched_bytes;
    }

    if !state.logged_init.swap(true, Ordering::Relaxed) {
        eprintln!(
            "[write-watch] mode={:?} watched={} VMAs ({:.1} MiB) excluded={} VMAs ({:.1} MiB)",
            mode(),
            nranges,
            watched_bytes as f64 / (1024.0 * 1024.0),
            excluded_vmas,
            excluded_bytes as f64 / (1024.0 * 1024.0),
        );
    }
}

/// Called in the forked child lane right after `fork()`. Clears the zygote's fault counts in the
/// child's private copy of `WatchState` while keeping the pre-fork VMA snapshot.
pub fn in_child_reset() {
    ZYGOTE_ACTIVE.store(false, Ordering::Release);
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: freshly forked child owns its private copy of `WatchState`.
    let state = unsafe { &mut *ptr };
    state.active.store(false, Ordering::Release);
    state.phase.store(0, Ordering::Relaxed);
    state.total_faults.store(0, Ordering::Relaxed);
    state.recorded.store(0, Ordering::Relaxed);
    state.overflow_unprotects.store(0, Ordering::Relaxed);
}

/// Arm write-protection in a lane right after `allocator_after_fork()` and `lean_rt::obj::after_fork()`.
pub fn arm_lane() {
    if !mode().watch_lane() {
        return;
    }
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: `WatchState` stays mapped for the lifetime of the process.
    let state = unsafe { &*ptr };
    state.use_base.store(false, Ordering::Release);
    state.active.store(true, Ordering::Release);
    set_prot_ranges(state, libc::PROT_READ);
}

/// Arm write-protection in the zygote right after forking a lane while lanes are live.
pub fn arm_zygote() {
    if !mode().watch_zygote() {
        return;
    }
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: `WatchState` stays mapped for the lifetime of the process.
    let state = unsafe { &*ptr };
    state.use_base.store(mode() == Mode::ZygoteBase, Ordering::Release);
    state.active.store(true, Ordering::Release);
    set_prot_ranges(state, libc::PROT_READ);
    ZYGOTE_ACTIVE.store(true, Ordering::Release);
}

/// Disarm write-protection and restore `PROT_READ | PROT_WRITE` on watched ranges.
pub fn disarm() {
    ZYGOTE_ACTIVE.store(false, Ordering::Release);
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: `WatchState` stays mapped for the lifetime of the process.
    let state = unsafe { &*ptr };
    if state.active.swap(false, Ordering::AcqRel) {
        set_prot_ranges(state, libc::PROT_READ | libc::PROT_WRITE);
    }
}

/// Tag subsequent faults with a phase number (e.g. 0=setup/layer, 1=build, 2=teardown).
pub fn set_phase(phase: u8) {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if !ptr.is_null() {
        // SAFETY: `WatchState` stays mapped for the lifetime of the process.
        unsafe { (*ptr).phase.store(phase, Ordering::Relaxed) };
    }
}

/// Async-signal-safe `SIGSEGV` handler hook. Returns `true` if `addr` was a write fault on a
/// watched page and the page has been unprotected so execution can resume.
pub fn handle_segv(addr: usize, context: *const libc::c_void) -> bool {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return false;
    }
    // SAFETY: `WatchState` is in a dedicated `mmap` excluded from write-protection.
    let state = unsafe { &*ptr };
    if !state.active.load(Ordering::Acquire) {
        return false;
    }
    // SAFETY: Linux passes a valid `ucontext_t` to `SA_SIGINFO` signal handlers.
    let gregs = unsafe { &(*(context as *const libc::ucontext_t)).uc_mcontext.gregs };
    let err = gregs[libc::REG_ERR as usize] as usize;
    // x86-64 page-fault error code bit 1 (`PF_WRITE`): only intercept writes.
    if (err & 2) == 0 {
        return false;
    }

    // Binary search sorted non-overlapping ranges.
    let ranges = active_ranges(state);
    let mut lo = 0usize;
    let mut hi = ranges.len();
    let mut found: Option<WatchedRange> = None;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let r = ranges[mid];
        if addr < r.start {
            hi = mid;
        } else if addr >= r.end {
            lo = mid + 1;
        } else {
            found = Some(r);
            break;
        }
    }
    let Some(range) = found else {
        return false;
    };

    let page = addr & !(PAGE_SIZE - 1);
    let rw = libc::PROT_READ | libc::PROT_WRITE;
    // SAFETY: `page..page + PAGE_SIZE` lies within the watched VMA `range.start..range.end`.
    let rc = unsafe { libc::mprotect(page as *mut libc::c_void, PAGE_SIZE, rw) };
    if rc != 0 {
        // Fallback if VMA splitting hit `vm.max_map_count`: unprotect a larger aligned span within `range`.
        state.overflow_unprotects.fetch_add(1, Ordering::Relaxed);
        let mut ok = false;
        for span in [64 * 1024usize, 2 * 1024 * 1024usize] {
            let s = (page & !(span - 1)).max(range.start);
            let e = s.saturating_add(span).min(range.end);
            if e > s && unsafe { libc::mprotect(s as *mut libc::c_void, e - s, rw) } == 0 {
                ok = true;
                break;
            }
        }
        if !ok {
            unsafe { libc::mprotect(range.start as *mut libc::c_void, range.end - range.start, rw) };
        }
    }

    let rip = gregs[libc::REG_RIP as usize] as usize;
    let rbp = gregs[libc::REG_RBP as usize] as usize;
    let rsp = gregs[libc::REG_RSP as usize] as usize;

    let mut frames = [0usize; MAX_FRAMES];
    frames[0] = rip;
    let mut nframes = 1usize;

    // Walk frame pointers within the main thread stack (guaranteed mapped and readable).
    if state.stack_high > state.stack_low && rsp >= state.stack_low && rsp < state.stack_high {
        let mut cur = rbp;
        while nframes < MAX_FRAMES
            && cur >= rsp
            && cur.saturating_add(16) <= state.stack_high
            && (cur & 7) == 0
        {
            // SAFETY: `cur..cur + 16` is 8-byte aligned inside the thread's live stack `[rsp, stack_high)`.
            let (next_rbp, ret_ip) = unsafe {
                let p = cur as *const usize;
                (*p, *p.add(1))
            };
            if ret_ip == 0 {
                break;
            }
            frames[nframes] = ret_ip;
            nframes += 1;
            if next_rbp <= cur {
                break;
            }
            cur = next_rbp;
        }
        // Without frame pointers, scan top of stack for return addresses in the main executable.
        if nframes < 6 && state.text_end > state.text_start {
            let mut sp = (rsp + 7) & !7;
            let limit = sp.saturating_add(2048).min(state.stack_high);
            while sp.saturating_add(8) <= limit && nframes < MAX_FRAMES {
                // SAFETY: `sp..sp + 8` is 8-byte aligned inside `[rsp, stack_high)`.
                let w = unsafe { *(sp as *const usize) };
                if w >= state.text_start && w < state.text_end {
                    frames[nframes] = w;
                    nframes += 1;
                }
                sp += 8;
            }
        }
    }

    state.total_faults.fetch_add(1, Ordering::Relaxed);
    let slot = state.recorded.fetch_add(1, Ordering::Relaxed);
    if slot < MAX_ENTRIES {
        // SAFETY: `slot` was uniquely claimed by `fetch_add` and is strictly below `MAX_ENTRIES`.
        unsafe {
            let entry = &mut (*ptr).entries[slot];
            entry.page = page;
            entry.offset_in_page = (addr & (PAGE_SIZE - 1)) as u16;
            entry.kind = range.kind;
            entry.nframes = nframes as u8;
            entry.phase = state.phase.load(Ordering::Relaxed);
            entry.frames = frames;
        }
    }
    true
}

fn kind_name(kind: u8) -> &'static str {
    match kind {
        0 => "mimalloc",
        1 => "heap",
        2 => "anon",
        3 => "file",
        _ => "other",
    }
}

fn format_frame(ip: usize, base: usize, text_start: usize, text_end: usize) -> String {
    if text_end > text_start && ip >= text_start && ip < text_end {
        return format!("+{:#x}", ip - base);
    }
    let mut info: libc::Dl_info = unsafe { std::mem::zeroed() };
    if unsafe { libc::dladdr(ip as *const libc::c_void, &mut info) } != 0 && !info.dli_fname.is_null() {
        let fname = unsafe { CStr::from_ptr(info.dli_fname) }.to_string_lossy();
        let short = fname.rsplit('/').next().unwrap_or(&fname);
        let off = ip.saturating_sub(info.dli_fbase as usize);
        return format!("{short}+{off:#x}");
    }
    format!("{ip:#x}")
}

fn json_escape(s: &str) -> String {
    let mut out = String::with_capacity(s.len() + 2);
    out.push('"');
    for ch in s.chars() {
        match ch {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            c if (c as u32) < 0x20 => out.push_str(&format!("\\u{:04x}", c as u32)),
            c => out.push(c),
        }
    }
    out.push('"');
    out
}

/// Disarm write-watching, aggregate recorded faults, and append one compact JSON line to `path`.
pub fn finish_and_append_jsonl(path: &Path, label: &str) {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    disarm();
    // SAFETY: disarmed, no concurrent signal-handler writers.
    let state = unsafe { &*ptr };
    let total = state.total_faults.load(Ordering::Relaxed);
    let recorded = state.recorded.load(Ordering::Relaxed).min(MAX_ENTRIES);
    let overflow = state.overflow_unprotects.load(Ordering::Relaxed);

    let mut by_kind = [0usize; 4];
    let mut by_phase = [0usize; 4];
    type Key = (u8, u8, u8, [usize; MAX_FRAMES]);
    let mut stacks: HashMap<Key, (usize, usize)> = HashMap::new();

    for i in 0..recorded {
        let e = state.entries[i];
        by_kind[(e.kind as usize).min(3)] += 1;
        by_phase[(e.phase as usize).min(3)] += 1;
        let mut key_frames = [0usize; MAX_FRAMES];
        let n = (e.nframes as usize).min(MAX_FRAMES);
        key_frames[..n].copy_from_slice(&e.frames[..n]);
        let key = (e.kind, e.phase, n as u8, key_frames);
        let entry = stacks.entry(key).or_insert((0, e.page + e.offset_in_page as usize));
        entry.0 += 1;
    }

    let mut ranked: Vec<(Key, usize, usize)> = stacks
        .into_iter()
        .map(|(k, (count, sample))| (k, count, sample))
        .collect();
    ranked.sort_by(|a, b| b.1.cmp(&a.1));

    let mut line = String::with_capacity(4096);
    use std::fmt::Write as _;
    let _ = write!(
        line,
        "{{\"label\":{},\"totalFaults\":{},\"recorded\":{},\"overflowUnprotects\":{},\"watchedVmas\":{},\"watchedBytes\":{},\"byKind\":{{\"mimalloc\":{},\"heap\":{},\"anon\":{},\"file\":{}}},\"byPhase\":[{},{},{},{}],\"stacks\":[",
        json_escape(label),
        total,
        recorded,
        overflow,
        state.nranges,
        state.watched_bytes,
        by_kind[0],
        by_kind[1],
        by_kind[2],
        by_kind[3],
        by_phase[0],
        by_phase[1],
        by_phase[2],
        by_phase[3],
    );
    for (idx, ((kind, phase, nframes, frames), count, sample)) in ranked.iter().take(128).enumerate() {
        if idx > 0 {
            line.push(',');
        }
        let _ = write!(
            line,
            "{{\"count\":{},\"kind\":{},\"phase\":{},\"sample\":\"{:#x}\",\"frames\":[",
            count,
            json_escape(kind_name(*kind)),
            phase,
            sample,
        );
        for f in 0..(*nframes as usize) {
            if f > 0 {
                line.push(',');
            }
            let s = format_frame(frames[f], state.base_addr, state.text_start, state.text_end);
            line.push_str(&json_escape(&s));
        }
        line.push_str("]}");
    }
    line.push_str("]}\n");

    if let Ok(mut file) = OpenOptions::new().create(true).append(true).open(path) {
        let _ = file.write_all(line.as_bytes());
    }
}
