//! Write-protect diagnostic mode (`LEAP_WRITE_WATCH`) for proving a frozen shared base under forks.
//!
//! When enabled (`lane`, `zygote`, `zygote-base`, `zygote-shared`, or `all`), every inherited writable
//! private mapping (including anonymous, mimalloc, file, and DSO/executable `.data`/`.bss` mappings,
//! with only exact process-private intervals such as stack, TLS, `WatchState`, `prepared`,
//! `priv_arena`, unsealed `pub_arena` tail, and the relevant `_mi_page_map` slices subtracted out)
//! is marked `PROT_READ` before/after fork. Any write triggers `SIGSEGV`, which [`handle_segv`]
//! intercepts in an async-signal-safe, allocation-free, lock-free path: it flips the faulting 4 KiB
//! page back to `PROT_READ | PROT_WRITE`, records the faulting instruction and frame-pointer stack
//! into a dedicated `mmap` buffer, and resumes execution.
//!
//! Phase-0 setup writes in a lane are recorded and re-protected back to `PROT_READ` when entering
//! phase 1 ([`set_phase`]), so a setup write can never mask a later module write on the same page.
//! In the zygote, watched ranges remain continuously `PROT_READ` across forks; each subsequent fork
//! incrementally protects only newly sealed `pub_arena` pages and any newly created writable VMAs.
//! Any range/split overflow, `mprotect` failure, or report I/O error aborts immediately; widened
//! reopens or fault/rearm buffer exhaustion set `coverageLost: true` so the gate treats the run as
//! inconclusive.

use std::collections::HashMap;
use std::ffi::CStr;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;
use std::sync::atomic::{AtomicBool, AtomicPtr, AtomicU8, AtomicUsize, Ordering};

const PAGE_SIZE: usize = 4096;
const MAX_RANGES: usize = 16_384;
const MAX_ENTRIES: usize = 131_072;
const MAX_REARM_PAGES: usize = 8192;
const MAX_FRAMES: usize = 14;
const ARCH_GET_FS: libc::c_int = 0x1003;
const NUM_KINDS: usize = 5;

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

    pub fn as_str(self) -> &'static str {
        match self {
            Mode::Off => "off",
            Mode::Lane => "lane",
            Mode::ZygoteBase => "zygote-base",
            Mode::Zygote => "zygote",
            Mode::All => "all",
        }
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
    /// 0 = mimalloc, 1 = heap, 2 = anon, 3 = file, 4 = dso (executable or `.so` `.data`/`.bss`)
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
    zygote_active: AtomicBool,
    phase: AtomicU8,
    logged_init: AtomicBool,
    reported: AtomicBool,
    rearm_overflow: AtomicBool,
    attempt_id: u64,
    base_addr: usize,
    text_start: usize,
    text_end: usize,
    stack_low: usize,
    stack_high: usize,
    nranges: usize,
    watched_bytes: usize,
    base_nranges: usize,
    base_watched_bytes: usize,
    prev_pub_sealed: usize,
    use_base: AtomicBool,
    total_faults: AtomicUsize,
    recorded: AtomicUsize,
    overflow_unprotects: AtomicUsize,
    rearm_count: AtomicUsize,
    rearm_pages: [usize; MAX_REARM_PAGES],
    ranges: [WatchedRange; MAX_RANGES],
    base_ranges: [WatchedRange; MAX_RANGES],
    entries: [FaultEntry; MAX_ENTRIES],
}

const STATE_BYTES: usize = size_of::<WatchState>();

static STATE_PTR: AtomicPtr<WatchState> = AtomicPtr::new(std::ptr::null_mut());
static MAIN_ALT_LO: AtomicUsize = AtomicUsize::new(0);
static MAIN_ALT_HI: AtomicUsize = AtomicUsize::new(0);
static MAIN_FS_BASE: AtomicUsize = AtomicUsize::new(0);
static STATIC_TLS_BYTES: AtomicUsize = AtomicUsize::new(0);

#[inline]
fn zygote_active_fast() -> bool {
    let ptr = STATE_PTR.load(Ordering::Relaxed);
    if ptr.is_null() {
        return false;
    }
    // SAFETY: `WatchState` lives in a process-lifetime `mmap` excluded from write-protection.
    unsafe { (*ptr).zygote_active.load(Ordering::Relaxed) }
}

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
    if !zygote_active_fast() || ptr.is_null() || len == 0 {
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
                1 => return crate::allocator::priv_alloc(layout.size(), layout.align()),
                2 => return crate::allocator::pub_alloc(layout.size(), layout.align()),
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
                1 => return crate::allocator::priv_zalloc(layout.size(), layout.align()),
                2 => return crate::allocator::pub_alloc(layout.size(), layout.align()),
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
    if STATIC_TLS_BYTES.load(Ordering::Acquire) == 0 {
        STATIC_TLS_BYTES.store(crate::allocator::static_tls_bytes(), Ordering::Release);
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

fn active_ranges(state: &WatchState) -> &[WatchedRange] {
    if state.use_base.load(Ordering::Acquire) {
        &state.base_ranges[..state.base_nranges]
    } else {
        &state.ranges[..state.nranges]
    }
}

fn mprotect_checked(start: usize, len: usize, prot: libc::c_int, ctx: &str) {
    if len == 0 {
        return;
    }
    // SAFETY: caller supplies a page-aligned mapped range.
    let rc = unsafe { libc::mprotect(start as *mut libc::c_void, len, prot) };
    if rc != 0 {
        let err = std::io::Error::last_os_error();
        panic!(
            "write_watch: mprotect({ctx}, {start:#x}..{:#x}, prot={prot}) failed: {err}",
            start.saturating_add(len)
        );
    }
}

fn set_prot_ranges(state: &WatchState, prot: libc::c_int, ctx: &str) {
    for &r in active_ranges(state) {
        if r.end > r.start {
            mprotect_checked(r.start, r.end - r.start, prot, ctx);
        }
    }
}

fn push_range(ranges: &mut Vec<WatchedRange>, r: WatchedRange) {
    if r.end > r.start {
        ranges.push(r);
    }
}

/// Subtract sorted non-overlapping `excluded` intervals from `ranges`, returning the surviving
/// watched pieces and the total bytes excluded by subtraction.
fn subtract_excluded(ranges: Vec<WatchedRange>, excluded: &[(usize, usize)]) -> (Vec<WatchedRange>, usize) {
    let mut out = Vec::with_capacity(ranges.len() + excluded.len());
    let mut sub_bytes = 0usize;
    for r in ranges {
        let mut cur = r.start;
        for &(ex_lo, ex_hi) in excluded {
            if ex_hi <= cur {
                continue;
            }
            if ex_lo >= r.end {
                break;
            }
            if ex_lo > cur {
                out.push(WatchedRange { start: cur, end: ex_lo, kind: r.kind, _pad: [0; 7] });
            }
            let cut_lo = cur.max(ex_lo);
            let cut_hi = r.end.min(ex_hi);
            sub_bytes += cut_hi - cut_lo;
            cur = cut_hi;
            if cur >= r.end {
                break;
            }
        }
        if cur < r.end {
            out.push(WatchedRange { start: cur, end: r.end, kind: r.kind, _pad: [0; 7] });
        }
    }
    (out, sub_bytes)
}

fn merge_intervals(mut raw: Vec<(usize, usize)>) -> Vec<(usize, usize)> {
    raw.retain(|&(a, b)| b > a);
    raw.sort_unstable();
    let mut merged: Vec<(usize, usize)> = Vec::with_capacity(raw.len());
    for (lo, hi) in raw {
        let lo = lo & !(PAGE_SIZE - 1);
        let hi = hi.next_multiple_of(PAGE_SIZE);
        if let Some(last) = merged.last_mut() {
            if lo <= last.1 {
                last.1 = last.1.max(hi);
                continue;
            }
        }
        merged.push((lo, hi));
    }
    merged
}

fn coalesce_watched(mut ranges: Vec<WatchedRange>) -> Vec<WatchedRange> {
    ranges.retain(|r| r.end > r.start);
    ranges.sort_unstable_by_key(|r| (r.start, r.end));
    let mut out: Vec<WatchedRange> = Vec::with_capacity(ranges.len());
    for r in ranges {
        if let Some(last) = out.last_mut() {
            if r.start < last.end {
                if r.end > last.end {
                    let tail = WatchedRange { start: last.end, end: r.end, kind: r.kind, _pad: [0; 7] };
                    if tail.kind == last.kind {
                        last.end = tail.end;
                    } else {
                        out.push(tail);
                    }
                }
                continue;
            }
            if r.start == last.end && r.kind == last.kind {
                last.end = r.end;
                continue;
            }
        }
        out.push(r);
    }
    out
}

fn collect_excluded_intervals(state: &WatchState, state_lo: usize, state_hi: usize, stack_probe: usize) -> Vec<(usize, usize)> {
    let mut ex: Vec<(usize, usize)> = Vec::with_capacity(32);
    ex.push((state_lo, state_hi));
    if state.stack_high > state.stack_low {
        ex.push((state.stack_low, state.stack_high));
    }
    ex.push((stack_probe & !(PAGE_SIZE - 1), (stack_probe & !(PAGE_SIZE - 1)).saturating_add(PAGE_SIZE)));
    if let Some((alo, ahi)) = current_alt_stack() {
        ex.push((alo, ahi));
    }
    let main_alt_lo = MAIN_ALT_LO.load(Ordering::Acquire);
    let main_alt_hi = MAIN_ALT_HI.load(Ordering::Acquire);
    if main_alt_hi > main_alt_lo {
        ex.push((main_alt_lo, main_alt_hi));
    }
    let mut tls_below = STATIC_TLS_BYTES.load(Ordering::Acquire);
    if tls_below == 0 {
        tls_below = crate::allocator::static_tls_bytes();
        STATIC_TLS_BYTES.store(tls_below, Ordering::Release);
    }
    for fs in [current_fs_base(), MAIN_FS_BASE.load(Ordering::Acquire)] {
        if fs != 0 {
            // Exact static TLS below `fs_base` (sum of ELF `PT_TLS` `p_memsz`, page-rounded) plus
            // 1 page at `fs_base` for glibc's `struct pthread` TCB, without dropping merged VMAs.
            ex.push((fs.saturating_sub(tls_below), fs.saturating_add(PAGE_SIZE)));
        }
    }
    let (prepared_lo, prepared_hi) = crate::allocator::prepared_arena();
    if prepared_hi > prepared_lo {
        ex.push((prepared_lo, prepared_hi));
    }
    let (priv_lo, priv_hi) = crate::allocator::private_arena();
    if priv_hi > priv_lo {
        ex.push((priv_lo, priv_hi));
    }
    // Exclude only the unsealed tail of `pub_arena` (`[pub_sealed, pub_end)`). The sealed prefix
    // `[pub_base, pub_sealed)` stays watched so any zygote or lane write to published pages traps.
    let (pub_base, pub_sealed, pub_end) = crate::allocator::publish_arena_bounds();
    if pub_base != 0 && pub_end > pub_sealed {
        ex.push((pub_sealed, pub_end));
    }

    // Mimalloc v3's 2-level `_mi_page_map`:
    //   top-level directory: 2 MiB (262,144 entries × 8 B, 1 entry per 512 MiB VA span, shift 29)
    //   each submap: 64 KiB (8,192 entries × 8 B, 1 entry per 64 KiB slice, shift 16)
    // Exclude the top-level directory, ONLY the exact 4 KiB submap page slices covering
    // `prepared_lo..prepared_hi`, and populated submaps for high OS `mmap` VA (`>= 0x4000_0000_0000`,
    // `top_idx >= 0x2_0000`) where fresh lane OS mappings register. Low-VA base mimalloc submaps
    // stay watched (`PROT_READ`).
    let pm_base = crate::allocator::page_map_base();
    if pm_base != 0 {
        const PM_BYTES: usize = 0x20_0000;
        const PM_PAGES: usize = PM_BYTES / PAGE_SIZE;
        const SUBMAP_BYTES: usize = 0x1_0000;
        const TOP_SHIFT: usize = 29;
        const HIGH_TOP_PAGE: usize = (0x4000_0000_0000usize >> TOP_SHIFT) / (PAGE_SIZE / size_of::<usize>());
        ex.push((pm_base, pm_base.saturating_add(PM_BYTES)));

        let mut resident = [0u8; PM_PAGES];
        // SAFETY: `pm_base..pm_base + PM_BYTES` is a valid page-aligned VMA of `PM_PAGES` pages.
        let rc = unsafe { libc::mincore(pm_base as *mut libc::c_void, PM_BYTES, resident.as_mut_ptr()) };
        if rc == 0 {
            if prepared_hi > prepared_lo {
                let first_top = prepared_lo >> TOP_SHIFT;
                let last_top = (prepared_hi - 1) >> TOP_SHIFT;
                for top in first_top..=last_top {
                    let page = (top * size_of::<usize>()) / PAGE_SIZE;
                    if page < PM_PAGES && (resident[page] & 1) != 0 {
                        // SAFETY: `pm_base + top * 8` lies within a resident page of `_mi_page_map`.
                        let sub = unsafe { *((pm_base as *const usize).add(top)) };
                        if sub != 0 {
                            let span_lo = prepared_lo.max(top << TOP_SHIFT);
                            let span_hi = prepared_hi.min((top + 1) << TOP_SHIFT);
                            let (sub_lo, sub_hi) = prepared_submap_slice(span_lo, span_hi);
                            ex.push((sub + sub_lo, sub + sub_hi));
                        }
                    }
                }
            }
            for page in HIGH_TOP_PAGE..PM_PAGES {
                if (resident[page] & 1) == 0 {
                    continue;
                }
                let base_ptr = (pm_base + page * PAGE_SIZE) as *const usize;
                for slot in 0..(PAGE_SIZE / size_of::<usize>()) {
                    // SAFETY: `base_ptr.add(slot)` lies within a resident page of `_mi_page_map`.
                    let sub = unsafe { *base_ptr.add(slot) };
                    if sub != 0 {
                        ex.push((sub, sub.saturating_add(SUBMAP_BYTES)));
                    }
                }
            }
        }
    }
    merge_intervals(ex)
}

fn prepared_submap_slice(span_lo: usize, span_hi: usize) -> (usize, usize) {
    const SLICE_SHIFT: usize = 16;
    const SUB_MASK: usize = (1 << 13) - 1;
    let sub_lo = ((span_lo >> SLICE_SHIFT) & SUB_MASK) * size_of::<usize>();
    let sub_hi = ((((span_hi - 1) >> SLICE_SHIFT) & SUB_MASK) + 1) * size_of::<usize>();
    (sub_lo, sub_hi)
}

fn is_pthread_cached_stack(guard_len: usize, vma_len: usize) -> bool {
    guard_len == PAGE_SIZE
        && matches!(
            vma_len,
            0x1f_f000 | 0x20_0000 | 0x20_1000 | 0x7f_f000 | 0x80_0000 | 0x80_1000
        )
}

fn scan_rw_vmas(exe_str: Option<&str>) -> (Vec<WatchedRange>, usize, usize) {
    let maps = std::fs::read_to_string("/proc/self/maps").expect("/proc/self/maps");
    let mut raw = Vec::with_capacity(256);
    let mut excluded_vmas = 0usize;
    let mut excluded_bytes = 0usize;
    let mut prev_dso_rw_end = 0usize;
    let mut prev_guard_end = 0usize;
    let mut prev_guard_len = 0usize;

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
        let len = end.saturating_sub(start);
        if perms == "---p" && path.is_empty() {
            prev_guard_end = end;
            prev_guard_len = len;
            prev_dso_rw_end = 0;
            continue;
        }
        if perms != "rw-p" {
            prev_guard_end = 0;
            prev_guard_len = 0;
            prev_dso_rw_end = 0;
            continue;
        }
        let guard_len = if start == prev_guard_end { prev_guard_len } else { 0 };
        prev_guard_end = 0;
        prev_guard_len = 0;
        let is_dso_file = !path.is_empty() && !path.starts_with('[') && is_dso_or_exe(path, exe_str);
        let is_adjacent_bss = path.is_empty() && start == prev_dso_rw_end;
        prev_dso_rw_end = if is_dso_file { end } else { 0 };

        if matches!(path, "[stack]" | "[vvar]" | "[vdso]" | "[vsyscall]" | "[vvar_vclock]")
            || (path.is_empty() && is_pthread_cached_stack(guard_len, len))
        {
            excluded_vmas += 1;
            excluded_bytes += len;
            continue;
        }

        let kind = if is_dso_file || is_adjacent_bss {
            4u8
        } else if path == "[anon:mimalloc]" {
            0u8
        } else if path == "[heap]" {
            1u8
        } else if path.is_empty() || path.starts_with("[anon:") {
            2u8
        } else {
            3u8
        };
        push_range(&mut raw, WatchedRange { start, end, kind, _pad: [0; 7] });
    }
    (raw, excluded_vmas, excluded_bytes)
}

/// Called in the zygote right before `fork()` of a lane.
///
/// In `Mode::All` / `Mode::Zygote` / `Mode::ZygoteBase`, already-watched pages stay continuously
/// `PROT_READ` across forks (zero unprotected window): only newly sealed `pub_arena` pages and any
/// newly created writable VMAs are added and protected before `fork()`.
pub fn before_fork() {
    if !enabled() {
        return;
    }
    let _priv = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_private);
    let ptr = ensure_state();
    // SAFETY: single-threaded zygote owns `WatchState` outside signal delivery.
    let state = unsafe { &mut *ptr };

    if !crate::allocator::base_frozen() {
        // Called from `Zygote::freeze_base()` before `allocator::freeze_base()` to snapshot
        // pre-freeze base ranges for `Mode::ZygoteBase` without arming `PROT_READ` prematurely.
        let state_lo = ptr as usize;
        let state_hi = state_lo + state_alloc_len();
        let stack_probe = (&state_lo as *const usize) as usize;
        let exe = std::fs::read_link("/proc/self/exe").ok();
        let exe_str = exe.as_ref().and_then(|p| p.to_str());
        let excluded = collect_excluded_intervals(state, state_lo, state_hi, stack_probe);
        let (raw, _, _) = scan_rw_vmas(exe_str);
        let (watched, _) = subtract_excluded(raw, &excluded);
        let merged = coalesce_watched(watched);
        assert!(
            merged.len() <= MAX_RANGES,
            "write_watch: {} base ranges exceed MAX_RANGES ({MAX_RANGES}); aborting to avoid silent coverage loss",
            merged.len()
        );
        let watched_bytes: usize = merged.iter().map(|r| r.end - r.start).sum();
        state.base_ranges[..merged.len()].copy_from_slice(&merged);
        state.base_nranges = merged.len();
        state.base_watched_bytes = watched_bytes;
        return;
    }

    // If the zygote itself faulted on any watched page since the previous fork, re-arm those pages
    // back to `PROT_READ` so the next child never inherits them writable.
    if state.active.load(Ordering::Acquire) {
        let dirty = state.rearm_count.swap(0, Ordering::AcqRel).min(MAX_REARM_PAGES);
        for i in 0..dirty {
            let page = state.rearm_pages[i];
            if page != 0 {
                mprotect_checked(page, PAGE_SIZE, libc::PROT_READ, "zygote-rearm-before-fork");
            }
        }
    }

    if mode() == Mode::ZygoteBase && state.base_nranges > 0 {
        // Frozen-base ranges remain continuously `PROT_READ`; re-arm only if previously disarmed.
        if !state.active.load(Ordering::Acquire) {
            state.use_base.store(true, Ordering::Release);
            state.active.store(true, Ordering::Release);
            set_prot_ranges(state, libc::PROT_READ, "zygote-base-rearm");
            state.zygote_active.store(true, Ordering::Release);
        }
        return;
    }

    let state_lo = ptr as usize;
    let state_hi = state_lo + state_alloc_len();
    let stack_probe = (&state_lo as *const usize) as usize;
    let exe = std::fs::read_link("/proc/self/exe").ok();
    let exe_str = exe.as_ref().and_then(|p| p.to_str());
    let (_, cur_pub_sealed, _) = crate::allocator::publish_arena_bounds();

    let excluded = collect_excluded_intervals(state, state_lo, state_hi, stack_probe);
    let (raw, excluded_vmas, mut excluded_bytes) = scan_rw_vmas(exe_str);
    let (newly_found, sub_bytes) = subtract_excluded(raw, &excluded);
    excluded_bytes += sub_bytes;

    let already_active = state.active.load(Ordering::Acquire);
    let merged = if already_active {
        // Keep every already-watched (`r--p`) range and merge in newly discovered `rw-p` ranges.
        let mut combined = Vec::with_capacity(state.nranges + newly_found.len());
        combined.extend_from_slice(&state.ranges[..state.nranges]);
        combined.extend_from_slice(&newly_found);
        coalesce_watched(combined)
    } else {
        coalesce_watched(newly_found.clone())
    };

    assert!(
        merged.len() <= MAX_RANGES,
        "write_watch: {} watched ranges exceed MAX_RANGES ({MAX_RANGES}); aborting to avoid silent coverage loss",
        merged.len()
    );
    let watched_bytes: usize = merged.iter().map(|r| r.end - r.start).sum();
    state.ranges[..merged.len()].copy_from_slice(&merged);
    state.nranges = merged.len();
    state.watched_bytes = watched_bytes;
    state.prev_pub_sealed = cur_pub_sealed;

    if state.base_nranges == 0 {
        state.base_ranges[..merged.len()].copy_from_slice(&merged);
        state.base_nranges = merged.len();
        state.base_watched_bytes = watched_bytes;
    }

    if mode().watch_zygote() {
        state.use_base.store(mode() == Mode::ZygoteBase, Ordering::Release);
        state.active.store(true, Ordering::Release);
        if already_active {
            // Only protect the newly discovered ranges (existing ranges stayed `PROT_READ`).
            for &r in &newly_found {
                mprotect_checked(r.start, r.end - r.start, libc::PROT_READ, "zygote-incremental-arm");
            }
        } else {
            set_prot_ranges(state, libc::PROT_READ, "zygote-arm");
        }
        state.zygote_active.store(true, Ordering::Release);
    }

    if !state.logged_init.swap(true, Ordering::Relaxed) {
        eprintln!(
            "[write-watch] mode={} armed={} ranges ({:.1} MiB) excluded={} VMAs ({:.1} MiB)",
            mode().as_str(),
            state.nranges,
            watched_bytes as f64 / (1024.0 * 1024.0),
            excluded_vmas,
            excluded_bytes as f64 / (1024.0 * 1024.0),
        );
    }
}

/// Called immediately inside `fork_process()`'s child branch (`pid == 0`) before any child setup
/// runs, so zygote counts are cleared once at process birth and every subsequent child write fault
/// (including during early child setup) is preserved and counted.
pub(crate) fn on_fork_child_early() {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: freshly forked child owns its private copy of `WatchState`.
    let state = unsafe { &mut *ptr };
    state.zygote_active.store(false, Ordering::Release);
    state.reported.store(false, Ordering::Release);
    state.rearm_overflow.store(false, Ordering::Release);
    state.phase.store(0, Ordering::Relaxed);
    state.total_faults.store(0, Ordering::Relaxed);
    state.recorded.store(0, Ordering::Relaxed);
    state.overflow_unprotects.store(0, Ordering::Relaxed);
    state.rearm_count.store(0, Ordering::Relaxed);
}

/// Called in the forked child lane after `fork()`. Records `attempt_id` (and disarms inherited
/// zygote protections when lane watching is off) without discarding any faults recorded since `fork()`.
pub fn in_child_reset(attempt_id: u64) {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: freshly forked child owns its private copy of `WatchState`.
    let state = unsafe { &mut *ptr };
    state.zygote_active.store(false, Ordering::Release);
    state.attempt_id = attempt_id;
    if !mode().watch_lane() {
        if state.active.swap(false, Ordering::AcqRel) {
            set_prot_ranges(state, libc::PROT_READ | libc::PROT_WRITE, "child-unprotect");
        }
    }
}

/// Arm write-protection in a lane right after `fork()` and `in_child_reset()`.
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
    set_prot_ranges(state, libc::PROT_READ, "lane-arm");
}

/// Confirm write-protection is active in the zygote right after `fork()`.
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
    if !state.active.load(Ordering::Acquire) {
        state.use_base.store(mode() == Mode::ZygoteBase, Ordering::Release);
        state.active.store(true, Ordering::Release);
        set_prot_ranges(state, libc::PROT_READ, "zygote-arm-after-fork");
    }
    state.zygote_active.store(true, Ordering::Release);
}

/// Disarm write-protection and restore `PROT_READ | PROT_WRITE` on watched ranges.
pub fn disarm() {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: `WatchState` stays mapped for the lifetime of the process.
    let state = unsafe { &*ptr };
    state.zygote_active.store(false, Ordering::Release);
    if state.active.swap(false, Ordering::AcqRel) {
        set_prot_ranges(state, libc::PROT_READ | libc::PROT_WRITE, "disarm");
    }
}

/// Tag subsequent faults with a phase number (0=setup/layer, 1=build, 2=teardown).
///
/// When a lane leaves phase 0 for phase 1, every page opened read-write during setup is
/// re-protected back to `PROT_READ` so a setup write cannot mask a later module write on the same
/// 4 KiB page.
pub fn set_phase(phase: u8) {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: `WatchState` stays mapped for the lifetime of the process.
    let state = unsafe { &*ptr };
    let prev = state.phase.swap(phase, Ordering::AcqRel);
    if prev == 0
        && phase == 1
        && state.active.load(Ordering::Acquire)
        && !state.zygote_active.load(Ordering::Acquire)
    {
        let count = state.rearm_count.swap(0, Ordering::AcqRel).min(MAX_REARM_PAGES);
        for i in 0..count {
            let page = state.rearm_pages[i];
            if page != 0 {
                mprotect_checked(page, PAGE_SIZE, libc::PROT_READ, "lane-phase1-rearm");
            }
        }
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
    let phase = state.phase.load(Ordering::Relaxed);
    if rc == 0 {
        if phase == 0 || state.zygote_active.load(Ordering::Relaxed) {
            let rslot = state.rearm_count.fetch_add(1, Ordering::Relaxed);
            if rslot < MAX_REARM_PAGES {
                // SAFETY: `rslot` was uniquely claimed by `fetch_add` and is `< MAX_REARM_PAGES`.
                unsafe { (*ptr).rearm_pages[rslot] = page };
            } else {
                state.rearm_overflow.store(true, Ordering::Release);
            }
        }
    } else {
        // Fallback if VMA splitting hit `vm.max_map_count`: unprotect a larger aligned span within `range`
        // and flag coverage loss so the gate marks the run inconclusive.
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
            entry.phase = phase;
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
        4 => "dso",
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

fn append_jsonl_strict(path: &Path, line: &str) {
    let mut file = OpenOptions::new()
        .create(true)
        .append(true)
        .open(path)
        .unwrap_or_else(|e| panic!("write_watch: open {} failed: {e}", path.display()));
    file.write_all(line.as_bytes())
        .unwrap_or_else(|e| panic!("write_watch: write {} failed: {e}", path.display()));
}

/// Append the build-level mode header line once in the zygote so the summarizer knows which roles
/// are required.
pub fn log_header(path: &Path) {
    if !enabled() {
        return;
    }
    let _priv = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_private);
    let line = format!(
        "{{\"record\":\"header\",\"mode\":{},\"watchLane\":{},\"watchZygote\":{}}}\n",
        json_escape(mode().as_str()),
        mode().watch_lane(),
        mode().watch_zygote(),
    );
    append_jsonl_strict(path, &line);
}

/// Append a lane dispatch record BEFORE `fork()` so every spawned attempt (including retries and
/// crashed/killed lanes) must reconcile with a terminal lane report.
pub fn log_dispatch(path: &Path, attempt_id: u64, lane: usize, module: &str) {
    if !enabled() {
        return;
    }
    let _priv = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_private);
    let line = format!(
        "{{\"record\":\"dispatch\",\"attemptId\":{attempt_id},\"lane\":{lane},\"module\":{}}}\n",
        json_escape(module),
    );
    append_jsonl_strict(path, &line);
}

/// Disarm write-watching, aggregate recorded faults, and append one compact JSON line to `path`.
/// Aborts on any file open or write failure so missing reports can never pass silently.
pub fn finish_and_append_jsonl(path: &Path, role: &str, label: &str, status: &str) {
    let ptr = STATE_PTR.load(Ordering::Acquire);
    if ptr.is_null() {
        return;
    }
    // SAFETY: `WatchState` stays mapped for the lifetime of the process.
    let state = unsafe { &*ptr };
    if state.reported.swap(true, Ordering::AcqRel) {
        return;
    }
    disarm();
    let total = state.total_faults.load(Ordering::Relaxed);
    let recorded_raw = state.recorded.load(Ordering::Relaxed);
    let recorded = recorded_raw.min(MAX_ENTRIES);
    let faults_dropped = total.saturating_sub(recorded);
    let overflow = state.overflow_unprotects.load(Ordering::Relaxed);
    let rearm_overflow = state.rearm_overflow.load(Ordering::Acquire);
    let coverage_lost = overflow > 0 || faults_dropped > 0 || rearm_overflow;

    let mut by_kind = [0usize; NUM_KINDS];
    let mut by_phase = [0usize; 4];
    type Key = (u8, u8, u8, [usize; MAX_FRAMES]);
    let mut stacks: HashMap<Key, (usize, usize)> = HashMap::new();

    for i in 0..recorded {
        let e = state.entries[i];
        by_kind[(e.kind as usize).min(NUM_KINDS - 1)] += 1;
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
        "{{\"record\":\"report\",\"role\":{},\"attemptId\":{},\"label\":{},\"status\":{},\"totalFaults\":{},\"recorded\":{},\"faultsDropped\":{},\"overflowUnprotects\":{},\"rearmOverflow\":{},\"coverageLost\":{},\"watchedVmas\":{},\"watchedBytes\":{},\"byKind\":{{\"mimalloc\":{},\"heap\":{},\"anon\":{},\"file\":{},\"dso\":{}}},\"byPhase\":[{},{},{},{}],\"stacks\":[",
        json_escape(role),
        state.attempt_id,
        json_escape(label),
        json_escape(status),
        total,
        recorded,
        faults_dropped,
        overflow,
        rearm_overflow,
        coverage_lost,
        state.nranges,
        state.watched_bytes,
        by_kind[0],
        by_kind[1],
        by_kind[2],
        by_kind[3],
        by_kind[4],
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

    append_jsonl_strict(path, &line);
}

/// RAII guard installed in every forked lane so an unwinding panic still emits a terminal
/// write-watch report (`status = "panic"`) before process exit.
pub struct LaneReportGuard {
    path: PathBuf,
    label: String,
    active: bool,
}

impl LaneReportGuard {
    pub fn new(path: PathBuf, label: String) -> Self {
        Self { path, label, active: mode().watch_lane() }
    }

    pub fn set_label(&mut self, label: String) {
        self.label = label;
    }

    pub fn finish_normal(mut self) {
        if self.active {
            self.active = false;
            finish_and_append_jsonl(&self.path, "lane", &self.label, "normal");
        }
    }
}

impl Drop for LaneReportGuard {
    fn drop(&mut self) {
        if self.active {
            self.active = false;
            finish_and_append_jsonl(&self.path, "lane", &self.label, "panic");
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prepared_submap_slice_precedence() {
        // One 64 KiB slice at offset 0 of a 512 MiB span -> bytes [0, 8).
        assert_eq!(prepared_submap_slice(0x2000_0000, 0x2001_0000), (0, 8));
        // Full 512 MiB span -> bytes [0, 65536).
        assert_eq!(prepared_submap_slice(0x2000_0000, 0x4000_0000), (0, 65536));
        // Partial middle span (16 MiB = 256 slices starting at slice 100) -> [800, 2848).
        let base = 0x2000_0000usize + (100 << 16);
        assert_eq!(prepared_submap_slice(base, base + (256 << 16)), (800, 2848));
    }

    #[test]
    fn pthread_cached_stack_filter_is_exact() {
        assert!(is_pthread_cached_stack(PAGE_SIZE, 0x20_0000));
        assert!(is_pthread_cached_stack(PAGE_SIZE, 0x80_0000));
        assert!(!is_pthread_cached_stack(0, 0x20_0000));
        assert!(!is_pthread_cached_stack(PAGE_SIZE * 2, 0x20_0000));
        assert!(!is_pthread_cached_stack(PAGE_SIZE, 0x40_0000));
        assert!(!is_pthread_cached_stack(PAGE_SIZE, 0x1_0000));
    }
}
