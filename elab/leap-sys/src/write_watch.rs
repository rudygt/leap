#![forbid(unsafe_code)]
//! Write-protect diagnostic mode (`LEAP_WRITE_WATCH`) for proving a frozen shared base under forks.
//!
//! When enabled (`lane`, `zygote`, `zygote-base`, `zygote-shared`, or `all`), every inherited writable
//! private mapping (including anonymous, mimalloc, file, and DSO/executable `.data`/`.bss` mappings,
//! with only exact process-private intervals such as stack, TLS, `WatchState`, `priv_arena`, and the
//! unsealed `pub_arena` tail subtracted out) is marked `PROT_READ` before/after fork. Any write
//! triggers `SIGSEGV`, which `write_watch.c` intercepts in an async-signal-safe, allocation-free,
//! lock-free path: it flips the faulting 4 KiB page back to `PROT_READ | PROT_WRITE`, records the
//! faulting instruction and frame-pointer stack into a dedicated `mmap` buffer, and resumes.
//!
//! Phase-0 setup writes in a lane are recorded and re-protected back to `PROT_READ` when entering
//! phase 1 ([`set_phase`]), so a setup write can never mask a later module write on the same page.
//! In the zygote, watched ranges remain continuously `PROT_READ` across forks; each subsequent fork
//! incrementally protects only newly sealed `pub_arena` pages and any newly created writable VMAs.
//! Any range/split overflow, `mprotect` failure, or report I/O error aborts immediately; widened
//! reopens, fault/rearm buffer exhaustion, or unexpected `EFAULT`s set `coverageLost: true` so the
//! gate treats the run as inconclusive.

use std::collections::HashMap;
use std::fs::OpenOptions;
use std::io::Write;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use crate::allocator::{self, WwFaultEntry, WwRange, WwSummary};

const PAGE_SIZE: usize = 4096;
const MAX_RANGES: usize = 16_384;
const MAX_FRAMES: usize = 14;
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

/// Record the calling thread's alternate signal stack and TLS base (`fs_base`) so `before_fork`
/// excludes them from `PROT_READ` in `Mode::Zygote` (where the initial `main` thread stays alive
/// waiting in `join()` and can still receive `SIGCHLD`).
pub fn register_current_thread() {
    if !enabled() {
        return;
    }
    allocator::leap_ww_register_current_thread();
}

/// Allocate the next monotonic attempt ID inside `WatchState` (zero `.bss` writes).
pub fn next_attempt_id() -> u64 {
    ensure_state();
    allocator::leap_ww_next_attempt_id()
}

fn executable_text_bounds() -> (usize, usize) {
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
    if lo == usize::MAX { (0, 0) } else { (lo, hi) }
}

fn ensure_state() {
    let (text_start, text_end) = executable_text_bounds();
    allocator::leap_ww_init_state(text_start, text_end);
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

fn push_range(ranges: &mut Vec<WwRange>, r: WwRange) {
    if r.end > r.start {
        ranges.push(r);
    }
}

/// Subtract sorted non-overlapping `excluded` intervals from `ranges`, returning the surviving
/// watched pieces and the total bytes excluded by subtraction.
fn subtract_excluded(ranges: Vec<WwRange>, excluded: &[(usize, usize)]) -> (Vec<WwRange>, usize) {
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
                out.push(WwRange { start: cur, end: ex_lo, kind: r.kind, _pad: [0; 7] });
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
            out.push(WwRange { start: cur, end: r.end, kind: r.kind, _pad: [0; 7] });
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

fn coalesce_watched(mut ranges: Vec<WwRange>) -> Vec<WwRange> {
    ranges.retain(|r| r.end > r.start);
    ranges.sort_unstable_by_key(|r| (r.start, r.end));
    let mut out: Vec<WwRange> = Vec::with_capacity(ranges.len());
    for r in ranges {
        if let Some(last) = out.last_mut() {
            if r.start < last.end {
                if r.end > last.end {
                    let tail = WwRange { start: last.end, end: r.end, kind: r.kind, _pad: [0; 7] };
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

fn collect_excluded_intervals() -> Vec<(usize, usize)> {
    let mut lo_buf = [0usize; 16];
    let mut hi_buf = [0usize; 16];
    let n = allocator::leap_ww_collect_thread_exclusions(lo_buf.as_mut_ptr(), hi_buf.as_mut_ptr(), lo_buf.len());
    let mut ex: Vec<(usize, usize)> = Vec::with_capacity(n + 4);
    for i in 0..n {
        ex.push((lo_buf[i], hi_buf[i]));
    }
    let (priv_lo, priv_hi) = allocator::private_arena();
    if priv_hi > priv_lo {
        ex.push((priv_lo, priv_hi));
    }
    let mut meta_lo = [0usize; 8];
    let mut meta_hi = [0usize; 8];
    let meta_n = allocator::leap_allocator_dontfork_meta_ranges(meta_lo.as_mut_ptr(), meta_hi.as_mut_ptr(), meta_lo.len());
    for i in 0..meta_n {
        if meta_hi[i] > meta_lo[i] {
            ex.push((meta_lo[i], meta_hi[i]));
        }
    }
    // Exclude only the unsealed tails of all publish sub-regions (`dense`, `ded`, `eph`, `simp`,
    // `inst`, `views`) and contiguous page-sealed `MapVec`/`Slab` zygote append regions. All sealed
    // prefixes and base mimalloc arenas stay watched (`PROT_READ`), because forked lanes allocate
    // exclusively from their own post-fork `lane_arena`.
    let mut tail_lo = [0usize; 160];
    let mut tail_hi = [0usize; 160];
    let tail_n = allocator::leap_allocator_pub_unsealed_tails(tail_lo.as_mut_ptr(), tail_hi.as_mut_ptr(), tail_lo.len());
    for i in 0..tail_n {
        if tail_hi[i] > tail_lo[i] {
            ex.push((tail_lo[i], tail_hi[i]));
        }
    }
    merge_intervals(ex)
}

fn is_pthread_cached_stack(guard_len: usize, vma_len: usize) -> bool {
    guard_len == PAGE_SIZE
        && matches!(
            vma_len,
            0x1f_f000 | 0x20_0000 | 0x20_1000 | 0x7f_f000 | 0x80_0000 | 0x80_1000
        )
}

fn scan_rw_vmas(exe_str: Option<&str>) -> (Vec<WwRange>, usize, usize) {
    let maps = std::fs::read_to_string("/proc/self/maps").expect("/proc/self/maps");
    let (pub_lo, _, pub_hi) = allocator::publish_arena_bounds();
    let (priv_lo, priv_hi) = allocator::private_arena();
    let overlaps_arena = |s: usize, e: usize| -> bool {
        (pub_hi > pub_lo && s < pub_hi && e > pub_lo)
            || (priv_hi > priv_lo && s < priv_hi && e > priv_lo)
            || allocator::leap_allocator_overlaps_append_region(s, e)
    };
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
            || (path.is_empty() && !overlaps_arena(start, end) && is_pthread_cached_stack(guard_len, len))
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
        push_range(&mut raw, WwRange { start, end, kind, _pad: [0; 7] });
    }
    (raw, excluded_vmas, excluded_bytes)
}

/// Called in the zygote right before `fork()` of a lane or helper.
///
/// In `Mode::All` / `Mode::Zygote` / `Mode::ZygoteBase`, already-watched pages stay continuously
/// `PROT_READ` across forks (zero unprotected window): only newly sealed `pub_arena` pages and any
/// newly created writable VMAs are added and protected before `fork()`.
pub fn before_fork() {
    if !enabled() {
        return;
    }
    let _priv = allocator::zygote_routing().then(allocator::enter_zygote_private);
    ensure_state();

    if !allocator::base_frozen() {
        let exe = std::fs::read_link("/proc/self/exe").ok();
        let exe_str = exe.as_ref().and_then(|p| p.to_str());
        let excluded = collect_excluded_intervals();
        let (raw, _, _) = scan_rw_vmas(exe_str);
        let (watched, _) = subtract_excluded(raw, &excluded);
        let merged = coalesce_watched(watched);
        assert!(
            merged.len() <= MAX_RANGES,
            "write_watch: {} base ranges exceed MAX_RANGES ({MAX_RANGES}); aborting to avoid silent coverage loss",
            merged.len()
        );
        let watched_bytes: usize = merged.iter().map(|r| r.end - r.start).sum();
        allocator::leap_ww_set_base_ranges(merged.as_ptr(), merged.len(), watched_bytes);
        return;
    }

    allocator::leap_ww_rearm_zygote_dirty();

    if mode() == Mode::ZygoteBase && allocator::leap_ww_base_nranges() > 0 {
        allocator::leap_ww_arm_zygote_base_if_inactive();
        return;
    }

    let exe = std::fs::read_link("/proc/self/exe").ok();
    let exe_str = exe.as_ref().and_then(|p| p.to_str());
    let (_, cur_pub_sealed, _) = allocator::publish_arena_bounds();

    let excluded = collect_excluded_intervals();
    let (raw, excluded_vmas, mut excluded_bytes) = scan_rw_vmas(exe_str);
    let (newly_found, sub_bytes) = subtract_excluded(raw, &excluded);
    excluded_bytes += sub_bytes;

    let already_active = allocator::leap_ww_is_active();
    let merged = if already_active {
        let existing_n = allocator::leap_ww_nranges();
        let mut combined = vec![WwRange { start: 0, end: 0, kind: 0, _pad: [0; 7] }; existing_n];
        let copied = allocator::leap_ww_copy_ranges(combined.as_mut_ptr(), existing_n);
        combined.truncate(copied);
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
    allocator::leap_ww_install_ranges_and_arm(
        merged.as_ptr(),
        merged.len(),
        watched_bytes,
        cur_pub_sealed,
        mode().watch_zygote(),
        mode() == Mode::ZygoteBase,
        newly_found.as_ptr(),
        newly_found.len(),
    );

    if allocator::leap_ww_claim_logged_init() {
        eprintln!(
            "[write-watch] mode={} armed={} ranges ({:.1} MiB) excluded={} VMAs ({:.1} MiB)",
            mode().as_str(),
            merged.len(),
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
    allocator::leap_ww_on_fork_child_early();
}

/// Called in the forked child lane or helper after `fork()`. Records `attempt_id` (and disarms
/// inherited zygote protections when lane watching is off) without discarding any faults since `fork()`.
pub fn in_child_reset(attempt_id: u64) {
    allocator::leap_ww_in_child_reset(attempt_id, mode().watch_lane());
}

/// Arm write-protection in a lane or helper right after `fork()` and `in_child_reset()`.
pub fn arm_lane() {
    if !mode().watch_lane() {
        return;
    }
    allocator::leap_ww_arm_lane();
}

/// Confirm write-protection is active in the zygote right after `fork()`.
pub fn arm_zygote() {
    if !mode().watch_zygote() {
        return;
    }
    allocator::leap_ww_arm_zygote(mode() == Mode::ZygoteBase);
}

/// Disarm write-protection and restore `PROT_READ | PROT_WRITE` on watched ranges.
pub fn disarm() {
    allocator::leap_ww_disarm();
}

/// Tag subsequent faults with a phase number (0=setup/layer, 1=build, 2=teardown).
///
/// When a lane leaves phase 0 for phase 1, every page opened read-write during setup is
/// re-protected back to `PROT_READ` so a setup write cannot mask a later module write on the same
/// 4 KiB page.
pub fn set_phase(phase: u8) {
    allocator::leap_ww_set_phase(phase);
}

/// Record an unexpected `EFAULT` during watch mode so the gate marks the run inconclusive.
pub fn note_unexpected_efault() {
    allocator::leap_ww_note_unexpected_efault();
}

/// Async-signal-safe `SIGSEGV` handler hook. Returns `true` if `addr` was a write fault on a
/// watched page and the page has been unprotected so execution can resume.
pub fn handle_segv(addr: usize, context: *const libc::c_void) -> bool {
    allocator::leap_ww_handle_segv(addr, context)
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
    let mut buf = [0u8; 256];
    let n = allocator::leap_ww_format_dladdr(ip, buf.as_mut_ptr(), buf.len());
    if n > 0 {
        return String::from_utf8_lossy(&buf[..n]).into_owned();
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
    let _priv = allocator::zygote_routing().then(allocator::enter_zygote_private);
    ensure_state();
    let line = format!(
        "{{\"record\":\"header\",\"mode\":{},\"watchLane\":{},\"watchZygote\":{}}}\n",
        json_escape(mode().as_str()),
        mode().watch_lane(),
        mode().watch_zygote(),
    );
    append_jsonl_strict(path, &line);
}

/// Append a lane or helper dispatch record BEFORE `fork()` so every spawned attempt (including
/// retries, helper forks, and crashed/killed children) must reconcile with a terminal report.
pub fn log_dispatch(path: &Path, attempt_id: u64, lane: usize, module: &str) {
    if !enabled() {
        return;
    }
    let _priv = allocator::zygote_routing().then(allocator::enter_zygote_private);
    let line = format!(
        "{{\"record\":\"dispatch\",\"attemptId\":{attempt_id},\"lane\":{lane},\"module\":{}}}\n",
        json_escape(module),
    );
    append_jsonl_strict(path, &line);
}

/// Disarm write-watching, aggregate recorded faults, and append one compact JSON line to `path`.
/// Aborts on any file open or write failure so missing reports can never pass silently.
pub fn finish_and_append_jsonl(path: &Path, role: &str, label: &str, status: &str) {
    let mut summary = WwSummary::default();
    if !allocator::leap_ww_finish_snapshot(&mut summary) {
        return;
    }
    let faults_dropped = summary.total_faults.saturating_sub(summary.recorded);
    let coverage_lost = summary.overflow_unprotects > 0
        || faults_dropped > 0
        || summary.rearm_overflow
        || summary.unexpected_efaults > 0;

    let mut by_kind = [0usize; NUM_KINDS];
    let mut by_phase = [0usize; 4];
    type Key = (u8, u8, u8, [usize; MAX_FRAMES]);
    let mut stacks: HashMap<Key, (usize, usize)> = HashMap::new();

    let mut e = WwFaultEntry {
        page: 0,
        offset_in_page: 0,
        kind: 0,
        nframes: 0,
        phase: 0,
        _pad: [0; 3],
        frames: [0; MAX_FRAMES],
    };
    for i in 0..summary.recorded {
        if !allocator::leap_ww_get_entry(i, &mut e) {
            break;
        }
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
        "{{\"record\":\"report\",\"role\":{},\"attemptId\":{},\"label\":{},\"status\":{},\"totalFaults\":{},\"recorded\":{},\"faultsDropped\":{},\"overflowUnprotects\":{},\"unexpectedEfaults\":{},\"rearmOverflow\":{},\"coverageLost\":{},\"watchedVmas\":{},\"watchedBytes\":{},\"byKind\":{{\"mimalloc\":{},\"heap\":{},\"anon\":{},\"file\":{},\"dso\":{}}},\"byPhase\":[{},{},{},{}],\"stacks\":[",
        json_escape(role),
        summary.attempt_id,
        json_escape(label),
        json_escape(status),
        summary.total_faults,
        summary.recorded,
        faults_dropped,
        summary.overflow_unprotects,
        summary.unexpected_efaults,
        summary.rearm_overflow,
        coverage_lost,
        summary.nranges,
        summary.watched_bytes,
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
            let s = format_frame(frames[f], summary.base_addr, summary.text_start, summary.text_end);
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

    fn smaps_perms(addr: usize) -> Option<String> {
        let maps = std::fs::read_to_string("/proc/self/maps").ok()?;
        for line in maps.lines() {
            let mut parts = line.split_whitespace();
            let range = parts.next()?;
            let perms = parts.next()?;
            let (a, b) = range.split_once('-')?;
            let start = usize::from_str_radix(a, 16).ok()?;
            let end = usize::from_str_radix(b, 16).ok()?;
            if addr >= start && addr < end {
                return Some(perms.to_string());
            }
        }
        None
    }

    fn run_in_single_thread_subproc(test_name: &str) -> bool {
        const ENV_KEY: &str = "LEAP_WW_SINGLE_THREAD_TEST";
        if std::env::var_os(ENV_KEY).is_some() {
            return false;
        }
        let exe = std::env::current_exe().expect("current test binary");
        let out = std::process::Command::new(exe)
            .args(["--exact", test_name, "--nocapture", "--test-threads=1"])
            .env(ENV_KEY, "1")
            .env("LEAP_WRITE_WATCH", "all")
            .env("LEAP_DEBUG_RET_PROT_NONE", "1")
            .output()
            .expect("spawn single-thread write_watch test");
        assert!(
            out.status.success(),
            "single-thread subproc failed ({}):\nstdout:\n{}\nstderr:\n{}",
            out.status,
            String::from_utf8_lossy(&out.stdout),
            String::from_utf8_lossy(&out.stderr),
        );
        true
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

    #[test]
    fn write_watch_six_regions_and_prot_none_fault_path() {
        if run_in_single_thread_subproc("write_watch::tests::write_watch_six_regions_and_prot_none_fault_path") {
            return;
        }
        let zpid = match crate::process::fork_child_pidfd("ww-six-regions").expect("fork ww test") {
            Some((pid, _fd)) => pid,
            None => {
                allocator::leap_ww_install_test_segv_handler();
                register_current_thread();
                allocator::freeze_base();
                allocator::set_zygote_default_private();

                // Allocate one item in each of the 6 publish sub-regions and write to its
                // unsealed tail before sealing: must incur zero faults.
                let dense_p = {
                    let _g = allocator::enter_zygote_dense();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 0x101);
                    p
                };
                let ded_p = allocator::pub_alloc_pages(4096) as usize;
                allocator::leap_allocator_test_write_u64(ded_p, 0x202);
                let eph_p = {
                    let _g = allocator::enter_zygote_ephemeral();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 0x303);
                    p
                };
                let simp_p = {
                    let _g = allocator::enter_zygote_simp();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 0x404);
                    p
                };
                let inst_p = {
                    let _g = allocator::enter_zygote_inst();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 0x505);
                    p
                };
                let views_p = {
                    let _g = allocator::enter_zygote_views();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 0x606);
                    p
                };
                let six = [
                    ("dense", dense_p),
                    ("ded", ded_p),
                    ("eph", eph_p),
                    ("simp", simp_p),
                    ("inst", inst_p),
                    ("views", views_p),
                ];

                // Also exercise a contiguous page-sealed `MapVec` zygote append region:
                // flush 1 full 4 KiB page (1024 u32s), seal before fork, verify sealed page faults
                // on write in both zygote and lane while flushing a second page incurs 0 faults.
                let mut mv = crate::mmap::MapVec::<u32, { 1 << 16 }>::default();
                mv.push(7);
                mv.layer_for_lane();
                for v in 0..1024u32 {
                    mv.push_shared(1000 + v);
                }
                let mv_sealed_addr = mv.get(1).unwrap() as *const u32 as usize;

                // Seal all 6 regions + append region and arm write_watch.
                allocator::seal_publish_for_fork();
                before_fork();
                arm_zygote();
                assert_eq!(allocator::leap_ww_total_faults(), 0, "pre-seal writes must not fault");

                // Unsealed tails in all 6 regions + append region must remain writable with 0 faults after arming.
                let f0 = allocator::leap_ww_total_faults();
                for v in 0..1024u32 {
                    mv.push_shared(2000 + v);
                }
                {
                    let _g = allocator::enter_zygote_dense();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 1);
                }
                {
                    let p = allocator::pub_alloc_pages(4096) as usize;
                    allocator::leap_allocator_test_write_u64(p, 2);
                }
                {
                    let _g = allocator::enter_zygote_ephemeral();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 3);
                }
                {
                    let _g = allocator::enter_zygote_simp();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 4);
                }
                {
                    let _g = allocator::enter_zygote_inst();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 5);
                }
                {
                    let _g = allocator::enter_zygote_views();
                    let p = allocator::leap_allocator_pub_alloc(64, 8) as usize;
                    allocator::leap_allocator_test_write_u64(p, 6);
                }
                assert_eq!(allocator::leap_ww_total_faults(), f0, "appendable tails in all 6 regions must not fault");

                // Positive publisher check: writing to the sealed page in each of the 6 regions + append region must fault.
                for (name, addr) in six {
                    let before = allocator::leap_ww_total_faults();
                    allocator::leap_allocator_test_write_u64(addr, 0xDEAD);
                    let after = allocator::leap_ww_total_faults();
                    assert_eq!(after, before + 1, "publisher sealed write in {name} must fault");
                }
                {
                    let before = allocator::leap_ww_total_faults();
                    allocator::leap_allocator_test_write_u64(mv_sealed_addr, 0xDEAD);
                    let after = allocator::leap_ww_total_faults();
                    assert_eq!(after, before + 1, "publisher sealed write in MapVec append region must fault");
                }

                // Re-arm and verify lane positive watch coverage across all 6 sealed pages + append region.
                allocator::seal_publish_for_fork();
                before_fork();
                let lane_pid = match crate::process::fork_child_pidfd("ww-lane-pos").expect("fork lane") {
                    Some((pid, _fd)) => pid,
                    None => {
                        allocator::after_fork();
                        in_child_reset(1);
                        arm_lane();
                        set_phase(1);
                        for (name, addr) in six {
                            let before = allocator::leap_ww_total_faults();
                            allocator::leap_allocator_test_write_u64(addr, 0xBEEF);
                            let after = allocator::leap_ww_total_faults();
                            assert_eq!(after, before + 1, "lane sealed write in {name} must fault");
                        }
                        {
                            let before = allocator::leap_ww_total_faults();
                            allocator::leap_allocator_test_write_u64(mv_sealed_addr, 0xBEEF);
                            let after = allocator::leap_ww_total_faults();
                            assert_eq!(after, before + 1, "lane sealed write in MapVec append region must fault");
                        }
                        crate::process::exit_now(0);
                    }
                };
                arm_zygote();
                let ls = crate::process::wait_status(crate::process::wait(lane_pid).expect("reap lane"));
                assert!(ls.success(), "lane positive watch test failed: {ls:?}");

                // Retire sealed pages in ded, eph, and simp under LEAP_DEBUG_RET_PROT_NONE=1,
                // then trigger a subsequent before_fork() rearm and verify retired ranges stay PROT_NONE.
                allocator::retire_published_generation(ded_p, 4096, true);
                allocator::retire_published_generation(eph_p, 64, true);
                allocator::pub_release_simp();
                allocator::seal_publish_for_fork();
                before_fork();
                arm_zygote();

                for (name, addr) in [("ded", ded_p), ("eph", eph_p), ("simp", simp_p)] {
                    assert_eq!(
                        smaps_perms(addr).as_deref(),
                        Some("---p"),
                        "retired {name} page must stay PROT_NONE after rearm"
                    );
                }

                // Fault-path check (Fable #2): under active write_watch, both a stale READ and a
                // stale WRITE to a retired PROT_NONE page must terminate with SIGSEGV rather than
                // being swallowed by `leap_ww_handle_segv`.
                for (label, addr, do_write) in [
                    ("read-ded", ded_p, false),
                    ("write-ded", ded_p, true),
                    ("read-eph", eph_p, false),
                    ("read-simp", simp_p, false),
                ] {
                    let cpid = match crate::process::fork_child_pidfd(label).expect("fork fault child") {
                        Some((pid, _fd)) => pid,
                        None => {
                            allocator::after_fork();
                            in_child_reset(2);
                            arm_lane();
                            if do_write {
                                allocator::leap_allocator_test_write_u64(addr, 0xBAD);
                            } else {
                                let _ = std::hint::black_box(allocator::leap_allocator_test_read_u64(addr));
                            }
                            // Reaching here means write_watch swallowed the retired-page fault!
                            crate::process::exit_now(42);
                        }
                    };
                    let st = crate::process::wait_status(crate::process::wait(cpid).expect("reap fault child"));
                    use std::os::unix::process::ExitStatusExt;
                    assert_eq!(
                        st.signal(),
                        Some(libc::SIGSEGV),
                        "stale {label} of retired PROT_NONE page must die with SIGSEGV, got {st:?}"
                    );
                }
                crate::process::exit_now(0);
            }
        };
        let status = crate::process::wait_status(crate::process::wait(zpid).expect("reap ww test"));
        assert!(status.success(), "ww-six-regions child failed: {status:?}");
    }
}
