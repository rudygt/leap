//! User-mode instructions retired by the calling thread (`perf_event_open`),
//! counted as `bench/term-elab/instructions.c` counts stock Lean's, and the user and kernel cycles it spends: the
//! build's speed number weighs its work in cycles. Every counter reads how long it ran: one the kernel time-shared
//! with others undercounts, and [`multiplexed`] reports it.
use std::cell::Cell;

thread_local! {
    static FD: Cell<i32> = const { Cell::new(-2) };
    /// A counter that also takes in the threads this one starts, once they end.
    static FD_THREADS: Cell<i32> = const { Cell::new(-2) };
    /// Instructions of excluded spans so far, and the depth of the running ones.
    static EXCLUDED: Cell<u64> = const { Cell::new(0) };
    static EXCLUDING: Cell<u32> = const { Cell::new(0) };
    static BACKGROUND: Cell<u64> = const { Cell::new(0) };
    static BACKGROUND_CPU: Cell<[u64; 2]> = const { Cell::new([0; 2]) };
    static UNCHARGED: Cell<u64> = const { Cell::new(0) };
    static CYCLES_THREADS: Cell<i32> = const { Cell::new(-2) };
    static BACKGROUND_CYCLES: Cell<u64> = const { Cell::new(0) };
}

static MULTIPLEXED: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether a counter read so far ran for less time than it was enabled: the processor's counters were time-shared, and
/// counts undercount.
pub fn multiplexed() -> bool { MULTIPLEXED.load(std::sync::atomic::Ordering::Relaxed) }

/// In a forked process: the inherited counters count the parent's thread, so this thread counts afresh from here.
pub fn after_fork() {
    for fd in [&FD, &FD_THREADS, &CYCLES_THREADS] {
        if fd.get() >= 0 { unsafe { libc::close(fd.get()); } }
        fd.set(-2);
    }
    for total in [&EXCLUDED, &BACKGROUND, &UNCHARGED, &BACKGROUND_CYCLES] { total.set(0); }
    EXCLUDING.set(0);
    BACKGROUND_CPU.set([0; 2]);
}

#[derive(Clone, Copy)]
enum Scope { Thread, Threads, ProcessTree }

/// User-mode instructions, or user and kernel cycles.
#[derive(Clone, Copy)]
enum Event { Instructions, Cycles }

fn open(scope: Scope) -> i32 { open_event(scope, Event::Instructions) }

#[cfg(target_os = "macos")]
fn open_event(_: Scope, _: Event) -> i32 { -1 }

#[cfg(target_os = "linux")]
fn open_event(scope: Scope, event: Event) -> i32 {
    // `struct perf_event_attr` (PERF_ATTR_SIZE_VER7): type, size, config, read_format (the time enabled and the time
    // running), and the flag bits `exclude_kernel`, `exclude_hv`, `inherit` and `inherit_thread`.
    let mut attr = [0u8; 128];
    attr[0..4].copy_from_slice(&0u32.to_ne_bytes()); // PERF_TYPE_HARDWARE
    attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
    let (config, exclude) = match event {
        Event::Instructions => (1u64, (1u64 << 5) | (1u64 << 6)), // PERF_COUNT_HW_INSTRUCTIONS, in user mode
        Event::Cycles => (0, 1 << 6),                              // PERF_COUNT_HW_CPU_CYCLES, in user and kernel mode
    };
    attr[8..16].copy_from_slice(&config.to_ne_bytes());
    attr[32..40].copy_from_slice(&3u64.to_ne_bytes()); // PERF_FORMAT_TOTAL_TIME_ENABLED | PERF_FORMAT_TOTAL_TIME_RUNNING
    let inherit = match scope {
        Scope::Thread => 0,
        Scope::Threads => (1u64 << 1) | (1u64 << 35),
        Scope::ProcessTree => 1u64 << 1,
    };
    attr[40..48].copy_from_slice(&(exclude | inherit).to_ne_bytes());
    // SAFETY: perf_event_open reads `attr`, which outlives the call.
    unsafe { libc::syscall(libc::SYS_perf_event_open, attr.as_ptr(), 0, -1, -1, 8) as i32 } // PERF_FLAG_FD_CLOEXEC
}

/// Instructions retired in user mode by this thread since the first call (0 if unavailable), without those of
/// excluded spans.
pub fn count() -> u64 {
    raw() - EXCLUDED.get()
}

/// Run `f` with its instructions excluded from [`count`]: work stock Lean does when it imports an environment
/// (building environment extension states), which the meta layer does on first use. Returns `f`'s result
/// and the instructions excluded.
pub fn excluding<T>(f: impl FnOnce() -> T) -> (T, u64) {
    let outer = EXCLUDING.get() == 0;
    EXCLUDING.set(EXCLUDING.get() + 1);
    let a = raw();
    let r = f();
    let d = raw() - a;
    EXCLUDING.set(EXCLUDING.get() - 1);
    if outer {
        EXCLUDED.set(EXCLUDED.get() + d);
    }
    (r, if outer { d } else { 0 })
}

/// Instructions retired in user mode by this thread and the threads it started and that have ended, since the
/// first call (0 if unavailable).
pub fn count_with_threads() -> u64 {
    read(FD_THREADS.with(|f| {
        if f.get() == -2 {
            f.set(open(Scope::Threads));
        }
        f.get()
    }))
}

/// User and kernel cycles of this thread and the threads it started and that have ended, since the first call.
pub fn cycles_with_threads() -> u64 {
    read(CYCLES_THREADS.with(|f| {
        if f.get() == -2 {
            f.set(open_event(Scope::Threads, Event::Cycles));
        }
        f.get()
    }))
}

/// Cycles reported by the build's checker process.
pub fn background_cycles() -> u64 { BACKGROUND_CYCLES.get() }

pub fn set_background_cycles(value: u64) { BACKGROUND_CYCLES.set(value); }

/// The cycles of the build thread, its checker threads and its separate kernel process.
pub fn cycles_with_workers() -> u64 { cycles_with_threads() + background_cycles() }

/// Inherited instruction and cycle counters, including children that exec. Open them before starting any workers.
/// Sampling after joining them includes work performed by all of their descendants. Each takes one of the processor's
/// few counters in every thread it is inherited by, so only short-lived trees (a native compiler's) count this way.
pub struct ProcessTree(i32, i32);

impl ProcessTree {
    pub fn start() -> Self { Self(open(Scope::ProcessTree), open_event(Scope::ProcessTree, Event::Cycles)) }

    pub fn count(&self) -> Option<u64> { (self.0 >= 0).then(|| read(self.0)) }

    pub fn cycles(&self) -> Option<u64> { (self.1 >= 0).then(|| read(self.1)) }
}

impl Drop for ProcessTree {
    fn drop(&mut self) {
        for fd in [self.0, self.1] {
            if fd >= 0 { unsafe { libc::close(fd); } }
        }
    }
}

/// The user and kernel CPU time of this process, all its threads, in nanoseconds (getrusage): diagnostics beside the
/// instruction counts, which `trace.jsonl` records per unit and the speed number does not use. They take no hardware
/// counter: the build's instruction counters already use most of the processor's, and an event more makes the kernel
/// time-share them, which undercounts the instructions.
pub fn cpu_times() -> [u64; 2] {
    let mut usage: libc::rusage = unsafe { std::mem::zeroed() };
    // SAFETY: getrusage writes the struct it is given.
    if unsafe { libc::getrusage(libc::RUSAGE_SELF, &mut usage) } != 0 {
        return [0; 2];
    }
    let nanos = |t: libc::timeval| t.tv_sec as u64 * 1_000_000_000 + t.tv_usec as u64 * 1_000;
    [nanos(usage.ru_utime), nanos(usage.ru_stime)]
}

/// [`cpu_times`] reported by the build's checker process.
pub fn background_cpu_times() -> [u64; 2] { BACKGROUND_CPU.get() }

pub fn set_background_cpu_times(value: [u64; 2]) { BACKGROUND_CPU.set(value); }

/// Instructions reported by the build's checker process, which the thread counter does not inherit.
pub fn background() -> u64 { BACKGROUND.get() }

pub fn set_background(value: u64) { BACKGROUND.set(value); }

/// The build thread, its checker threads, and its separate kernel process, without [`uncharged`] spans.
pub fn count_with_workers() -> u64 { count_with_threads() + background() - UNCHARGED.get() }

/// Run `f` without charging its instructions to [`count_with_workers`]: work a machine does once per content and
/// keeps (native code compiled for a module), which a build does or skips depending on what is cached.
pub fn uncharged<T>(f: impl FnOnce() -> T) -> T {
    let a = raw();
    let r = f();
    UNCHARGED.set(UNCHARGED.get() + (raw() - a));
    r
}

/// Instructions retired by this thread, including environment-extension preparation.
pub fn raw() -> u64 {
    read(FD.with(|f| {
        if f.get() == -2 {
            f.set(open(Scope::Thread));
        }
        f.get()
    }))
}

fn read(fd: i32) -> u64 {
    if fd < 0 {
        return 0;
    }
    // The count, the time enabled and the time running.
    let mut v = [0u64; 3];
    // Perf reads need no pthread cancellation point. The libc read wrapper otherwise enables and
    // disables cancellation on every counter read once the process has created a thread.
    // SAFETY: SYS_read writes at most 24 bytes into `v`. The x86-64 instruction clobbers rcx/r11;
    // memory remains observable to the compiler because the kernel writes through the buffer pointer.
    #[cfg(all(target_arch = "x86_64", target_os = "linux"))]
    let n: i64 = unsafe {
        let n;
        std::arch::asm!("syscall", inlateout("rax") libc::SYS_read => n,
            in("rdi") fd as i64, in("rsi") v.as_mut_ptr(), in("rdx") 24usize,
            lateout("rcx") _, lateout("r11") _, options(nostack));
        n
    };
    #[cfg(not(all(target_arch = "x86_64", target_os = "linux")))]
    let n = unsafe { libc::read(fd, v.as_mut_ptr().cast(), 24) };
    if n != 24 { return 0; }
    if v[2] < v[1] { MULTIPLEXED.store(true, std::sync::atomic::Ordering::Relaxed); }
    v[0]
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;

    #[test]
    fn process_tree_counts_a_child_after_exec() {
        let tree = ProcessTree::start();
        let Some(start) = tree.count() else { return };
        let parent = raw();
        let status = std::process::Command::new("/bin/sh")
            .args(["-c", "i=0; while [ \"$i\" -lt 10000 ]; do i=$((i + 1)); done"])
            .status().unwrap();
        assert!(status.success());
        assert!(tree.count().unwrap() - start > raw() - parent + 100_000);
    }

    #[test]
    fn counter_reads_match_libc_across_scheduling() {
        let fd = open(Scope::Thread);
        if fd < 0 { return; }
        for i in 0..1000 {
            let mut before = [0u64; 3];
            let mut after = [0u64; 3];
            unsafe { assert_eq!(libc::syscall(libc::SYS_read, fd, before.as_mut_ptr(), 24usize), 24); }
            let current = read(fd);
            unsafe { assert_eq!(libc::syscall(libc::SYS_read, fd, after.as_mut_ptr(), 24usize), 24); }
            assert!(before[0] <= current && current <= after[0], "{before:?} <= {current} <= {after:?}");
            if i % 10 == 0 { std::thread::yield_now(); }
        }
        unsafe { libc::close(fd); }
        assert_eq!(read(-1), 0);
    }
}
