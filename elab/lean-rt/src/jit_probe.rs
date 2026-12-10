//! Diagnostics for the Cranelift experiment. Each module records only work after its fork.
use crate::interp::{Host, Rt};
use rustc_hash::FxHashMap;
use std::cell::Cell;
use std::fs::{File, OpenOptions};
use std::io::Write;
use std::os::fd::{AsRawFd, OwnedFd};
use std::path::PathBuf;

pub(crate) struct Probe {
    dir: PathBuf,
    replay: Option<PathBuf>,
    pub(crate) observe: bool,
    module: Option<String>,
    replay_names: FxHashMap<String, u64>,
    limits: Vec<u64>,
    entries: Vec<u64>,
    ops: [u64; 2],
    start_instructions: u64,
    pub(crate) generation: u64,
    fd: Option<(u32, OwnedFd)>,
    samples: Option<OwnedFd>,
}

pub(crate) struct Generated {
    pub entries: Cell<u64>,
    pub ops: Cell<u64>,
}

impl Probe {
    pub fn from_env() -> Option<Box<Self>> {
        let dir = PathBuf::from(std::env::var_os("M3_GATE_DIR")?);
        let replay = std::env::var_os("M3_GATE_REPLAY").map(PathBuf::from);
        let observe = std::env::var_os("M3_GATE_COUNTS").is_some();
        Some(Box::new(Self { dir, replay, observe, module: None, replay_names: Default::default(),
            limits: Vec::new(), entries: Vec::new(), ops: [0; 2], start_instructions: 0, generation: 0, fd: None, samples: None }))
    }

    pub fn clock(&mut self) -> u64 {
        use leap_sys::perf::{open_event, read_event_fd, EventKind, EventScope};
        let pid = std::process::id();
        if self.fd.as_ref().is_none_or(|(p, _)| *p != pid) {
            self.fd = Some((pid, open_event(EventScope::Thread, EventKind::Instructions).expect("instruction counter")));
        }
        let (instructions, multiplexed) = read_event_fd(self.fd.as_ref().unwrap().1.as_raw_fd()).unwrap();
        assert!(!multiplexed, "multiplexed probe instruction counter");
        instructions
    }

    pub fn generated(&self, name: &str, hash: Option<[u8; 32]>, instructions: u64, bytes: usize) {
        let hash = hash.map(|h| blake3::Hash::from(h).to_hex().to_string());
        let path = self.dir.join(format!("compile-{}.jsonl", std::process::id()));
        let mut f = OpenOptions::new().append(true).create(true).open(path).unwrap();
        writeln!(f, "{}", serde_json::json!([self.module, name, hash, instructions, bytes])).unwrap();
    }
}

impl<H: Host> Rt<H> {
    pub fn probe_module(&mut self, module: &str, begin: bool) {
        let Some(p) = self.jit_probe.as_mut() else { return };
        let path = p.dir.join(format!("{module}.json"));
        if begin {
            p.module = Some(module.to_string());
            p.ops = [0; 2];
            p.entries.clear();
            p.limits.clear();
            p.replay_names.clear();
            if let Some(dir) = &p.replay {
                let v: serde_json::Value = serde_json::from_reader(File::open(dir.join(format!("{module}.json"))).unwrap()).unwrap();
                for row in v["generated"].as_array().unwrap() {
                    let old = p.replay_names.insert(row[0].as_str().unwrap().to_string(), row[1].as_u64().unwrap());
                    assert!(old.is_none());
                }
            }
            edges::reset();
            p.samples = samples::start();
            p.generation = 0;
            p.start_instructions = p.clock();
            if let Some(jit) = &self.jit {
                for counts in jit.probe_counts.values() {
                    counts.entries.set(0);
                    counts.ops.set(0);
                }
            }
        } else {
            let instructions = p.clock() - p.start_instructions;
            let sampled = samples::stop(p.samples.take(), self.jit.as_ref().map(|j| &j.body_ranges));
            let mut rows = Vec::new();
            if let Some(jit) = &self.jit {
                for (&fid, counts) in &jit.probe_counts {
                    if counts.entries.get() != 0 {
                        let name = self.fns[fid as usize].name().to_string();
                        rows.push((name, p.entries.get(fid as usize).copied().unwrap_or(0), counts.entries.get(), counts.ops.get()));
                    }
                }
            }
            rows.sort_unstable();
            let out = serde_json::json!({"instructions":instructions, "generation":p.generation, "edges":edges::totals(),"calibration":edges::calibration(),"module":module,"pid":std::process::id(),"interpOps":p.ops,"samples":sampled,"generated":rows});
            serde_json::to_writer(File::create(path).unwrap(), &out).unwrap();
            p.module = None;
        }
    }

    // Only actual body entries count. IR tail calls and saturated closure calls often stay inside run().
    pub(crate) fn probe_interp_entry(&mut self, fid: u32) -> bool {
        let Some(p) = self.jit_probe.as_mut() else { return false };
        if !p.observe || p.module.is_none() { return false; }
        let i = fid as usize;
        if i >= p.entries.len() {
            p.entries.resize(i+1, 0);
            p.limits.resize(i+1, u64::MAX);
        }
        if p.entries[i] == 0 && !p.replay_names.is_empty() {
            let name = self.fns[i].name().to_string();
            p.limits[i] = p.replay_names.get(&name).copied().unwrap_or(u64::MAX);
        }
        p.entries[i] += 1;
        p.entries[i] > p.limits[i]
    }

    #[inline]
    pub(crate) fn probe_interp_op(&mut self, covered: bool) {
        if let Some(p) = &mut self.jit_probe {
            if p.observe { p.ops[covered as usize] += 1; if p.samples.is_some() { samples::set(covered); } }
        }
    }
}

// Retired user instructions sampled in the actual interpreter dispatch machine code.
// Ranges come from this binary's nm -S symbols; it is PIE, so add its ELF load base.
mod samples {
    use std::{cell::Cell, os::fd::{AsRawFd, FromRawFd, OwnedFd}, sync::atomic::{AtomicU64, AtomicUsize, Ordering::Relaxed}};

    // The supervisor forks a single module thread. F_SETOWN_EX routes samples only to the thread measured.
    thread_local! { static TIER: Cell<usize> = const { Cell::new(0) }; }
    static START: AtomicUsize = AtomicUsize::new(0);
    static END: AtomicUsize = AtomicUsize::new(0);
    static N: [AtomicU64;3] = [const { AtomicU64::new(0) };3];

    pub(super) fn set(covered: bool) { TIER.set(usize::from(covered)); }

    static RING: AtomicUsize = AtomicUsize::new(0);
    const LIMIT: usize = 262144;
    static IPS: [AtomicUsize; LIMIT] = [const {AtomicUsize::new(0)}; LIMIT];
    static COUNT: AtomicUsize = AtomicUsize::new(0);
    static LOST: AtomicUsize = AtomicUsize::new(0);
    const PAGE: usize = 4096;
    const SIZE: usize = 8*PAGE;
    fn drain() {
        let map=RING.load(Relaxed) as *mut u8;
        if map.is_null() { return; }
        // perf_event_mmap_page.data_head is at offset 1024. Records start at a page boundary
        // and are aligned to 8. PERF_SAMPLE_IP is the first 8 bytes after each sample header.
        unsafe {
            let head=(&*map.add(1024).cast::<AtomicU64>()).load(std::sync::atomic::Ordering::Acquire);
            let tailp=&*map.add(1032).cast::<AtomicU64>();
            let mut tail=tailp.load(Relaxed);
            let word=|off:u64| map.add(PAGE+(off as usize % SIZE)).cast::<u64>().read_volatile();
            while tail<head {
                let header=word(tail);
                let bytes=header>>48;
                if bytes<8 { break; }
                if header as u32==9 && bytes>=16 {
                    let ip=word(tail+8) as usize;
                    let idx=if (START.load(Relaxed)..END.load(Relaxed)).contains(&ip) { TIER.get() } else { 2 };
                    N[idx].fetch_add(1,Relaxed);
                    let pos = COUNT.fetch_add(1, Relaxed);
                    if let Some(slot) = IPS.get(pos) { slot.store(ip, Relaxed); }
                } else if header as u32 == 2 {
                    LOST.fetch_add(1, Relaxed);
                }
                tail+=bytes;
            }
            tailp.store(tail,std::sync::atomic::Ordering::Release);
        }
    }

    unsafe extern "C" fn sample(_: libc::c_int, _: *mut libc::siginfo_t, _: *mut libc::c_void) { drain(); }

    pub(super) fn start() -> Option<OwnedFd> {
        let range = std::env::var("M3_GATE_RUN_RANGE").ok()?;
        let (start, size) = range.split_once(':').unwrap();
        let base = std::fs::read_to_string("/proc/self/maps").unwrap();
        let exe = std::fs::read_link("/proc/self/exe").unwrap();
        let row = base.lines().find(|line| line.ends_with(exe.to_str().unwrap()) && line.split_whitespace().nth(2)==Some("00000000")).unwrap();
        let start = usize::from_str_radix(row.split_once('-').unwrap().0,16).unwrap() + usize::from_str_radix(start,16).unwrap();
        START.store(start, Relaxed);
        END.store(start+usize::from_str_radix(size,16).unwrap(), Relaxed);
        for n in &N { n.store(0,Relaxed); }
        COUNT.store(0,Relaxed);
        LOST.store(0,Relaxed);
        TIER.set(0);
        // Keep this separate from ordinary build counters. It runs only in the diagnostic replay.
        let mut attr=[0u8;128];
        attr[4..8].copy_from_slice(&128u32.to_ne_bytes());
        attr[8..16].copy_from_slice(&1u64.to_ne_bytes()); // instructions
        attr[16..24].copy_from_slice(&500_009u64.to_ne_bytes()); // sample_period
        attr[24..32].copy_from_slice(&1u64.to_ne_bytes()); // PERF_SAMPLE_IP
        attr[40..48].copy_from_slice(&((1u64<<5)|(1u64<<6)|1).to_ne_bytes()); // disabled, user only
        attr[48..52].copy_from_slice(&1u32.to_ne_bytes()); // wakeup_events
        // SAFETY: Linux perf ABI and POSIX sigaction. The handler only reads RIP and updates lock-free counters.
        unsafe {
            let signal=libc::SIGRTMIN()+5;
            let mut action:libc::sigaction=std::mem::zeroed();
            action.sa_sigaction=sample as *const () as usize;
            action.sa_flags=libc::SA_SIGINFO|libc::SA_RESTART;
            libc::sigemptyset(&mut action.sa_mask);
            assert_eq!(libc::sigaction(signal,&action,std::ptr::null_mut()),0);
            let fd=libc::syscall(libc::SYS_perf_event_open,attr.as_ptr(),0,-1,-1,8) as i32;
            assert!(fd>=0,"sampling counter: {}",std::io::Error::last_os_error());
            let fd=OwnedFd::from_raw_fd(fd);
            let map=libc::mmap(std::ptr::null_mut(),PAGE+SIZE,libc::PROT_READ|libc::PROT_WRITE,libc::MAP_SHARED,fd.as_raw_fd(),0);
            assert_ne!(map,libc::MAP_FAILED);
            RING.store(map as usize,Relaxed);
            let owner=[0i32,libc::syscall(libc::SYS_gettid) as i32]; // F_OWNER_TID
            assert_eq!(libc::fcntl(fd.as_raw_fd(),15,owner.as_ptr()),0); // F_SETOWN_EX
            assert_eq!(libc::fcntl(fd.as_raw_fd(),10,signal),0); // F_SETSIG
            assert_eq!(libc::fcntl(fd.as_raw_fd(),libc::F_SETFL,libc::O_NONBLOCK|libc::O_ASYNC),0);
            assert_eq!(libc::ioctl(fd.as_raw_fd(),0x2400,0),0); // PERF_EVENT_IOC_ENABLE
            Some(fd)
        }
    }

    pub(super) fn stop(fd: Option<OwnedFd>, ranges: Option<&std::collections::BTreeMap<usize, usize>>) -> [u64;4] {
        if let Some(fd)=fd {
            // SAFETY: disable this module's sample source before reading its totals.
            unsafe { libc::ioctl(fd.as_raw_fd(),0x2401,0); }
            drain();
            let map=RING.swap(0,Relaxed);
            unsafe { libc::munmap(map as *mut _,PAGE+SIZE); }
        }
        let n = COUNT.load(Relaxed);
        assert!(n <= LIMIT && LOST.load(Relaxed) == 0, "missing PMU samples");
        let body = ranges.map_or(0, |ranges| IPS[..n].iter().filter(|slot| {
            let ip = slot.load(Relaxed);
            ranges.range(..=ip).next_back().is_some_and(|(&start, &len)| ip - start < len)
        }).count());
        [N[0].load(Relaxed),N[1].load(Relaxed),N[2].load(Relaxed),body as u64]
    }
}

/// Sample the two sides of a transfer, removing all work between destination entry and exit.
/// Target matching prevents a host callback that reenters the interpreter from becoming a direct edge.
pub(crate) mod edges {
    use std::{cell::{Cell, RefCell}, os::fd::{AsRawFd, OwnedFd}};
    use leap_sys::perf::{open_event, read_event_fd, EventKind, EventScope};

    #[derive(Copy, Clone)]
    struct Active { kind: usize, target: usize, sampled: bool, a: u64, b: u64, c: u64, entered: bool }
    thread_local! {
        static ACTIVE: Cell<Option<Active>> = const { Cell::new(None) };
        static DATA: RefCell<[[u64;4];5]> = const { RefCell::new([[0;4];5]) };
        static SEQUENCE: Cell<u64> = const { Cell::new(1) };
        static FD: RefCell<Option<OwnedFd>> = const { RefCell::new(None) };
        static ENABLED: Cell<bool> = const { Cell::new(false) };
    }
    fn clock() -> u64 {
        FD.with_borrow(|fd| {
            let (n, mux) = read_event_fd(fd.as_ref().unwrap().as_raw_fd()).unwrap();
            assert!(!mux);
            n
        })
    }
    pub fn reset() {
        let on=std::env::var_os("M3_GATE_EDGES").is_some();
        ENABLED.set(on);
        ACTIVE.set(None);
        DATA.with_borrow_mut(|stats| *stats=[[0;4];5]);
        if on {
            FD.with_borrow_mut(|slot| *slot=Some(open_event(EventScope::Thread, EventKind::Instructions).unwrap()));
            SEQUENCE.set(u64::from(std::process::id()) | 1);
        }
    }
    pub fn totals() -> [[u64;4];5] { DATA.with_borrow(|s| *s) }
    pub fn enabled() -> bool { ENABLED.get() }

    pub fn transfer<T>(kind: usize, target: usize, work: impl FnOnce() -> T) -> T {
        // Select independently of the size and outcome of the call; no counter reads on skipped samples.
        let mut x=SEQUENCE.get();
        x ^= x << 13; x ^= x >> 7; x ^= x << 17; SEQUENCE.set(x);
        let sampled = x & 255 == 0;
        let outer=ACTIVE.replace(Some(Active { kind, target, sampled, a:0,b:0,c:0,entered:false }));
        if sampled {
            let mut active=ACTIVE.get().unwrap(); active.a=clock(); ACTIVE.set(Some(active));
        }
        let result=work();
        let d=if sampled {clock()} else {0};
        let active=ACTIVE.replace(outer).unwrap();
        if active.entered {
            DATA.with_borrow_mut(|stats| {
                let row=&mut stats[kind];
                row[0]+=1;
                if sampled {
                    row[1]+=1; row[2]+=active.b-active.a; row[3]+=d-active.c;
                }
            });
        }
        result
    }
    pub fn body<T>(compiled: bool, target: usize, work: impl FnOnce() -> T) -> T {
        let Some(mut a)=ACTIVE.get() else { return work() };
        if (a.kind<2)!=compiled || a.target!=target || a.entered { return work() }
        // Suspend the edge while the callee runs; recursion and fibers cannot charge its body.
        a.entered=true;
        ACTIVE.set(None);
        if a.sampled { a.b=clock(); }
        let result=work();
        if a.sampled { a.c=clock(); }
        ACTIVE.set(Some(a));
        result
    }
    pub fn calibration() -> [u64;2] {
        if !enabled() { return [0;2]; }
        // Same start/stop bookkeeping around an empty destination, including both counter-read pairs.
        let saved=totals();
        for _ in 0..8192 { transfer(0,0, || body(true,0, || std::hint::black_box(()))); }
        let after=totals();
        DATA.with_borrow_mut(|stats| *stats=saved);
        let n=after[0][1]-saved[0][1];
        if n==0 { return [0;2]; }
        [(after[0][2]-saved[0][2])/n,(after[0][3]-saved[0][3])/n]
    }
}
