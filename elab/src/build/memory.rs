//! Simultaneous proportional set size of a build and its descendants, in bytes. A process's anonymous memory is its
//! own, so its share is the kernel's resident anonymous count, read at every sample. Its share of file-backed and
//! shared memory comes from `smaps_rollup`, a walk of its page tables that slows the process it reads and costs more
//! the more memory it maps, so each process's is reread at most every [`FILE_PSS_INTERVAL`], and no sooner than
//! [`FILE_PSS_COST`] times as long as its last walk took.
use rustc_hash::FxHashMap;
use serde::{Deserialize, Serialize};
use std::collections::BTreeSet;
use std::fs::{self, File};
use std::io::{self, Write};
use std::path::{Path, PathBuf};
use std::process::{Command, ExitStatus};
use std::sync::{Arc, Condvar, Mutex};
use std::time::{Duration, Instant};

pub(super) const SAMPLE_INTERVAL: Duration = Duration::from_millis(250);
const FILE_PSS_INTERVAL: Duration = Duration::from_secs(2);
/// A walk of `smaps_rollup` takes at most 1/FILE_PSS_COST of the sampler's time per process: an 8 GiB worker's walk
/// takes long enough that a fixed interval would cost a large share of a core.
const FILE_PSS_COST: u32 = 50;

/// Each process's file-backed and shared PSS in bytes, when it was read, and how long until it is read again.
type FilePss = FxHashMap<u32, (u64, Instant, Duration)>;

#[derive(Default, Serialize)]
#[serde(rename_all = "camelCase")]
pub(super) struct Memory {
    pub pss: Option<u64>,
    pub workers_pss: Option<u64>,
}

impl Memory {
    pub fn total(&self) -> Option<u64> { Some(self.pss? + self.workers_pss?) }
}

#[derive(Serialize)]
#[serde(rename_all = "camelCase")]
struct Process {
    pid: u32,
    name: String,
    pss: Option<u64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    shared_vm_with: Option<u32>,
}

#[cfg(target_os = "linux")]
fn process(pid: u32, parent: Option<u32>, file_pss: &mut FilePss) -> io::Result<Process> {
    let path = PathBuf::from(format!("/proc/{pid}"));
    let stat = fs::read_to_string(path.join("stat"))?;
    let (pid_comm, fields) = stat.rsplit_once(") ").expect("proc stat command");
    let mut name = pid_comm.split_once('(').expect("proc stat pid").1.to_owned();
    let flags: u64 = fields.split_whitespace().nth(6).expect("proc stat flags").parse().expect("numeric flags");
    if name == "leap-elab" {
        let args = fs::read(path.join("cmdline"))?;
        if let Some(role @ (b"build-worker" | b"kernel-worker" | b"native-env")) = args.split(|b| *b == 0).nth(1) {
            name = String::from_utf8_lossy(role).into_owned();
        }
    }
    let mut row = Process { pid, name, pss: None, shared_vm_with: None };
    // A vfork child uses the parent's actual mm until exec. Its smaps_rollup describes the very
    // same mappings, even for PSS. A normal fork has a distinct mm and apportions shared pages.
    const PF_FORKNOEXEC: u64 = 0x40;
    if let Some(parent) = parent && flags & PF_FORKNOEXEC != 0 {
        const KCMP_VM: libc::c_int = 1;
        let cmp = unsafe { libc::syscall(libc::SYS_kcmp, pid, parent, KCMP_VM, 0usize, 0usize) };
        if cmp < 0 { return Err(io::Error::last_os_error()); }
        if cmp == 0 {
            row.shared_vm_with = Some(parent);
            row.pss = Some(0);
            return Ok(row);
        }
    }
    let kib = |text: &str, key: &str| text.lines().find_map(|l| l.strip_prefix(key)?.split_whitespace().next()?.parse::<u64>().ok()).map(|kib| kib * 1024);
    let anon = kib(&fs::read_to_string(path.join("status"))?, "RssAnon:");
    let file = match file_pss.get(&pid) {
        Some(&(bytes, at, interval)) if at.elapsed() < interval => Some(bytes),
        _ => {
            let start = Instant::now();
            let rollup = fs::read_to_string(path.join("smaps_rollup"))?;
            let bytes = kib(&rollup, "Pss_File:").zip(kib(&rollup, "Pss_Shmem:")).map(|(f, s)| f + s);
            let interval = FILE_PSS_INTERVAL.max(start.elapsed() * FILE_PSS_COST);
            if let Some(bytes) = bytes { file_pss.insert(pid, (bytes, start, interval)); }
            bytes
        }
    };
    row.pss = anon.zip(file).map(|(a, f)| a + f);
    Ok(row)
}

#[cfg(target_os = "macos")]
fn capture(_: u32, _: &mut FilePss) -> (Memory, Vec<Process>) {
    // macOS does not expose Linux proportional set size.
    (Memory::default(), Vec::new())
}

#[cfg(target_os = "linux")]
fn capture(root: u32, file_pss: &mut FilePss) -> (Memory, Vec<Process>) {
    let mut seen = BTreeSet::from([root]);
    let mut todo = vec![(root, None)];
    let mut processes = Vec::new();
    while let Some((pid, parent)) = todo.pop() {
        if let Ok(tasks) = fs::read_dir(format!("/proc/{pid}/task")) {
            for task in tasks.flatten() {
                if let Ok(ids) = fs::read_to_string(task.path().join("children")) {
                    for child in ids.split_whitespace().filter_map(|p| p.parse::<u32>().ok()) {
                        if seen.insert(child) { todo.push((child, Some(pid))); }
                    }
                }
            }
        }
        match process(pid, parent, file_pss) {
            Ok(row) => processes.push(row),
            Err(e) if matches!(e.raw_os_error(), Some(libc::ENOENT | libc::ESRCH)) => (),
            Err(e) => processes.push(Process { pid, name: e.to_string(), pss: None, shared_vm_with: None }),
        }
    }
    file_pss.retain(|pid, _| seen.contains(pid));
    let pss = processes.iter().find(|p| p.pid == root).and_then(|p| p.pss);
    let workers_pss = processes.iter().filter(|p| p.pid != root).map(|p| p.pss).sum();
    (Memory { pss, workers_pss }, processes)
}

#[derive(Default, Serialize, Deserialize)]
#[serde(rename_all = "camelCase")]
struct Peaks {
    peak_pss: Option<u64>,
    parent_peak_pss: u64,
    workers_peak_pss: u64,
    peak_module: Option<String>,
    peak_sample: u64,
    peak_pid: u32,
}

impl Peaks {
    fn observe(&mut self, parent: u64, workers: u64, module: &Option<String>, pid: u32, sample: u64) -> bool {
        let previous = (self.peak_pss, self.parent_peak_pss, self.workers_peak_pss);
        self.parent_peak_pss = self.parent_peak_pss.max(parent);
        self.workers_peak_pss = self.workers_peak_pss.max(workers);
        if self.peak_pss.is_none_or(|peak| parent + workers > peak) {
            self.peak_pss = Some(parent + workers);
            self.peak_module.clone_from(module);
            self.peak_pid = pid;
            self.peak_sample = sample;
        }
        previous != (self.peak_pss, self.parent_peak_pss, self.workers_peak_pss)
    }
}

pub(super) struct Recorder {
    peaks: Peaks,
    module: Option<String>,
    module_peak: Option<u64>,
    path: PathBuf,
    trace: File,
    start: Instant,
    sequence: u64,
    file_pss: FilePss,
}

impl Recorder {
    pub(super) fn new(out: &Path, replay: bool) -> Self {
        let path = out.join("memory.json");
        let peaks = if replay && path.exists() {
            serde_json::from_slice(&fs::read(&path).expect("previous memory peak")).expect("memory summary")
        } else { Peaks::default() };
        let trace = File::options().create(true).write(true).append(replay).truncate(!replay)
            .open(out.join("memory-samples.jsonl")).expect("create memory sample log");
        let recorder = Self { peaks, module: None, module_peak: None, path, trace, start: Instant::now(), sequence: 0, file_pss: FilePss::default() };
        recorder.save(None);
        recorder
    }

    pub(super) fn sample(&mut self, pid: u32) -> Memory {
        let (memory, processes) = capture(pid, &mut self.file_pss);
        self.sequence += 1;
        let sample = self.sequence;
        let row = serde_json::json!({"sample":sample,"elapsedMillis":self.start.elapsed().as_millis(),"module":self.module,
            "rootPid":pid,"pss":memory.total(),"processes":processes});
        let mut line = row.to_string();
        line.push('\n');
        self.trace.write_all(line.as_bytes()).expect("write memory sample");
        if let (Some(parent), Some(workers)) = (memory.pss, memory.workers_pss) {
            self.module_peak = Some(self.module_peak.unwrap_or(0).max(parent + workers));
            if self.peaks.observe(parent, workers, &self.module, pid, sample) { self.save(None); }
        }
        memory
    }

    pub(super) fn save(&self, command: Option<(&[String], ExitStatus)>) {
        let mut data = serde_json::to_value(&self.peaks).expect("memory peaks");
        data["sampleIntervalMillis"] = (SAMPLE_INTERVAL.as_millis() as u64).into();
        // Counts from hardware counters the kernel time-shared undercount; a comparison of builds refuses them.
        data["countersTimeShared"] = crate::instr::multiplexed().into();
        if let Some((args, status)) = command {
            data["command"] = serde_json::json!(args);
            data["exitCode"] = serde_json::json!(code(status));
        }
        let tmp = self.path.with_extension("json.tmp");
        fs::write(&tmp, format!("{data}\n")).expect("write build memory");
        fs::rename(tmp, &self.path).expect("replace build memory");
    }
}

struct Sampling { recorder: Recorder, stopping: bool }

/// Sample the build worker; module boundaries take their own samples under the same lock.
pub(super) struct Tracker {
    state: Arc<(Mutex<Sampling>, Condvar)>,
    thread: Option<std::thread::JoinHandle<()>>,
}

impl Tracker {
    pub fn start(out: &Path, replay: bool) -> Self {
        let mut recorder = Recorder::new(out, replay);
        recorder.sample(std::process::id());
        let state = Arc::new((Mutex::new(Sampling { recorder, stopping: false }), Condvar::new()));
        let worker = state.clone();
        let thread = std::thread::Builder::new().name("build-memory".into()).spawn(move || {
            let (lock, wake) = &*worker;
            let mut s = lock.lock().expect("memory sampler");
            while !s.stopping {
                s = wake.wait_timeout(s, SAMPLE_INTERVAL).expect("memory sampler wait").0;
                s.recorder.sample(std::process::id());
            }
            s.recorder.save(None);
        }).expect("start memory sampler");
        Self { state, thread: Some(thread) }
    }

    pub fn begin_module(&self, module: &str) -> Memory {
        let mut s = self.state.0.lock().expect("memory sampler");
        s.recorder.module = Some(module.into());
        s.recorder.module_peak = None;
        s.recorder.sample(std::process::id())
    }

    pub fn end_module(&self) -> (Memory, Option<u64>) {
        let mut s = self.state.0.lock().expect("memory sampler");
        let memory = s.recorder.sample(std::process::id());
        (memory, s.recorder.module_peak)
    }
}

impl Drop for Tracker {
    fn drop(&mut self) {
        self.state.0.lock().expect("memory sampler").stopping = true;
        self.state.1.notify_one();
        self.thread.take().expect("sampler thread").join().expect("finish memory sampler");
    }
}

fn code(status: ExitStatus) -> i32 {
    use std::os::unix::process::ExitStatusExt;
    status.code().unwrap_or_else(|| 128 + status.signal().expect("command exit status"))
}

/// Sample the process tree of a stock build with the same accounting as the file board.
pub(crate) fn measure_command(out: &Path, args: &[String]) -> io::Result<i32> {
    fs::create_dir_all(out)?;
    let mut recorder = Recorder::new(out, false);
    let mut child = Command::new(&args[0]).args(&args[1..]).spawn()?;
    loop {
        recorder.sample(child.id());
        if let Some(status) = child.try_wait()? {
            recorder.save(Some((args, status)));
            return Ok(code(status));
        }
        std::thread::sleep(SAMPLE_INTERVAL);
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests {
    use super::*;
    use std::ffi::c_void;

    #[test]
    fn simultaneous_peak_is_attributed_to_the_sample_that_reached_it() {
        let mut peaks = Peaks::default();
        assert!(peaks.observe(100, 20, &Some("first".into()), 101, 7));
        assert!(peaks.observe(50, 60, &Some("second".into()), 101, 8));
        assert!(!peaks.observe(50, 60, &None, 102, 1));
        assert_eq!((peaks.peak_pss, peaks.parent_peak_pss, peaks.workers_peak_pss), (Some(120), 100, 60));
        assert_eq!((peaks.peak_module.as_deref(), peaks.peak_pid, peaks.peak_sample), (Some("first"), 101, 7));
    }

    // The child stays before exec while its parent reads /proc. Only async-signal-safe calls here.
    extern "C" fn wait_for_parent(fd: *mut c_void) -> libc::c_int {
        let mut byte = 0u8;
        unsafe { libc::read(fd as libc::c_int, (&mut byte as *mut u8).cast(), 1); }
        0
    }

    #[test]
    fn a_shared_mm_is_counted_once_and_a_fork_has_its_own_pss() {
        let parent = std::process::id();
        for (flags, shared) in [(libc::CLONE_VM, true), (0, false)] {
            let mut pipe = [0; 2];
            assert_eq!(unsafe { libc::pipe(pipe.as_mut_ptr()) }, 0);
            let mut stack = vec![0u128; 4096];
            let top = unsafe { stack.as_mut_ptr().add(stack.len()) };
            let pid = unsafe { libc::clone(wait_for_parent, top.cast(), flags | libc::SIGCHLD, pipe[0] as *mut c_void) };
            assert!(pid > 0);
            let row = process(pid as u32, Some(parent), &mut FilePss::default());
            unsafe {
                libc::write(pipe[1], b"x".as_ptr().cast(), 1);
                libc::waitpid(pid, std::ptr::null_mut(), 0);
                libc::close(pipe[0]); libc::close(pipe[1]);
            }
            let row = row.unwrap();
            assert_eq!(row.shared_vm_with, shared.then_some(parent));
            assert_eq!(row.pss.unwrap() == 0, shared);
        }
    }
}
