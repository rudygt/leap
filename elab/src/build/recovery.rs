//! Restart a file build after a module crashes. Replaying in a fresh process reconstructs the
//! kernel, parser and elaborator state before installing the failed module's checked stand-in.
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;
use std::fs;
use std::os::unix::process::ExitStatusExt;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::process::ExitStatus;
use std::time::Duration;

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";
type Failures = BTreeMap<String, Failure>;

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Phase {
    Build,
    Restore,
    StandIn,
}

#[derive(PartialEq, Eq, Serialize, Deserialize)]
struct Position {
    module: String,
    phase: Phase,
}

#[derive(Serialize, Deserialize)]
pub(super) enum Cause {
    Panic(String),
    Signal(i32),
    Timeout,
    OutOfMemory,
}

impl Cause {
    pub fn stage(&self) -> &'static str {
        match self { Self::Panic(_) => "panic", Self::Signal(_) => "crash", Self::Timeout => "timeout", Self::OutOfMemory => "oom" }
    }

    pub fn reason(&self) -> String {
        match self {
            Self::Panic(message) => message.clone(),
            Self::Signal(sig) => format!("build worker terminated by {}", ExitStatus::from_raw(*sig)),
            Self::OutOfMemory => "build worker ran out of memory".into(),
            Self::Timeout => format!("module exceeded {} CPU seconds", MODULE_CPU_LIMIT.as_secs()),
        }
    }
}

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Failure {
    pub build: Option<Cause>,
    pub restore: Option<Cause>,
    pub stand_in: Option<Cause>,
}

fn remove_if_present(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

pub(crate) fn supervise(args: &[String]) -> i32 {
    let out = Path::new(args.get(5).expect("build PROJECT DEPS EXPORT META PARSE OUT [MODULE…]"));
    fs::create_dir_all(out).expect("create OUT");
    if std::env::var_os("LEAP_BUILD_STRIPE").is_some() {
        return supervise_worker(args, out);
    }
    let lanes = lanes::count(args);
    if lanes > 1 { lanes::run(args, out, lanes) } else { supervise_worker(args, out) }
}

/// Build in a worker process the supervisor restarts after a crash.
fn supervise_worker(args: &[String], out: &Path) -> i32 {
    let work = out.join(format!(".recovery-{}", std::process::id()));
    fs::create_dir(&work).expect("create build recovery directory");
    let work = WorkDir(work.canonicalize().expect("build recovery directory"));
    run(args, out, &work.0).unwrap_or_else(|err| {
        eprintln!("build recovery: {err}");
        1
    })
}

struct WorkDir(PathBuf);

impl Drop for WorkDir {
    fn drop(&mut self) {
        if let Err(err) = fs::remove_dir_all(&self.0) {
            eprintln!("remove build recovery directory {}: {err}", self.0.display());
        }
    }
}

/// The CPU time the worker may spend between two module boundaries (entering or leaving a module's build, restore or
/// stand-in), over its whole process tree: its threads and the kernel process it owns. About twice the heaviest module
/// of the dependency lane (Mathlib's `Tactic.Inclusion.Extension.Interval`, 3 T instructions). Waiting for another
/// lane's checkpoint takes no CPU time; a worker that computes without reaching a boundary is stopped wherever it is.
const MODULE_CPU_LIMIT: Duration = Duration::from_secs(1800);

/// Wait for the worker; whether it was stopped for exceeding [`MODULE_CPU_LIMIT`].
fn wait_for_worker(worker: &mut Command, active: &Path) -> std::io::Result<(ExitStatus, bool)> {
    let mut child = worker.spawn()?;
    let mut previous = None;
    let mut since = tree_cpu(child.id());
    loop {
        if let Some(status) = child.try_wait()? { return Ok((status, false)); }
        let position = fs::read(active).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
        let cpu = tree_cpu(child.id());
        if position != previous || cpu < since {
            // A process of the tree that exits takes its time out of the sum.
            previous = position;
            since = cpu;
        } else if cpu - since >= MODULE_CPU_LIMIT {
            child.kill()?;
            return Ok((child.wait()?, true));
        }
        std::thread::sleep(Duration::from_secs(1));
    }
}

/// The CPU time (user and system) of process `pid` and its descendants.
#[cfg(target_os = "linux")]
fn tree_cpu(pid: u32) -> Duration {
    let ticks = unsafe { libc::sysconf(libc::_SC_CLK_TCK) } as u64;
    let mut total = 0u64;
    let mut todo = vec![pid];
    while let Some(p) = todo.pop() {
        // `utime` and `stime`: fields 14 and 15 of `stat`, the 12th and 13th after the parenthesized command name.
        if let Some(stat) = fs::read_to_string(format!("/proc/{p}/stat")).ok()
            && let Some((_, rest)) = stat.rsplit_once(')')
        {
            let fields: Vec<&str> = rest.split_whitespace().collect();
            total += fields.get(11).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0)
                + fields.get(12).and_then(|f| f.parse::<u64>().ok()).unwrap_or(0);
        }
        for task in fs::read_dir(format!("/proc/{p}/task")).into_iter().flatten().flatten() {
            if let Ok(children) = fs::read_to_string(task.path().join("children")) {
                todo.extend(children.split_whitespace().filter_map(|c| c.parse::<u32>().ok()));
            }
        }
    }
    Duration::from_millis(total * 1000 / ticks)
}

#[cfg(target_os = "macos")]
fn tree_cpu(pid: u32) -> Duration {
    let mut todo = vec![pid as libc::pid_t];
    let mut seen = std::collections::BTreeSet::new();
    let mut ticks = 0u128;
    let mut children = vec![0i32; 32];
    while let Some(pid) = todo.pop() {
        if !seen.insert(pid) { continue; }
        let mut usage = std::mem::MaybeUninit::<libc::rusage_info_v0>::uninit();
        if unsafe { libc::proc_pid_rusage(pid, libc::RUSAGE_INFO_V0, usage.as_mut_ptr().cast()) } == 0 {
            let usage = unsafe { usage.assume_init() };
            ticks += u128::from(usage.ri_user_time) + u128::from(usage.ri_system_time);
        }
        loop {
            let bytes = std::mem::size_of_val(children.as_slice()) as i32;
            let n = unsafe { libc::proc_listchildpids(pid, children.as_mut_ptr().cast(), bytes) }.max(0) as usize;
            if n < children.len() {
                todo.extend_from_slice(&children[..n]);
                break;
            }
            children.resize(children.len() * 2, 0);
        }
    }
    let mut scale = libc::mach_timebase_info { numer: 0, denom: 0 };
    if unsafe { libc::mach_timebase_info(&mut scale) } != 0 { return Duration::ZERO; }
    Duration::from_nanos((ticks * u128::from(scale.numer) / u128::from(scale.denom)).min(u64::MAX as u128) as u64)
}

fn oom_kills() -> Option<u64> {
    fs::read_to_string("/proc/vmstat").ok()?.lines()
        .find_map(|line| line.strip_prefix("oom_kill ")?.parse().ok())
}

fn run(args: &[String], out: &Path, work: &Path) -> std::io::Result<i32> {
    let mut failures = Failures::new();
    let active_file = work.join("active.json");
    let panic_file = work.join("panic.txt");
    let mut worker = Command::new(std::env::current_exe()?);
    worker.arg("build-worker").args(args).env(RECOVERY, work);
    crate::worker_lifetime::configure(&mut worker);
    let striped = std::env::var_os("LEAP_BUILD_STRIPE").is_some();
    loop {
        remove_if_present(&active_file)?;
        remove_if_present(&panic_file)?;
        fs::write(work.join("skips.json"), serde_json::to_vec(&failures)?)?;
        let oom_before = if striped { oom_kills() } else { None };
        let (result, timed_out) = wait_for_worker(&mut worker, &active_file)?;
        if let Some(code) = replay_after(result, timed_out, oom_before, &panic_file, &active_file, &mut failures, out)? {
            if code != 0 && let Some(stripe) = super::checkpoint::Stripe::from_env() {
                let layout = super::layout::Layout::new(&super::deps::DependencySet::load(Path::new(&args[1])).within(Path::new(&args[2])), Path::new(&args[2]), Path::new(&args[0]));
                abandon_lane(&stripe, &layout.names, &active_file, code);
            }
            return Ok(code);
        }
    }
}

/// The status row of `module`, which no lane built, for `reason`.
fn unbuilt_row(module: &str, reason: String) -> serde_json::Value {
    serde_json::json!({"module": module, "status": "failed", "stage": "lane", "command": null, "line": null, "kind": null,
        "reason": reason, "onStandIns": false})
}

/// A lane's supervisor, once the lane ended for good with `code`: it abandons its work ([`Stripe::abandon`]), the module
/// it was in (`active_file`'s position, by its index in `names`) failing, so that no lane waits for it.
fn abandon_lane(stripe: &super::checkpoint::Stripe, names: &[String], active_file: &Path, code: i32) {
    let i = stripe.index();
    let position = fs::read(active_file).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
    let failed = position.and_then(|Position { module, .. }| {
        let k = names.iter().position(|n| *n == module)?;
        Some((k, unbuilt_row(&module, format!("lane {i} ended for good in this module, with exit code {code}"))))
    });
    eprintln!("lane {i} ended for good with exit code {code}: the other lanes take its modules");
    stripe.abandon(failed);
}

/// After a build process ended: its exit code when the build ends with it, or none when the module it faulted in is
/// recorded and the build replays without it.
fn replay_after(result: ExitStatus, timed_out: bool, oom_before: Option<u64>, panic_file: &Path, active_file: &Path,
    failures: &mut Failures, out: &Path) -> std::io::Result<Option<i32>> {
    let code = result.code().unwrap_or_else(|| 128 + result.signal().unwrap_or(0));
    // A cancellation or an external kill still terminates the entire build.
    let cause = if timed_out { Cause::Timeout } else { match (result.signal(), result.code()) {
        (Some(libc::SIGKILL), _) if oom_before.zip(oom_kills()).is_some_and(|(a, b)| b > a) => Cause::OutOfMemory,
        (Some(libc::SIGABRT), _) | (None, Some(101)) if panic_file.exists() => Cause::Panic(fs::read_to_string(panic_file)?),
        (Some(sig @ (libc::SIGSEGV | libc::SIGBUS | libc::SIGABRT | libc::SIGFPE | libc::SIGILL)), _) => Cause::Signal(sig),
        _ => {
            if !result.success() { eprintln!("file build worker terminated: {result}"); }
            return Ok(Some(code));
        }
    }};
    let bytes = match fs::read(active_file) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound => {
            if timed_out {
                eprintln!("file build worker exceeded {} CPU seconds outside a module", MODULE_CPU_LIMIT.as_secs());
            } else {
                eprintln!("file build worker crashed outside an active module: {}", cause.reason());
            }
            return Ok(Some(code));
        }
        Err(err) => return Err(err),
    };
    let Position { module, phase } = serde_json::from_slice(&bytes)?;
    let failure = failures.entry(module.clone()).or_default();
    let (slot, stage) = match phase {
        Phase::Build => (&mut failure.build, "build"),
        Phase::Restore => (&mut failure.restore, "checkpoint restore"),
        Phase::StandIn => (&mut failure.stand_in, "stand-in"),
    };
    if slot.is_some() {
        eprintln!("module {module}: repeated fault during {stage}: {}", cause.reason());
        return Ok(Some(code));
    }
    eprintln!("module {module}: {} during {stage}, replaying file build: {}", cause.stage(), cause.reason());
    *slot = Some(cause);
    remove_outputs(out, &module)?;
    Ok(None)
}

/// A build's lanes: their number, the directory of their outputs, the checkpoints they share, and the build's module
/// names by build index.
pub(super) struct Lanes {
    pub count: usize,
    pub root: PathBuf,
    pub checkpoints: PathBuf,
    pub names: Vec<String>,
}

/// What the lanes' parent watches of a lane (see [`fork_lanes`]).
#[derive(Default)]
struct Watch {
    /// The lane's module position.
    position: Option<Position>,
    /// Its process tree's CPU time at its last module boundary.
    since: Duration,
    /// Whether it was stopped for exceeding [`MODULE_CPU_LIMIT`].
    stopped: bool,
    /// The kernel's OOM kills when it was forked.
    oom_before: Option<u64>,
}

pub(super) enum Fork {
    /// The lanes' parent, once every lane ended: the build's exit code.
    Parent(i32),
    /// A lane process, with its index.
    Lane(usize),
}

static IN_LANE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Whether this process is a lane forked by [`fork_lanes`].
pub(super) fn in_lane() -> bool { IN_LANE.load(std::sync::atomic::Ordering::Relaxed) }

/// Fork the lanes from this process, which holds the loaded dependencies they share, and supervise them: a lane that
/// faults in a module is forked afresh to replay without it. The parent stays single-threaded and samples the memory
/// of the whole build into OUT. `startup` is the shared load's instructions and cycles, the build's first unit.
#[cfg(target_os = "macos")]
pub(super) fn fork_lanes(_: &Lanes, _: &Path, _: (u64, u64)) -> Fork {
    unreachable!("Mac file builds use a single exec worker")
}

#[cfg(target_os = "linux")]
pub(super) fn fork_lanes(lanes: &Lanes, out: &Path, startup: (u64, u64)) -> Fork {
    // fork() copies only the calling thread, so no other may run: the process's main thread waits for this one (the
    // stack thread, `crate::stack::run`) to end and holds no lock meanwhile, and the event loop of Lean's tasks,
    // whose file descriptors the lanes would share, does not exist yet.
    let me = unsafe { libc::gettid() };
    let main = std::process::id() as libc::pid_t;
    let threads: Vec<libc::pid_t> = fs::read_dir("/proc/self/task").expect("this process's threads").flatten()
        .filter_map(|t| t.file_name().to_str()?.parse().ok()).collect();
    assert!(threads.iter().all(|&t| t == me || t == main), "threads besides the main one before forking lanes: {threads:?}");
    assert!(!lean_rt::prims::uv::used(), "the event loop exists before forking lanes");
    let unit = serde_json::json!({"unit": "startup", "module": null, "stage": "startup", "instructions": startup.0,
        "cycles": startup.1, "after": [], "resource": null});
    fs::write(lanes.root.join("startup.jsonl"), format!("{unit}\n")).expect("write the lanes' startup unit");
    let mut recorder = super::memory::Recorder::new(out, false);
    let works: Vec<PathBuf> = (0..lanes.count).map(|i| {
        let work = lanes.root.join(format!(".recovery-{i}"));
        fs::create_dir_all(&work).expect("create a lane's recovery directory");
        work
    }).collect();
    let mut failures: Vec<Failures> = (0..lanes.count).map(|_| Failures::new()).collect();
    let mut running: rustc_hash::FxHashMap<libc::pid_t, usize> = Default::default();
    let mut watch: Vec<Watch> = (0..lanes.count).map(|_| Watch::default()).collect();
    let mut codes = vec![None; lanes.count];
    // In the lane: its index; in the parent: none, with the lane running.
    let fork = |i: usize, failures: &Failures, running: &mut rustc_hash::FxHashMap<libc::pid_t, usize>,
                watch: &mut Watch| -> Option<usize> {
        let work = &works[i];
        for f in ["active.json", "panic.txt"] { remove_if_present(&work.join(f)).expect("clear a lane's position"); }
        fs::write(work.join("skips.json"), serde_json::to_vec(failures).expect("serialize skips")).expect("write a lane's skips");
        *watch = Watch { oom_before: oom_kills(), ..Watch::default() };
        match unsafe { libc::fork() } {
            -1 => panic!("fork a lane: {}", std::io::Error::last_os_error()),
            0 => {
                // A lane must not outlive the build.
                if unsafe { libc::prctl(libc::PR_SET_PDEATHSIG, libc::SIGKILL) } != 0 || unsafe { libc::getppid() } != main {
                    unsafe { libc::_exit(1) };
                }
                IN_LANE.store(true, std::sync::atomic::Ordering::Relaxed);
                // Each lane writes its own log, which the build's log takes whole once the lanes end: lanes writing to
                // one log interleave within lines.
                let log = fs::File::options().create(true).append(true).open(lanes.root.join(format!("{i}.log"))).expect("open a lane's log");
                if unsafe { libc::dup2(std::os::fd::AsRawFd::as_raw_fd(&log), libc::STDERR_FILENO) } < 0 {
                    panic!("redirect a lane's log: {}", std::io::Error::last_os_error());
                }
                // SAFETY: the lane is single-threaded.
                unsafe {
                    std::env::set_var("LEAP_BUILD_STRIPE", format!("{i}/{}", lanes.count));
                    std::env::set_var("LEAP_BUILD_CHECKPOINTS", &lanes.checkpoints);
                    std::env::set_var(RECOVERY, work);
                }
                Some(i)
            }
            pid => { running.insert(pid, i); None }
        }
    };
    for i in 0..lanes.count {
        if let Some(i) = fork(i, &failures[i], &mut running, &mut watch[i]) { return Fork::Lane(i); }
    }
    loop {
        recorder.sample(main as u32);
        let mut status = 0;
        let pid = unsafe { libc::waitpid(-1, &mut status, libc::WNOHANG) };
        if pid < 0 { panic!("wait for the lanes: {}", std::io::Error::last_os_error()); }
        if pid == 0 {
            // A lane that computes past the limit between two module boundaries is stopped and replays without the
            // module it was in.
            for (&pid, &i) in &running {
                let active = fs::read(works[i].join("active.json")).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
                let cpu = tree_cpu(pid as u32);
                let w = &mut watch[i];
                if active != w.position || cpu < w.since {
                    // A process of the tree that exits takes its time out of the sum.
                    w.position = active;
                    w.since = cpu;
                } else if !w.stopped && cpu - w.since >= MODULE_CPU_LIMIT {
                    unsafe { libc::kill(pid, libc::SIGKILL) };
                    w.stopped = true;
                }
            }
            std::thread::sleep(super::memory::SAMPLE_INTERVAL);
            continue;
        }
        let i = running.remove(&pid).expect("a lane process");
        let result = <ExitStatus as ExitStatusExt>::from_raw(status);
        let replay = replay_after(result, watch[i].stopped, watch[i].oom_before, &works[i].join("panic.txt"), &works[i].join("active.json"),
            &mut failures[i], &lanes.root.join(i.to_string())).expect("supervise a lane");
        match replay {
            Some(code) => {
                if code != 0 {
                    let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), i, lanes.count);
                    abandon_lane(&stripe, &lanes.names, &works[i].join("active.json"), code);
                }
                codes[i] = Some(code);
            }
            None => if let Some(i) = fork(i, &failures[i], &mut running, &mut watch[i]) { return Fork::Lane(i); },
        }
        if codes.iter().all(Option::is_some) {
            recorder.save(None);
            return Fork::Parent(codes.into_iter().flatten().find(|&c| c != 0).unwrap_or(0));
        }
    }
}

pub(super) fn remove_outputs(out: &Path, module: &str) -> std::io::Result<()> {
    for suffix in ["bin", "jsonl", "diff.json"] {
        remove_if_present(&out.join(format!("{module}.{suffix}")))?;
    }
    Ok(())
}

#[derive(Default)]
pub(super) struct Recovery {
    dir: Option<PathBuf>,
    failures: Failures,
}

impl Recovery {
    pub fn start() -> Self {
        let Some(dir) = std::env::var_os(RECOVERY).map(PathBuf::from) else { return Self::default() };
        let failures = serde_json::from_slice(&fs::read(dir.join("skips.json")).expect("read build recovery plan"))
            .expect("parse build recovery plan");
        let panic_file = dir.join("panic.txt");
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let _ = fs::write(&panic_file, info.to_string());
            report(info);
        }));
        Self { dir: Some(dir), failures }
    }

    pub fn failure(&self, module: &str) -> Option<&Failure> {
        self.failures.get(module)
    }

    pub fn replaying(&self) -> bool { !self.failures.is_empty() }

    pub fn enter(&self, module: &str, phase: Phase) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("panic.txt")).expect("clear previous panic");
            let tmp = dir.join("next.json");
            fs::write(&tmp, serde_json::to_vec(&Position { module: module.into(), phase }).unwrap()).expect("record build position");
            fs::rename(tmp, dir.join("active.json")).expect("publish build position");
        }
    }

    pub fn leave(&self) {
        if let Some(dir) = &self.dir {
            remove_if_present(&dir.join("active.json")).expect("clear build position");
        }
    }
}

/// A build split over lanes, processes forked from the one that loaded the dependencies ([`super::fork_lanes`]), each
/// building the modules it claims and restoring the others from the lanes' shared checkpoints (`checkpoint::Lane`).
/// OUT gets the modules' outputs and their status rows in build order.
mod lanes {
    use std::{fs, path::Path};

    const MAX_LANES: usize = 8;
    /// The memory a lane needs: the largest of the three projects' full builds at 8 lanes, CompStark's, takes 21.3 GiB
    /// of the machine's memory at its peak, 2.7 GiB a lane.
    const LANE_MEMORY: u64 = 2765 << 20;

    /// How many lanes build: `LEAP_BUILD_LANES` when set, otherwise as many as the cores, the available memory and the
    /// modules to build allow, up to [`MAX_LANES`].
    // Forking a live multithreaded Darwin process and continuing to elaborate is unsupported.
    // Use the exec-based worker until independent exec lanes can share checkpoints on macOS.
    #[cfg(target_os = "macos")]
    pub(super) fn count(_: &[String]) -> usize { 1 }

    #[cfg(target_os = "linux")]
    pub(super) fn count(args: &[String]) -> usize {
        if let Ok(lanes) = std::env::var("LEAP_BUILD_LANES") {
            return lanes.parse().expect("LEAP_BUILD_LANES: a number of lanes");
        }
        let layout = super::super::layout::Layout::new(&super::super::deps::DependencySet::load(Path::new(&args[1])).within(Path::new(&args[2])), Path::new(&args[2]), Path::new(&args[0]));
        let modules = layout.closure(&super::super::targets(&args[6..]).only).into_iter().filter(|&taken| taken).count();
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
        let available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
            .expect("MemAvailable") * 1024;
        MAX_LANES.min(cores).min((available / LANE_MEMORY) as usize).min(modules).max(1)
    }

    /// Returns the build's exit code.
    pub(super) fn run(args: &[String], out: &Path, lanes: usize) -> i32 {
        let root = out.join("lanes");
        if root.exists() { fs::remove_dir_all(&root).expect("discard earlier lanes"); }
        let checkpoints = root.join("checkpoints");
        fs::create_dir_all(&checkpoints).expect("create lane checkpoints");
        fs::create_dir_all(out.join("artifacts")).expect("create the build's artifact store");
        std::os::unix::fs::symlink("../../artifacts", checkpoints.join("artifacts")).expect("link the lanes' artifact store");
        // The lanes elaborate in this process's file-build allocator, set up before any Lean object.
        lean_rt::obj::prepare_file_build_allocator();
        let targets = super::super::targets(&args[6..]);
        let p = |i: usize| Path::new(&args[i]);
        let layout = super::super::layout::Layout::new(&super::super::deps::DependencySet::load(p(1)).within(p(2)), p(2), p(0));
        let selected = layout.closure(&targets.only);
        let lane_set = super::Lanes { count: lanes, root: root.clone(), checkpoints, names: layout.names };
        let code = super::super::driver::build_lanes(p(0), p(1), p(2), p(3), p(4), out, &targets.only, targets.parser_bootstrap,
            targets.lake_workspace, targets.toolchain, &lane_set);
        let super::Lanes { checkpoints, names, .. } = lane_set;
        // Every lane ended: a module none published (every lane that could build it ended for good) still gets its row.
        super::super::checkpoint::publish_unbuilt(&checkpoints, &names, &selected,
            |module| super::unbuilt_row(module, "every lane ended before building it".into()));
        let mut stderr = std::io::stderr().lock();
        for i in 0..lanes {
            let Ok(mut log) = fs::File::open(root.join(format!("{i}.log"))) else { continue };
            std::io::copy(&mut log, &mut stderr).expect("copy a lane's log");
        }
        drop(stderr);
        // Status rows in build order, from the checkpoints every lane published.
        let mut rows: Vec<(usize, String)> = fs::read_dir(&checkpoints).expect("lane checkpoints").filter_map(|e| {
            let e = e.ok()?;
            let k: usize = e.file_name().to_str()?.parse().ok()?;
            Some((k, fs::read_to_string(e.path().join("status.json")).ok()?))
        }).collect();
        rows.sort_by_key(|r| r.0);
        fs::write(out.join("status.jsonl"), rows.into_iter().map(|r| r.1).collect::<String>()).expect("write status.jsonl");
        // Each module's outputs, from the lane that built it.
        for i in 0..lanes {
            let Ok(dir) = fs::read_dir(root.join(i.to_string())) else { continue };
            for e in dir.flatten() {
                let name = e.file_name();
                if !e.path().is_file() || !name.to_string_lossy().contains('.') || name == "status.jsonl" || name == "trace.jsonl" { continue; }
                let target = out.join(&name);
                if !target.exists() { let _ = fs::hard_link(e.path(), &target); }
            }
        }
        merge_traces(&root, out, lanes);
        code
    }

    /// The lanes' `trace.jsonl` as one: the shared load the lanes are forked after, first, as `startup`; the largest
    /// lane's own setup, charged per core as `lane-startup`; each module's units from the lane that built it, the last
    /// it wrote of each (a lane that faulted after writing a module's units writes them again when it replays), and a
    /// unit without cost for each that another waits on and no lane wrote (a module whose lane ended for good in it);
    /// and each restored module's cost, the lane restore of median instructions, with its cycles.
    fn merge_traces(root: &Path, out: &Path, lanes: usize) {
        use serde_json::Value;
        let mut startup: Option<Value> = None;
        let mut units = Vec::new();
        let mut restores: std::collections::BTreeMap<String, Vec<(u64, u64)>> = Default::default();
        for i in 0..lanes {
            let Ok(text) = fs::read_to_string(root.join(i.to_string()).join("trace.jsonl")) else { continue };
            for line in text.lines() {
                let unit: Value = serde_json::from_str(line).expect("lane trace unit");
                match unit["stage"].as_str() {
                    Some("startup") => if startup.as_ref().is_none_or(|s| s["instructions"].as_u64() < unit["instructions"].as_u64()) {
                        let mut unit = unit;
                        unit["unit"] = "lane-startup".into();
                        startup = Some(unit);
                    },
                    Some("restore") => restores.entry(unit["module"].as_str().expect("restored module").to_owned()).or_default()
                        .push((unit["instructions"].as_u64().expect("restore instructions"), unit["cycles"].as_u64().expect("restore cycles"))),
                    _ => units.push(unit),
                }
            }
        }
        let mut text = fs::read_to_string(root.join("startup.jsonl")).expect("the lanes' shared startup unit");
        let last: std::collections::HashMap<String, usize> = units.iter().enumerate()
            .map(|(i, u)| (u["unit"].as_str().expect("a unit's name").to_owned(), i)).collect();
        let mut units: Vec<Value> = units.iter().enumerate().filter(|(i, u)| last[u["unit"].as_str().expect("a unit's name")] == *i)
            .map(|(_, u)| u.clone()).collect();
        let mut written: std::collections::HashSet<String> = units.iter().map(|u| u["unit"].as_str().expect("a unit's name").to_owned()).collect();
        written.insert("startup".into());
        let awaited: Vec<String> = units.iter().flat_map(|u| u["after"].as_array().into_iter().flatten())
            .map(|a| a.as_str().expect("a unit's name").to_owned()).collect();
        for name in awaited {
            if !written.insert(name.clone()) { continue; }
            let (module, stage) = name.rsplit_once('/').expect("a unit MODULE/STAGE");
            units.push(serde_json::json!({"unit": name, "module": module, "stage": stage, "instructions": 0, "cycles": 0,
                "after": [], "resource": null}));
        }
        for unit in startup.into_iter().chain(units) { text += &format!("{unit}\n"); }
        for (module, mut costs) in restores {
            costs.sort_unstable();
            let (instructions, cycles) = costs[costs.len() / 2];
            let unit = serde_json::json!({"unit": format!("{module}/restore"), "module": module, "stage": "restore", "instructions": instructions, "cycles": cycles});
            text += &format!("{unit}\n");
        }
        fs::write(out.join("trace.jsonl"), text).expect("write trace.jsonl");
    }
}
