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
use crate::kernel::worker::{LOST_IDLE, LOST_IN_REQUEST};

const RECOVERY: &str = "LEAP_BUILD_RECOVERY";

/// The environment variables that make a build process a lane of another build (its stripe, the shared checkpoint
/// store, its recovery directory and its kernel worker), which a lane sets for itself and its Lean code reads, and a
/// dependency run sets for its build (the checkpoint store).
pub(crate) const LANE_VARIABLES: [&str; 5] = ["LEAP_BUILD_STRIPE", "LEAP_BUILD_CHECKPOINTS", RECOVERY, "LEAP_BUILD_KERNEL", "LEAP_BUILD_MODULE"];
type Failures = BTreeMap<String, Failure>;

#[derive(Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub(super) enum Phase {
    Build,
    Restore,
    StandIn,
    /// Converting stock's `.olean` of the module (`driver::from_olean`): a fault there builds the module from source.
    Olean,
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
            Self::Signal(sig) => format!("build worker terminated by {}", leap_sys::process::wait_status(*sig)),
            Self::OutOfMemory => "build worker ran out of memory".into(),
            Self::Timeout => format!("module exceeded {} CPU seconds", MODULE_CPU_LIMIT.as_secs()),
        }
    }
}

/// A module whose build lost its kernel process this often fails: its own Lean code ends that process.
const KERNEL_LOSSES: u32 = 3;

#[derive(Default, Serialize, Deserialize)]
pub(super) struct Failure {
    /// Whether the kernel process ended while a request of the module's build ran ([`LOST_IN_REQUEST`]): it builds
    /// again with a kernel process of its own.
    pub kernel_lost: bool,
    /// How often its build lost its kernel process ([`KERNEL_LOSSES`]).
    pub kernel_losses: u32,
    pub build: Option<Cause>,
    pub restore: Option<Cause>,
    pub stand_in: Option<Cause>,
    pub olean: Option<Cause>,
}

fn remove_if_present(path: &Path) -> std::io::Result<()> {
    match fs::remove_file(path) {
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        result => result,
    }
}

pub(crate) fn supervise(args: &[String]) -> i32 {
    let out = Path::new(&super::Inputs::parse(args).1[0]);
    fs::create_dir_all(out).expect("create OUT");
    if std::env::var_os("LEAP_BUILD_STRIPE").is_some() {
        return supervise_worker(args, out);
    }
    // A build of more than one module runs in lanes, however many there are, so that each module's process starts from
    // the dependencies alone, as a `lean` process does: no module sees another's initializers or global state. A
    // dependency run's checkpoint store (`LEAP_BUILD_CHECKPOINTS`) is the lanes' too.
    let (inputs, rest) = super::Inputs::parse(args);
    let targets = super::targets(&rest[1..]);
    let (set, layout) = inputs.layout();
    let (lanes, modules) = lanes::plan(&layout, &targets);
    if modules > 1 || std::env::var_os("LEAP_BUILD_CHECKPOINTS").is_some() {
        lanes::run(inputs, targets, set, layout, out, lanes)
    } else {
        drop((set, layout));
        supervise_worker(args, out)
    }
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
    let mut last_check = std::time::Instant::now();
    loop {
        if let Some(status) = child.try_wait()? { return Ok((status, false)); }
        if last_check.elapsed() >= Duration::from_secs(1) {
            last_check = std::time::Instant::now();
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
        }
        std::thread::sleep(Duration::from_millis(20));
    }
}

/// The CPU time (user and system) of process `pid` and its descendants.
fn tree_cpu(pid: u32) -> Duration {
    let ticks = leap_sys::process::clock_ticks_per_sec();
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
        let task_dir = std::path::PathBuf::from(format!("/proc/{p}/task"));
        if let Ok(names) = leap_sys::allocator::read_dir_names(&task_dir) {
            for name in names {
                if let Ok(children) = fs::read_to_string(task_dir.join(name).join("children")) {
                    todo.extend(children.split_whitespace().filter_map(|c| c.parse::<u32>().ok()));
                }
            }
        }
    }
    Duration::from_millis(total * 1000 / ticks)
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
    // The worker owns a live kernel process, so it must stop when its supervisor dies.
    leap_sys::process::die_with_parent_cmd(&mut worker);
    let striped = std::env::var_os("LEAP_BUILD_STRIPE").is_some();
    loop {
        remove_if_present(&active_file)?;
        remove_if_present(&panic_file)?;
        fs::write(work.join("skips.json"), serde_json::to_vec(&failures)?)?;
        let oom_before = if striped { oom_kills() } else { None };
        let (result, timed_out) = wait_for_worker(&mut worker, &active_file)?;
        if let Some(code) = replay_after(result, timed_out, oom_before, &panic_file, &active_file, &mut failures, out)? {
            if code != 0 && let Some(stripe) = super::checkpoint::Stripe::from_env() {
                let (_, layout) = super::Inputs::parse(args).0.layout();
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
            if !result.success() && code != NEXT_MODULE { eprintln!("file build worker terminated: {result}"); }
            return Ok(Some(code));
        }
    }};
    // The kernel process the lane used ended: the lane runs again, and the module builds again, unless it was the
    // module's request that ended a kernel process of its own.
    let lost = match &cause {
        Cause::Panic(message) if message.contains(LOST_IN_REQUEST) => Some(true),
        Cause::Panic(message) if message.contains(LOST_IDLE) => Some(false),
        _ => None,
    };
    let bytes = match fs::read(active_file) {
        Ok(bytes) => bytes,
        Err(err) if err.kind() == std::io::ErrorKind::NotFound && lost.is_some() => {
            eprintln!("file build worker lost its kernel outside an active module: {}", cause.reason());
            return Ok(None);
        }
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
    if let Some(in_request) = lost
        && !(in_request && failure.kernel_lost)
        && failure.kernel_losses < KERNEL_LOSSES
    {
        failure.kernel_losses += 1;
        eprintln!("module {module}: {}, building it again{}", cause.reason(), if in_request { " with a kernel process of its own" } else { "" });
        failure.kernel_lost |= in_request;
        remove_outputs(out, &module)?;
        return Ok(None);
    }
    let (slot, stage) = match phase {
        Phase::Build => (&mut failure.build, "build"),
        Phase::Restore => (&mut failure.restore, "checkpoint restore"),
        Phase::StandIn => (&mut failure.stand_in, "stand-in"),
        Phase::Olean => (&mut failure.olean, "stock .olean conversion"),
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
    /// The kernel session the zygote's kernel opened for it, whose time counts with the lane's.
    kernel: Option<crate::kernel::worker::EndpointId>,
}

impl Watch {
    /// End the lane's kernel session: its running check is cancelled, and one whose lane ended before connecting to
    /// it would wait for that connection forever and keep its kernel process from retiring.
    fn kill_kernel(&self) {
        if let Some(kernel) = &self.kernel { kernel.cancel(); }
    }

    /// The CPU time of the lane's kernel session.
    fn kernel_cpu(&self) -> Duration {
        self.kernel.map_or(Duration::ZERO, |kernel| Duration::from_nanos(kernel.cpu_times().iter().sum()))
    }
}

/// A lane process's exit status after the module it built: the zygote forks the lane again for its next one.
pub(super) const NEXT_MODULE: i32 = 75;

/// End a lane's process with `code`, its output flushed: without the thread-local destructors and exit handlers that
/// `std::process::exit` runs, which would free the state the process shares with its zygote and so copy its pages.
pub(super) fn end_lane(code: i32) -> ! {
    use std::io::Write;
    let _ = (std::io::stdout().flush(), std::io::stderr().flush());
    // Done with its module: the lanes' parent takes what it learned while this one's memory is unmapped.
    if code == NEXT_MODULE && let Some(mut done) = LANE_DONE.lock().unwrap_or_else(|e| e.into_inner()).take() {
        let _ = done.write_all(b"1");
    }
    leap_sys::process::exit_now(code)
}

pub(super) enum Fork {
    /// The lanes' parent, once every lane ended: the build's exit code.
    Parent(i32),
    /// A lane process, with its index and whether it should save learned runtime state.
    Lane(usize, bool),
}

/// Lower the calling thread's scheduling priority below the zygote's and its kernel zygote's, once forked as a lane or a
/// lane's kernel worker, while single-threaded (the threads it starts inherit it): the zygote installs, releases and
/// forks serially for every lane, and a lane that shares its CPU otherwise holds up every lane waiting to be forked.
pub(crate) fn yield_to_zygote() {
    let err = leap_sys::uv::setpriority(0, 10);
    if err != 0 {
        panic!("lower a lane's priority: {}", std::io::Error::from_raw_os_error(-err));
    }
}

/// The zygote's side of each of its forks, a lane's or a helper's: what it made so far is sealed for the child (a new
/// publish epoch), so that it writes none of the child's pages afterwards, and the write watch takes the child's view.
pub(crate) fn seal_zygote_for_fork() {
    lean_rt::obj::seal_for_fork();
    leap_sys::allocator::seal_publish_for_fork();
    if leap_sys::write_watch::enabled() { lean_rt::ensure_segv_handler(); }
    leap_sys::write_watch::before_fork();
    leap_sys::allocator::before_fork();
}

/// In the zygote, right after a fork ([`seal_zygote_for_fork`]), whether it made a child or not: its default heap again,
/// and the pages the child maps protected for the watch.
pub(crate) fn zygote_after_fork_parent() {
    leap_sys::allocator::after_fork_parent();
    leap_sys::write_watch::arm_zygote();
}

/// A process [`fork_child`] made, as each side sees it.
pub(crate) enum Forked {
    Child,
    /// The child's pid, and a pidfd that turns readable when it exits.
    Parent(libc::pid_t, std::os::fd::OwnedFd),
}

/// Ask Linux to terminate this forked child with `SIGKILL` when `parent` dies, and exit immediately if `parent` already died.
pub(crate) fn die_with_parent(parent: libc::pid_t) {
    if !leap_sys::process::set_pdeathsig_kill(parent) {
        leap_sys::process::exit_now(1);
    }
}

/// Fork this process (`what` names the child in a failure), the child dying with it: fork() copies only the calling
/// thread, so no other may run: the process's main thread waits for this one (the stack thread, `crate::stack::run`)
/// to end and holds no lock meanwhile, and the event loop of Lean's tasks, whose file descriptors the children would
/// share, does not exist.
pub(crate) fn fork_child(what: &str) -> Forked {
    assert!(!lean_rt::prims::uv::used(), "the event loop exists when forking {what}");
    match leap_sys::process::fork_child_pidfd(what) {
        Err(err) => panic!("fork {what}: {err}"),
        Ok(None) => Forked::Child,
        Ok(Some((pid, pidfd))) => Forked::Parent(pid, pidfd),
    }
}

/// Whether the child whose pidfd is `pidfd` ([`fork_child`]) ended, which reaps it.
pub(crate) fn exited(pidfd: &std::os::fd::OwnedFd) -> bool {
    leap_sys::process::pidfd_exited(pidfd)
}

static IN_LANE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// In a lane's process: the write end of the pipe on which it tells its parent it is done ([`end_lane`]).
static LANE_DONE: std::sync::Mutex<Option<std::io::PipeWriter>> = std::sync::Mutex::new(None);

/// A lane's process, as its parent holds it: the lane's index, a pidfd readable once it exits, and the read end of the
/// pipe readable once it is done with its module (a byte) or ends otherwise (none), until read.
struct LaneProcess {
    lane: usize,
    pidfd: std::os::fd::OwnedFd,
    done: Option<std::io::PipeReader>,
}

fn self_cpu_seconds() -> (f64, f64) {
    let Ok(stat) = fs::read_to_string("/proc/self/stat") else { return (0.0, 0.0) };
    let Some(after_comm) = stat.rsplit_once(')').map(|(_, s)| s) else { return (0.0, 0.0) };
    let mut fields = after_comm.split_whitespace();
    let utime: u64 = fields.nth(11).and_then(|s| s.parse().ok()).unwrap_or(0);
    let stime: u64 = fields.next().and_then(|s| s.parse().ok()).unwrap_or(0);
    let hz = leap_sys::process::clock_ticks_per_sec() as f64;
    (utime as f64 / hz, stime as f64 / hz)
}

fn log_zygote_memory(forks: u64) {
    let (mut rss_kib, mut anon_kib) = (0u64, 0u64);
    if let Ok(status) = fs::read_to_string("/proc/self/status") {
        for line in status.lines() {
            if let Some(rest) = line.strip_prefix("VmRSS:") {
                rss_kib = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
            } else if let Some(rest) = line.strip_prefix("RssAnon:") {
                anon_kib = rest.split_whitespace().next().and_then(|s| s.parse().ok()).unwrap_or(0);
            }
        }
    }
    // Huge pages map memory a fork copies one page-table entry for per 2 MiB: what is left in 4 KiB pages is what fork
    // time grows with.
    let thp_kib: u64 = fs::read_to_string("/proc/self/smaps_rollup").ok().and_then(|rollup| {
        rollup.lines().find_map(|line| line.strip_prefix("AnonHugePages:").and_then(|rest| rest.split_whitespace().next()?.parse().ok()))
    }).unwrap_or(0);
    let pub_mib = leap_sys::allocator::pub_used_bytes() as f64 / (1024.0 * 1024.0);
    let pub_payload_mib = leap_sys::allocator::pub_payload_bytes() as f64 / (1024.0 * 1024.0);
    let pub_slack_mib = leap_sys::allocator::pub_seal_slack_bytes() as f64 / (1024.0 * 1024.0);
    let pub_rel_mib = leap_sys::allocator::pub_released_bytes() as f64 / (1024.0 * 1024.0);
    let priv_mib = leap_sys::allocator::priv_used_bytes() as f64 / (1024.0 * 1024.0);
    let rs = leap_sys::allocator::pub_region_stats();
    let vmas: usize = fs::read_to_string("/proc/self/maps").map_or(0, |m| m.lines().count());
    let mb = |b: usize| b as f64 / (1024.0 * 1024.0);
    let (cpu_user, cpu_sys) = self_cpu_seconds();
    const OWNER_NAMES: [&str; 16] = [
        "unk", "fbase", "r_ent", "r_ents", "r_cst", "r_krn", "r_rec", "r_wrm",
        "comp", "info", "abs", "fseal", "o12", "o13", "o14", "o15",
    ];
    let mut priv_ow = String::new();
    for (i, &b) in rs.priv_large_by_owner.iter().enumerate() {
        if b >= 1024 * 1024 {
            if !priv_ow.is_empty() { priv_ow.push(','); }
            priv_ow.push_str(&format!("{}={:.1}", OWNER_NAMES[i], mb(b)));
        }
    }
    eprintln!(
        "[zygote-mem] forks={forks} rss_mib={:.2} anon_mib={:.2} thp_mib={:.2} pub_mib={pub_mib:.2} pub_payload_mib={pub_payload_mib:.2} pub_slack_mib={pub_slack_mib:.2} pub_released_mib={pub_rel_mib:.2} priv_mib={priv_mib:.2} priv_sm={:.1}/{:.1} priv_lg={:.1}[{priv_ow}] dense={:.1} ded={:.1}/{:.1} eph={:.1}(live={:.1},rel={:.1}) simp={:.1}/{:.1} inst={:.1}/{:.1} views={:.1}/{:.1} pins={} vmas={vmas} cpu_user_s={cpu_user:.3} cpu_sys_s={cpu_sys:.3} cpu_total_s={:.3}",
        rss_kib as f64 / 1024.0,
        anon_kib as f64 / 1024.0,
        thp_kib as f64 / 1024.0,
        mb(rs.priv_small_live), mb(rs.priv_small_chunks_bytes), mb(rs.priv_large_bytes),
        mb(rs.dense_used),
        mb(rs.ded_used), mb(rs.ded_released),
        mb(rs.eph_used), mb(rs.eph_live), mb(rs.eph_released),
        mb(rs.simp_used), mb(rs.simp_released),
        mb(rs.inst_used), mb(rs.inst_released),
        mb(rs.views_used), mb(rs.views_released),
        rs.bulk_pins,
        cpu_user + cpu_sys,
    );
}

/// Whether this process is a lane's, or this thread builds a module of a build that builds modules on threads: either
/// builds what it was dispatched over the publisher's sealed state.
pub(crate) fn in_lane() -> bool {
    IN_LANE.load(std::sync::atomic::Ordering::Relaxed) || leap_sys::allocator::in_module_thread()
}

/// Fork the lanes from this process, which holds the loaded dependencies they share, and supervise them: a lane's process
/// builds one module, which `zygote` claims for it after installing the modules it imports, and ends; the lane is forked
/// again for its next, and afresh to replay without a module it faulted in. The parent stays single-threaded and
/// samples the memory of the whole build into OUT. `startup` is the shared load's instructions and cycles, the build's
/// first unit.
///
/// With `threads`, the publisher builds each module on a thread of its own in place of a lane's process
/// ([`super::threads`]), and returns once every module is built.
pub(super) fn fork_lanes(lanes: &Lanes, out: &Path, startup: (u64, u64), track_mem: bool, zygote: &mut super::checkpoint::Zygote,
                         threads: Option<Threads<'_>>) -> Fork {
    match threads {
        // The module threads' scope: a forked lane leaves it on its own stack, whose scope data the zygote allocated
        // where a lane cannot reach.
        Some(threads) => std::thread::scope(|scope| fork_lanes_in(Some(scope), lanes, out, startup, track_mem, zygote, Some(threads))),
        None => fork_lanes_in(None, lanes, out, startup, track_mem, zygote, None),
    }
}

/// What the publisher builds modules on threads with: itself, and what every module shares.
pub(super) struct Threads<'a> {
    pub(super) publisher: &'a leap_sys::generation::Publisher,
    pub(super) shared: &'a super::driver::ModuleShared<'a>,
}

fn fork_lanes_in<'scope, 'env>(scope: Option<&'scope std::thread::Scope<'scope, 'env>>, lanes: &Lanes, out: &Path, startup: (u64, u64),
                               track_mem: bool, zygote: &mut super::checkpoint::Zygote, threads: Option<Threads<'env>>) -> Fork {
    // The module threads running, when the build builds modules on threads.
    let mut module_threads: Vec<super::threads::ModuleThread<'scope>> = Vec::new();
    let main = std::process::id();
    if crate::instr::enabled() {
        let unit = serde_json::json!({"unit": "startup", "module": null, "stage": "startup", "instructions": startup.0,
            "cycles": startup.1, "after": [], "resource": null});
        fs::write(lanes.root.join("startup.jsonl"), format!("{unit}\n")).expect("write the lanes' startup unit");
    }
    let mut recorder = track_mem.then(|| super::memory::Recorder::new(out, false));
    let works: Vec<PathBuf> = (0..lanes.count).map(|i| {
        let work = lanes.root.join(format!(".recovery-{i}"));
        fs::create_dir_all(&work).expect("create a lane's recovery directory");
        fs::create_dir_all(lanes.root.join(i.to_string())).expect("create a lane's output directory");
        work
    }).collect();
    let mut failures: Vec<Failures> = (0..lanes.count).map(|_| Failures::new()).collect();
    // The lanes' processes, by pid: each lane's index and a pidfd that turns readable when it exits.
    let mut running: rustc_hash::FxHashMap<libc::pid_t, LaneProcess> = Default::default();
    // The lanes' processes that said they are done with their module and are ending, their kernel sessions ended: each
    // lane forks again once its process is reaped.
    let mut leaving: rustc_hash::FxHashMap<libc::pid_t, LaneProcess> = Default::default();
    let mut watch: Vec<Watch> = (0..lanes.count).map(|_| Watch::default()).collect();
    let mut codes = vec![None; lanes.count];
    // The lanes between two processes, lowest index first.
    let mut idle: std::collections::BTreeSet<usize> = (0..lanes.count).collect();
    let mut lane_dirty = vec![true; lanes.count];
    let mut lane_externs_len = vec![usize::MAX; lanes.count];
    let zygote_watch_log = lanes.root.join("write-watch-zygote.jsonl");
    leap_sys::write_watch::log_header(&zygote_watch_log);
    let lane_forks = std::cell::Cell::new(0u64);
    // In the lane: its index; in the parent: none, with the lane running.
    let fork = |i: usize, module: usize, kernel: Option<(String, crate::kernel::worker::EndpointId)>, failures: &Failures,
                dirty: &mut bool, externs_stale: bool, oom_before: Option<u64>,
                running: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>, watch: &mut Watch| -> Option<usize> {
        let cur_forks = lane_forks.get() + 1;
        lane_forks.set(cur_forks);
        let attempt_id = if leap_sys::write_watch::enabled() {
            leap_sys::write_watch::next_attempt_id()
        } else {
            0
        };
        let work = &works[i];
        if *dirty {
            for f in ["active.json", "panic.txt"] { remove_if_present(&work.join(f)).expect("clear a lane's position"); }
            let skips = work.join("skips.json");
            if !failures.is_empty() || !skips.exists() {
                fs::write(&skips, serde_json::to_vec(failures).expect("serialize skips")).expect("write a lane's skips");
            }
            *dirty = false;
        }
        *watch = Watch { oom_before, kernel: kernel.as_ref().map(|k| k.1), ..Watch::default() };
        let (done_read, done_write) = std::io::pipe().expect("a lane's pipe");
        // Copy `work` and `kernel` name onto the stack before `fork()` so the child never dereferences
        // allocations in the zygote's `MADV_DONTFORK` private heap.
        use std::os::unix::ffi::OsStrExt;
        let work_bytes = work.as_os_str().as_bytes();
        let mut work_buf = [0u8; 4096];
        assert!(work_bytes.len() <= work_buf.len(), "recovery path exceeds stack buffer");
        work_buf[..work_bytes.len()].copy_from_slice(work_bytes);
        let work_len = work_bytes.len();
        let mut kernel_buf = [0u8; 256];
        let kernel_len = if let Some((name, _)) = &kernel {
            let b = name.as_bytes();
            assert!(b.len() <= kernel_buf.len(), "kernel socket name exceeds stack buffer");
            kernel_buf[..b.len()].copy_from_slice(b);
            Some(b.len())
        } else {
            None
        };
        super::memory::collapse_heap();
        if leap_sys::write_watch::enabled() {
            leap_sys::write_watch::log_dispatch(&zygote_watch_log, attempt_id, i, &lanes.names[module]);
        }
        seal_zygote_for_fork();
        match fork_child("a lane") {
            Forked::Child => {
                // The lane's writes to what it inherited are watched from its first instruction: those of its setup
                // (phase 0), a fixed number per lane, and those of its module's build, none.
                leap_sys::write_watch::in_child_reset(attempt_id);
                leap_sys::write_watch::arm_lane();
                // Whatever the lane allocates, from here on, in a heap of its own.
                crate::elab::allocator_after_fork();
                IN_LANE.store(true, std::sync::atomic::Ordering::Relaxed);
                crate::shared::set_zygote_mode(false);
                if externs_stale {
                    crate::elab::lean_meta::mark_externs_stale();
                }
                drop(done_read);
                *LANE_DONE.lock().unwrap_or_else(|e| e.into_inner()) = Some(done_write);
                yield_to_zygote();
                // Each lane writes its own log, which the build's log takes whole once the lanes end: lanes writing to
                // one log interleave within lines.
                let log = fs::File::options().create(true).append(true).open(lanes.root.join(format!("{i}.log"))).expect("open a lane's log");
                if let Err(e) = leap_sys::process::dup2(std::os::fd::AsRawFd::as_raw_fd(&log), libc::STDERR_FILENO) {
                    panic!("redirect a lane's log: {}", std::io::Error::from_raw_os_error(e));
                }
                leap_sys::process::set_env_var("LEAP_BUILD_STRIPE", format!("{i}/{}", lanes.count));
                leap_sys::process::set_env_var("LEAP_BUILD_CHECKPOINTS", &lanes.checkpoints);
                leap_sys::process::set_env_var(RECOVERY, std::ffi::OsStr::from_bytes(&work_buf[..work_len]));
                if let Some(klen) = kernel_len {
                    let kname = std::str::from_utf8(&kernel_buf[..klen]).expect("utf8 kernel socket name");
                    leap_sys::process::set_env_var("LEAP_BUILD_KERNEL", kname);
                }
                // `kernel` lives in the zygote's `MADV_DONTFORK` heap: forget without dropping.
                std::mem::forget(kernel);
                leap_sys::process::set_env_var("LEAP_BUILD_MODULE", module.to_string());
                Some(i)
            }
            Forked::Parent(pid, pidfd) => {
                zygote_after_fork_parent();
                drop(done_write);
                running.insert(pid, LaneProcess { lane: i, pidfd, done: Some(done_read) });
                if cur_forks > 0 && cur_forks % 1000 == 0 {
                    log_zygote_memory(cur_forks);
                }
                None
            }
        }
    };
    let try_wait_pid = |pid: libc::pid_t| -> Option<libc::c_int> {
        leap_sys::process::try_wait(pid)
            .unwrap_or_else(|e| panic!("wait for lane {pid}: {}", std::io::Error::from_raw_os_error(e)))
    };
    let reap_leaving = |leaving: &mut rustc_hash::FxHashMap<libc::pid_t, LaneProcess>, idle: &mut std::collections::BTreeSet<usize>| -> bool {
        if leaving.is_empty() { return false; }
        let done_pids: Vec<(libc::pid_t, libc::c_int)> = leaving.keys().filter_map(|&pid| Some((pid, try_wait_pid(pid)?))).collect();
        let any = !done_pids.is_empty();
        for (pid, status) in done_pids {
            let process = leaving.remove(&pid).expect("a leaving lane process");
            if !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == NEXT_MODULE) {
                eprintln!("lane {}'s process ended after its module with status {status:#x}", process.lane);
            }
            idle.insert(process.lane);
        }
        any
    };
    let mut held_back = false;
    const WATCH_INTERVAL: Duration = Duration::from_secs(5);
    let mut next_sample = std::time::Instant::now();
    let mut next_watch = next_sample + WATCH_INTERVAL;
    let (census, mut installs) = (super::census::file(), 0usize);
    let pub_census_path: Option<PathBuf> = std::env::var_os("LEAP_PUB_CENSUS").map(PathBuf::from);
    let mut pub_census_targets: std::collections::VecDeque<usize> = std::env::var("LEAP_PUB_CENSUS_AT")
        .ok()
        .map(|s| s.split(',').filter_map(|t| t.trim().parse::<usize>().ok()).collect())
        .unwrap_or_else(|| std::collections::VecDeque::from([1000usize, 2000, 2800]));
    let mut pub_census_draining = false;
    if let Some(ref cp) = pub_census_path {
        leap_sys::allocator::pub_census_run(cp, "pre_fork", zygote.installed_count() as u64, lane_forks.get(), &[], true);
    }
    loop {
        // Between processes: take what the ended lanes learned, reap any exiting lanes that finished, and fork a lane
        // for each ready module the memory admits whose imports are installed; then install what the lanes published,
        // pausing immediately whenever an exiting lane is reaped or another finishes.
        leap_sys::write_watch::set_phase(1);
        zygote.drain();
        zygote.poll_restages();
        zygote.emit_progress();
        zygote.absorb();
        reap_leaving(&mut leaving, &mut idle);
        let mut install_paused = false;
        let mut oom_batch: Option<Option<u64>> = None;
        for round in 0..2 {
            if round == 1 {
                leap_sys::write_watch::set_phase(2);
                install_paused = zygote.install(&mut || reap_leaving(&mut leaving, &mut idle));
                if let Some(path) = &census {
                    if installs % 1000 == 0 { zygote.census(path, installs); }
                    installs += 1;
                }
                // The modules the user's cache has, the zygote publishes itself: only the modules to build fork a lane.
                while zygote.publish_cached() {
                    zygote.emit_progress();
                    install_paused |= zygote.install(&mut || reap_leaving(&mut leaving, &mut idle));
                }
                reap_leaving(&mut leaving, &mut idle);
            }
            leap_sys::write_watch::set_phase(3);
            if let Some(ref cp) = pub_census_path {
                if !pub_census_draining
                    && let Some(&target) = pub_census_targets.front()
                    && zygote.installed_count() >= target
                    && !running.is_empty()
                {
                    let pids: Vec<i32> = running.keys().chain(leaving.keys()).copied().collect();
                    leap_sys::allocator::pub_census_run(cp, "active_lanes", zygote.installed_count() as u64, lane_forks.get(), &pids, false);
                    pub_census_draining = true;
                }
            }
            while !pub_census_draining && let Some(&i) = idle.first() {
                if !super::checkpoint::admits_another(running.len() + module_threads.len()) {
                    if !held_back { eprintln!("the build holds lanes back: memory is short"); }
                    held_back = true;
                    break;
                }
                held_back = false;
                if !zygote.claim(i) { break; }
                idle.remove(&i);
                let oom = *oom_batch.get_or_insert_with(oom_kills);
                let kernel = zygote.fork_kernel(i);
                let cur_len = crate::elab::lean_meta::externs_reached_len();
                let externs_stale = lane_externs_len[i] != cur_len;
                lane_externs_len[i] = cur_len;
                let save_learning = zygote.remaining_unpublished() > 1;
                zygote.freeze_for_fork();
                if let Some(threads) = &threads {
                    if lane_dirty[i] || !works[i].join("skips.json").exists() {
                        fs::write(works[i].join("skips.json"), serde_json::to_vec(&failures[i]).expect("serialize skips")).expect("write a lane's skips");
                        lane_dirty[i] = false;
                    }
                    watch[i] = Watch { oom_before: oom, kernel: kernel.as_ref().map(|k| k.1), ..Watch::default() };
                    let sealed = {
                        let (cx, held) = zygote.sealed_state();
                        super::threads::capture(threads.publisher, cx, held)
                    };
                    seal_zygote_for_fork();
                    let dispatch = super::threads::Dispatch {
                        lane: i,
                        lanes: lanes.count,
                        module: zygote.module_of(i),
                        kernel: kernel.map(|k| k.0),
                        work: works[i].clone(),
                        out: lanes.root.join(i.to_string()),
                        checkpoints: lanes.checkpoints.clone(),
                        save_learning,
                        sealed_pub_end: leap_sys::allocator::pub_sealed(),
                        sealed: threads.publisher.dispatch(sealed),
                    };
                    module_threads.push(super::threads::spawn(scope.expect("the module threads' scope"), dispatch, threads.shared));
                    let cur_dispatches = lane_forks.get() + 1;
                    lane_forks.set(cur_dispatches);
                    if cur_dispatches % 1000 == 0 {
                        log_zygote_memory(cur_dispatches);
                    }
                    zygote.clear_kernel_lane_extra();
                    continue;
                }
                if let Some(i) = fork(i, zygote.module_of(i), kernel, &failures[i], &mut lane_dirty[i], externs_stale, oom, &mut running, &mut watch[i]) {
                    // The lane keeps the supervisor's state as it inherited it: a drop would free into pages it shares.
                    std::mem::forget((recorder, works, failures, running, leaving, watch, codes, idle, lane_dirty, lane_externs_len, census, pub_census_path, pub_census_targets, zygote_watch_log));
                    return Fork::Lane(i, save_learning);
                }
                zygote.clear_kernel_lane_extra();
            }
        }
        if install_paused && !idle.is_empty() && !held_back {
            continue;
        }
        // Every lane between processes with none ready, or ended for good: what is left unpublished, no lane can build.
        // The processes that said they are done are reaped first.
        if running.is_empty() && leaving.is_empty() && module_threads.is_empty() {
            if pub_census_draining {
                if zygote.has_restage_in_flight() {
                    // Wait for in-flight restage helper before running the drained census.
                } else {
                    if let Some(ref cp) = pub_census_path {
                        leap_sys::allocator::pub_census_run(cp, "post_drain", zygote.installed_count() as u64, lane_forks.get(), &[], true);
                    }
                    pub_census_targets.pop_front();
                    pub_census_draining = false;
                    continue;
                }
            } else {
                if threads.is_some() {
                    leap_sys::allocator::drain_module_arena_pool();
                    leap_sys::mmap::drain_map_allocation_pool();
                    leap_sys::mmap::drain_shared_file_slices();
                    leap_sys::mmap::drain_retired_restage_mmaps();
                    crate::env::drain_shared_const_layouts();
                    lean_rt::drain_stack_pools();
                    lean_rt::region::drain_shared_regions();
                    leap_sys::allocator::pub_drain_reclaimable();
                }
                if let Some(ref cp) = pub_census_path {
                    leap_sys::allocator::pub_census_run(cp, "end", zygote.installed_count() as u64, lane_forks.get(), &[], true);
                }
                if lane_forks.get() > 0 {
                    log_zygote_memory(lane_forks.get());
                }
                if leap_sys::write_watch::mode().watch_zygote() {
                    leap_sys::write_watch::finish_and_append_jsonl(&zygote_watch_log, "zygote", "zygote", "normal");
                }
                zygote.emit_progress();
                assert!(idle.is_empty() || zygote.done(), "no lane running and no module ready while some are unpublished");
                for i in idle { codes[i].get_or_insert(0); }
                zygote.report_restores();
                if let Some(recorder) = &recorder { recorder.save(None); }
                return Fork::Parent(codes.into_iter().flatten().find(|&c| c != 0).unwrap_or(0));
            }
        }
        let now = std::time::Instant::now();
        if let Some(recorder) = &mut recorder && now >= next_sample {
            next_sample = now + super::memory::SAMPLE_INTERVAL;
            recorder.sample(main);
        }
        if now >= next_watch {
            next_watch = now + WATCH_INTERVAL;
            // A lane that computes past the limit between two module boundaries is stopped and replays without the
            // module it was in.
            for (&pid, process) in &running {
                let i = process.lane;
                let active = fs::read(works[i].join("active.json")).ok().and_then(|bytes| serde_json::from_slice::<Position>(&bytes).ok());
                let w = &mut watch[i];
                let cpu = tree_cpu(pid as u32) + w.kernel_cpu();
                if active != w.position || cpu < w.since {
                    // A process of the tree or a checking thread of the session that exits takes its time out of the sum.
                    w.position = active;
                    w.since = cpu;
                } else if !w.stopped && cpu - w.since >= MODULE_CPU_LIMIT {
                    let _ = leap_sys::process::kill(pid, false);
                    w.kill_kernel();
                    w.stopped = true;
                }
            }
        }
        // Wait for a lane to publish or end, or for the next sample/watchdog tick, whichever comes first.
        use std::os::fd::AsRawFd;
        let dones: Vec<libc::pid_t> = running.iter().filter(|(_, p)| p.done.is_some()).map(|(&pid, _)| pid).collect();
        let mut fds: Vec<libc::pollfd> = std::iter::once(zygote.watch())
            .chain(dones.iter().map(|pid| running[pid].done.as_ref().expect("a done pipe").as_raw_fd()))
            .chain(running.values().chain(leaving.values()).map(|p| p.pidfd.as_raw_fd()))
            .chain(zygote.restage_pidfds().into_iter().flatten())
            .chain(module_threads.iter().map(|t| t.done.as_raw_fd()))
            .map(|fd| libc::pollfd { fd, events: libc::POLLIN, revents: 0 }).collect();
        let threads_at = fds.len() - module_threads.len();
        let next_wake = match (recorder.is_some(), held_back) {
            (true, _) => next_sample.min(next_watch),
            (false, true) => (now + super::memory::SAMPLE_INTERVAL).min(next_watch),
            (false, false) => next_watch,
        };
        let timeout = next_wake.saturating_duration_since(std::time::Instant::now()).as_millis() as libc::c_int;
        if let Err(err) = leap_sys::process::poll_fds(&mut fds, timeout) {
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "wait for the lanes: {err}");
        }
        // A lane done with its module: the zygote takes what it learned and ends its kernel session now, and the lane
        // forks again once its process is reaped, so that an exiting process's memory never adds to a new one's. A pipe
        // that ends without its byte is a process that ended otherwise, which its exit status tells.
        for (k, &pid) in dones.iter().enumerate() {
            if fds[1 + k].revents == 0 { continue; }
            let mut byte = [0u8];
            let mut process = running.remove(&pid).expect("a lane process");
            let n = std::io::Read::read(&mut process.done.take().expect("a done pipe"), &mut byte).unwrap_or(0);
            if n == 1 {
                let i = process.lane;
                zygote.lane_ended(i);
                zygote.lane_free(i);
                // Its kernel session's memory goes with it, before another process takes the lane.
                std::mem::take(&mut watch[i]).kill_kernel();
                leaving.insert(pid, process);
            } else {
                running.insert(pid, process);
            }
        }
        // A module thread done with its module: the publisher takes what it published, joins it, and recycles its arena.
        let mut k = 0;
        for slot in threads_at..fds.len() {
            if fds[slot].revents == 0 { k += 1; continue; }
            let thread = module_threads.remove(k);
            let join_res = thread.handle.join();
            drop(thread.done);
            leap_sys::allocator::ModuleArena::recycle(thread.arena);
            let i = thread.lane;
            zygote.lane_ended(i);
            let oom_before = watch[i].oom_before;
            std::mem::take(&mut watch[i]).kill_kernel();
            match join_res {
                Ok(leap_sys::allocator::ModuleOutcome::Ok(())) => {
                    zygote.lane_free(i);
                    idle.insert(i);
                }
                Ok(leap_sys::allocator::ModuleOutcome::Exit(code)) => {
                    zygote.lane_free(i);
                    if code != 0 {
                        let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), i, lanes.count);
                        abandon_lane(&stripe, &lanes.names, &works[i].join("active.json"), code);
                    }
                    codes[i] = Some(code);
                }
                Ok(leap_sys::allocator::ModuleOutcome::Panic(msg)) => {
                    let panic_file = works[i].join("panic.txt");
                    let _ = fs::write(&panic_file, &msg);
                    lane_dirty[i] = true;
                    let result = leap_sys::process::wait_status(101 << 8);
                    let replay = replay_after(result, false, oom_before, &panic_file, &works[i].join("active.json"),
                        &mut failures[i], &lanes.root.join(i.to_string())).expect("supervise a lane");
                    match replay {
                        Some(NEXT_MODULE) => { zygote.lane_free(i); idle.insert(i); }
                        Some(code) => {
                            zygote.lane_free(i);
                            if code != 0 {
                                let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), i, lanes.count);
                                abandon_lane(&stripe, &lanes.names, &works[i].join("active.json"), code);
                            }
                            codes[i] = Some(code);
                        }
                        None => {
                            let oom = oom_kills();
                            let kernel = zygote.fork_kernel(i);
                            let save_learning = zygote.remaining_unpublished() > 1;
                            zygote.freeze_for_fork();
                            fs::write(works[i].join("skips.json"), serde_json::to_vec(&failures[i]).expect("serialize skips")).expect("write a lane's skips");
                            lane_dirty[i] = false;
                            watch[i] = Watch { oom_before: oom, kernel: kernel.as_ref().map(|k| k.1), ..Watch::default() };
                            let threads_ctx = threads.as_ref().expect("threads mode active");
                            let sealed = {
                                let (cx, held) = zygote.sealed_state();
                                super::threads::capture(threads_ctx.publisher, cx, held)
                            };
                            seal_zygote_for_fork();
                            let dispatch = super::threads::Dispatch {
                                lane: i,
                                lanes: lanes.count,
                                module: zygote.module_of(i),
                                kernel: kernel.map(|k| k.0),
                                work: works[i].clone(),
                                out: lanes.root.join(i.to_string()),
                                checkpoints: lanes.checkpoints.clone(),
                                save_learning,
                                sealed_pub_end: leap_sys::allocator::pub_sealed(),
                                sealed: threads_ctx.publisher.dispatch(sealed),
                            };
                            module_threads.push(super::threads::spawn(scope.expect("the module threads' scope"), dispatch, threads_ctx.shared));
                            let cur_dispatches = lane_forks.get() + 1;
                            lane_forks.set(cur_dispatches);
                            zygote.clear_kernel_lane_extra();
                        }
                    }
                }
                Err(panic) => std::panic::resume_unwind(panic),
            }
        }
        // Each lane by its pid: the zygote's other children (kernel workers it replaced) are their owner's to reap.
        let ended: Vec<(libc::pid_t, libc::c_int)> = running.keys().chain(leaving.keys())
            .filter_map(|&pid| Some((pid, try_wait_pid(pid)?))).collect();
        for (pid, status) in ended {
            if let Some(process) = leaving.remove(&pid) {
                if !(libc::WIFEXITED(status) && libc::WEXITSTATUS(status) == NEXT_MODULE) {
                    eprintln!("lane {}'s process ended after its module with status {status:#x}", process.lane);
                }
                idle.insert(process.lane);
                continue;
            }
            let i = running.remove(&pid).expect("a lane process").lane;
            lane_dirty[i] = true;
            zygote.lane_ended(i);
            watch[i].kill_kernel();
            let result = leap_sys::process::wait_status(status);
            let replay = replay_after(result, watch[i].stopped, watch[i].oom_before, &works[i].join("panic.txt"), &works[i].join("active.json"),
                &mut failures[i], &lanes.root.join(i.to_string())).expect("supervise a lane");
            match replay {
                Some(NEXT_MODULE) => { zygote.lane_free(i); idle.insert(i); }
                Some(code) => {
                    zygote.lane_free(i);
                    if code != 0 {
                        let stripe = super::checkpoint::Stripe::lane(lanes.checkpoints.clone(), i, lanes.count);
                        abandon_lane(&stripe, &lanes.names, &works[i].join("active.json"), code);
                    }
                    codes[i] = Some(code);
                }
                // The lane replays the module it claimed, without what it faulted in.
                None => {
                    let oom = oom_kills();
                    let cur_len = crate::elab::lean_meta::externs_reached_len();
                    let externs_stale = lane_externs_len[i] != cur_len;
                    lane_externs_len[i] = cur_len;
                    let kernel = zygote.fork_kernel(i);
                    let save_learning = zygote.remaining_unpublished() > 1;
                    zygote.freeze_for_fork();
                    if let Some(i) = fork(i, zygote.module_of(i), kernel, &failures[i], &mut lane_dirty[i], externs_stale, oom, &mut running, &mut watch[i]) {
                        // The lane keeps the supervisor's state as it inherited it: a drop would free into pages it shares.
                        std::mem::forget((recorder, works, failures, running, leaving, watch, codes, idle, lane_dirty, lane_externs_len, census, zygote_watch_log));
                        return Fork::Lane(i, save_learning);
                    }
                    zygote.clear_kernel_lane_extra();
                }
            }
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
        let recovery = Self::at(dir);
        let panic_file = recovery.dir.as_ref().expect("a recovery directory").join("panic.txt");
        let report = std::panic::take_hook();
        std::panic::set_hook(Box::new(move |info| {
            let _ = fs::write(&panic_file, info.to_string());
            report(info);
        }));
        recovery
    }

    /// The recovery state of a lane whose work directory is `dir`: its position there, and the failures to skip.
    pub fn at(dir: PathBuf) -> Self {
        let failures = serde_json::from_slice(&fs::read(dir.join("skips.json")).expect("read build recovery plan"))
            .expect("parse build recovery plan");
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
    /// The memory a lane needs: the largest of the three projects' full builds at 8 lanes, CompStark's, peaks at 9.5 GiB
    /// of Pss with a process per module, 1.2 GiB a lane, and its heaviest module's working set is 2.3 GiB more.
    const LANE_MEMORY: u64 = 1536 << 20;

    /// How many lanes build and how many modules: `LEAP_BUILD_LANES` lanes when set, otherwise as many as the cores, the
    /// available memory and the modules to build allow, up to [`MAX_LANES`].
    pub(super) fn plan(layout: &super::super::layout::Layout, targets: &super::super::Targets<'_>) -> (usize, usize) {
        let modules = layout.closure(&targets.only).into_iter().filter(|&taken| taken).count();
        if let Some(threads) = super::super::threads::threads_override() {
            return (threads, modules);
        }
        if let Ok(lanes) = std::env::var("LEAP_BUILD_LANES") {
            return (lanes.parse().expect("LEAP_BUILD_LANES: a number of lanes"), modules);
        }
        let cores = std::thread::available_parallelism().map_or(1, |n| n.get());
        let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
        let available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
            .expect("MemAvailable") * 1024;
        (MAX_LANES.min(cores).min((available / LANE_MEMORY) as usize).min(modules).max(1), modules)
    }

    /// Returns the build's exit code.
    pub(super) fn run(
        inputs: super::super::Inputs,
        targets: super::super::Targets<'_>,
        set: super::super::deps::DependencySet,
        layout: super::super::layout::Layout,
        out: &Path,
        lanes: usize,
    ) -> i32 {
        let root = out.join("lanes");
        if root.exists() { fs::remove_dir_all(&root).expect("discard earlier lanes"); }
        fs::create_dir_all(&root).expect("create the lanes' directory");
        let checkpoints = match std::env::var_os("LEAP_BUILD_CHECKPOINTS") {
            // A dependency run's store, which it resumes from: its published modules and their artifacts stay, the
            // claims and retirements of the lanes that left it go.
            Some(dir) => {
                let dir = std::path::PathBuf::from(dir);
                fs::create_dir_all(dir.join("artifacts")).expect("create the checkpoints' artifact store");
                for e in fs::read_dir(&dir).expect("the checkpoint store").flatten() {
                    let name = e.file_name();
                    let name = name.to_string_lossy();
                    if name.starts_with("claim-") || name.starts_with("gone-") {
                        fs::remove_file(e.path()).expect("remove an earlier lane's claim");
                    }
                }
                // What an earlier build's lanes learned names objects at addresses of that build's processes: this
                // build's zygote takes only what its own lanes learn.
                match fs::remove_dir_all(dir.join("learned")) {
                    Err(e) if e.kind() != std::io::ErrorKind::NotFound => panic!("remove an earlier build's learned files: {e}"),
                    _ => {}
                }
                if !out.join("artifacts").exists() {
                    std::os::unix::fs::symlink(dir.join("artifacts"), out.join("artifacts")).expect("link the build's artifact store");
                }
                dir
            }
            None => {
                let checkpoints = root.join("checkpoints");
                fs::create_dir_all(&checkpoints).expect("create lane checkpoints");
                fs::create_dir_all(out.join("artifacts")).expect("create the build's artifact store");
                std::os::unix::fs::symlink("../../artifacts", checkpoints.join("artifacts")).expect("link the lanes' artifact store");
                checkpoints
            }
        };
        // The lanes elaborate in this process's file-build allocator, set up before any Lean object.
        lean_rt::obj::prepare_file_build_allocator();
        let selected = layout.closure(&targets.only);
        let lane_set = super::Lanes { count: lanes, root: root.clone(), checkpoints, names: layout.names.clone() };
        let code = super::super::driver::build_lanes(&inputs, out, &targets, &lane_set, (set, layout));
        // A startup-only build forks no lane: there are no rows, outputs or traces to collect.
        if targets.startup_only { return code; }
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
        if crate::instr::enabled() { merge_traces(&root, out, lanes); }
        code
    }

    /// The lanes' `trace.jsonl` as one: the shared load the lanes are forked after, first, as `startup`; a lane process's
    /// own setup, the median of theirs, charged to every module as `lane-startup`; each module's units from the lane that
    /// built it, the last it wrote of each (a lane that faulted after writing a module's units writes them again when it
    /// replays), and the zygote's restore of each module it installed (`zygote.jsonl`); and a unit without cost for each
    /// that another waits on and none wrote (a module whose lane ended for good in it).
    fn merge_traces(root: &Path, out: &Path, lanes: usize) {
        use serde_json::Value;
        let mut startups: Vec<(u64, u64)> = Vec::new();
        let mut units = Vec::new();
        for i in 0..lanes {
            let Ok(text) = fs::read_to_string(root.join(i.to_string()).join("trace.jsonl")) else { continue };
            for line in text.lines() {
                let unit: Value = serde_json::from_str(line).expect("lane trace unit");
                match unit["stage"].as_str() {
                    Some("startup") => startups.push((unit["instructions"].as_u64().expect("startup instructions"),
                        unit["cycles"].as_u64().expect("startup cycles"))),
                    _ => units.push(unit),
                }
            }
        }
        for line in fs::read_to_string(root.join("zygote.jsonl")).expect("the zygote's trace").lines() {
            units.push(serde_json::from_str(line).expect("zygote trace unit"));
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
        startups.sort_unstable();
        let startup = startups.get(startups.len() / 2).map(|&(instructions, cycles)| serde_json::json!({"unit": "lane-startup",
            "module": null, "stage": "startup", "instructions": instructions, "cycles": cycles, "after": [], "resource": null,
            "perModule": true}));
        for unit in startup.into_iter().chain(units) { text += &format!("{unit}\n"); }
        fs::write(out.join("trace.jsonl"), text).expect("write trace.jsonl");
    }
}
