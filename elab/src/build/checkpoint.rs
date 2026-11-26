//! Immutable module results shared by the workers of a dependency build: each published module's status row, which
//! names a built module's artifact in the store `artifacts/`.
use super::module_data::ModuleData;
use super::driver::Cx;
use super::layout::Layout;
use crate::artifact::{Artifact, Section};
use crate::modules::Exported;
use crate::parse::state::Module;
use rustc_hash::FxHashMap;
use serde_json::Value;
use std::{fs, path::{Path, PathBuf}, time::Duration};

pub(super) struct Stripe {
    dir: PathBuf,
    index: usize,
    count: usize,
    /// Restored modules and the instructions their ingest, kernel check and metadata took.
    restores: std::cell::Cell<[u64; 4]>,
}

impl Stripe {
    pub(super) fn from_env() -> Option<Self> {
        let text = std::env::var("LEAP_BUILD_STRIPE").ok()?;
        let (index, count) = text.split_once('/').expect("stripe INDEX/COUNT");
        let index = index.parse().expect("stripe index");
        let count = count.parse().expect("stripe count");
        assert!(index < count, "stripe index must be below count");
        let dir = std::env::var_os("LEAP_BUILD_CHECKPOINTS").expect("shared module checkpoint directory").into();
        Some(Self::lane(dir, index, count))
    }

    /// Lane `index` of `count` sharing the checkpoints in `dir`.
    pub(super) fn lane(dir: PathBuf, index: usize, count: usize) -> Self {
        Self { dir, index, count, restores: Default::default() }
    }

    /// The lane's plan: every selected module in build order (the imports it plans views and the meta layer for), and
    /// the scheduler that hands out the modules it builds or restores.
    pub(super) fn plan(&self, layout: &Layout, selected: &[bool], project: &Path) -> (Vec<usize>, Lane) {
        let order: Vec<usize> = (layout.deps..layout.names.len()).filter(|&k| selected[k]).collect();
        (order, Lane::new(self, layout, selected, project))
    }

    fn published(&self, k: usize) -> bool { published(&self.dir, k) }

    /// Claim module `k` for this lane: false when another lane has.
    fn claim(&self, k: usize) -> bool {
        match fs::OpenOptions::new().write(true).create_new(true).open(self.dir.join(format!("claim-{k}"))) {
            Ok(mut f) => { std::io::Write::write_all(&mut f, self.index.to_string().as_bytes()).expect("write module claim"); true }
            Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
            Err(err) => panic!("claim module {k}: {err}"),
        }
    }

    fn claimed_by(&self, k: usize) -> Option<usize> {
        fs::read_to_string(self.dir.join(format!("claim-{k}"))).ok()?.trim().parse().ok()
    }

    /// Whether lane `i` ended for good, or retired: it builds nothing more, and holds no claim.
    fn gone(&self, i: usize) -> bool { self.dir.join(format!("gone-{i}")).exists() }

    /// Mark this lane gone, which wakes the others.
    fn mark_gone(&self) {
        fs::write(self.dir.join(format!("gone-{}", self.index)), "").expect("mark a lane gone");
    }

    /// This lane ended for good, as its supervisor saw: publish `failed`, the status row of the module it ended in
    /// (`(k, row)`), release its other claims, which the other lanes then take, and mark it gone, so that no lane waits
    /// for it.
    pub(super) fn abandon(&self, failed: Option<(usize, Value)>) {
        if let Some((k, row)) = failed && !self.published(k) {
            self.publish(k, &row);
        }
        for entry in fs::read_dir(&self.dir).expect("lane checkpoints").flatten() {
            let Some(k) = entry.file_name().to_str().and_then(|n| n.strip_prefix("claim-")?.parse::<usize>().ok()) else { continue };
            if self.claimed_by(k) == Some(self.index) && !self.published(k) {
                fs::remove_file(entry.path()).expect("release a claim");
            }
        }
        self.mark_gone();
    }

    /// The store of the build's artifacts.
    pub(super) fn artifacts(&self) -> PathBuf {
        self.dir.join("artifacts")
    }

    pub(super) fn load(&self, k: usize, wait: bool) -> Option<Value> {
        loop {
            match fs::read(self.dir.join(k.to_string()).join("status.json")) {
                Ok(bytes) => return Some(serde_json::from_slice(&bytes).expect("checkpoint status")),
                Err(err) if err.kind() == std::io::ErrorKind::NotFound && wait => {
                    std::thread::sleep(Duration::from_millis(50));
                }
                Err(err) if err.kind() == std::io::ErrorKind::NotFound => return None,
                Err(err) => panic!("read module checkpoint: {err}"),
            }
        }
    }

    /// Import module `k`, `module`, from the artifact its status row `row` names.
    pub(super) fn restore(&self, cx: &mut Cx, k: usize, module: &str, row: &Value) -> bool {
        let hash = crate::artifact::of_hex(row["artifact"].as_str().expect("a built module's artifact")).expect("an artifact hash");
        let artifact = Artifact::open(&cx.artifacts.dir, &hash).unwrap_or_else(|e| panic!("{module}: {e}"));
        if artifact.header != cx.artifacts.header(k, artifact.header.origin) { return false; }
        let section = |s| artifact.section(s).unwrap_or_else(|e| panic!("{module}: {e}"));
        let output: ModuleData = serde_json::from_slice(section(Section::Module)).expect("module data");
        if output.visibility["unknown"].as_array().is_some_and(|names| !names.is_empty()) {
            return false;
        }
        let t0 = crate::instr::count_with_workers();
        super::driver::enter_module(cx, module);
        crate::elab::lean_meta::install_module_entries(&mut cx.e, module, &artifact, false).expect("read module entries");
        let meta = &mut cx.e.m;
        let index = meta.modules.as_ref().expect("the build's modules").current.expect("the module entered");
        let st = std::mem::replace(&mut meta.st, crate::env::Store::empty());
        let (st, consts, wf, structural) = crate::ingest::read_module_rec(st, index, section(Section::Constants), FxHashMap::default());
        meta.st = st;
        for (n, mut w) in wf {
            w.ty = meta.st.persist(w.ty).expect("persist well-founded type");
            w.value = meta.st.persist(w.value).expect("persist well-founded value");
            meta.env.wf.insert(n, w);
        }
        for (n, mut s) in structural {
            s.ty = meta.st.persist(s.ty).expect("persist structural type");
            s.value = meta.st.persist(s.value).expect("persist structural value");
            meta.env.structural.insert(n, s);
        }
        let mut forms = FxHashMap::default();
        for (key, form) in [("absent", Exported::Absent), ("axioms", Exported::Axiom)] {
            for n in output.visibility[key].as_array().into_iter().flatten() {
                forms.insert(crate::info::name(&mut meta.st.names, n), form);
            }
        }
        let first = meta.env.len();
        for c in consts {
            let form = forms.get(&c.name).copied().unwrap_or(Exported::AsIs);
            if !meta.adopt_const(&c, form) {
                meta.add_const(c, form);
            }
        }
        let t1 = crate::instr::count_with_workers();
        // The kernel installs the module from its section, as the lane that built it committed it.
        let (offset, len, kernel_hash) = artifact.place(Section::Kernel).unwrap_or_else(|e| panic!("{module}: {e}"));
        let at = crate::kernel::worker::SectionAt { path: artifact.path.clone(), offset: offset as u64, len: len as u64, hash: kernel_hash };
        meta.kernel.as_mut().expect("checkpoint imports use the kernel").import_section(cx.artifacts.native(k), at)
            .unwrap_or_else(|e| panic!("{module}: installing its kernel section: {e}"));
        cx.artifacts.set_kernel(k, kernel_hash);
        let meta = &mut cx.e.m;
        meta.kernel_pending.clear();
        let t2 = crate::instr::count_with_workers();
        cx.e.restore_recursion(&output.recursion);
        let meta = &mut cx.e.m;
        for line in std::str::from_utf8(section(Section::Records)).expect("UTF-8 records").lines() {
            let record = crate::record::Record::from_json(&mut meta.st.names, &crate::json::J::parse(line)).expect("checkpoint record");
            meta.add_held_entry(&record);
        }
        crate::elab::lean_meta::drop_records(module);
        meta.entries_changed();
        let entries = output.parser.as_array().expect("parser entries").iter()
            .map(|entry| crate::parse::state::entry_of(&mut meta.st.names, entry).expect("parser entry")).collect();
        cx.export.add(module.into(), Module { imports: output.imports, entries });
        cx.renamed.insert(index, output.renames.iter().map(|(stock, ours)| {
            (crate::info::name(&mut meta.st.names, stock), crate::info::name(&mut meta.st.names, ours))
        }).collect());
        cx.artifacts.set(k, hash, artifact.header.origin);
        let [n, ingest, kernel, rest] = self.restores.get();
        self.restores.set([n + 1, ingest + (t1 - t0), kernel + (t2 - t1), rest + (crate::instr::count_with_workers() - t2)]);
        true
    }

    pub(super) fn report_restores(&self) {
        let [n, ingest, kernel, rest] = self.restores.get();
        let [ingest, kernel, rest] = [ingest, kernel, rest].map(|x| x as f64 / 1e9);
        eprintln!("restored {n} modules: ingest {ingest:.3} G, kernel {kernel:.3} G, metadata {rest:.3} G instructions");
    }

    /// Publish module `k`'s status row, which names its artifact when it is built.
    pub(super) fn publish(&self, k: usize, row: &Value) { publish(&self.dir, k, row) }

    pub(super) fn index(&self) -> usize { self.index }
}

fn published(dir: &Path, k: usize) -> bool { dir.join(k.to_string()).join("status.json").is_file() }

/// Publish module `k`'s status row in the checkpoints `dir`.
fn publish(dir: &Path, k: usize, row: &Value) {
    let staging = dir.join(format!(".{k}"));
    if staging.exists() { fs::remove_dir_all(&staging).expect("discard an incomplete checkpoint"); }
    fs::create_dir(&staging).expect("stage module checkpoint");
    fs::write(staging.join("status.json"), format!("{row}\n")).expect("write checkpoint status");
    fs::rename(staging, dir.join(k.to_string())).expect("publish module checkpoint");
}

/// Once every lane of a build ended: publish `row(name)` for each selected module (by build index) that no lane
/// published, so that the build has a status row for every module.
pub(super) fn publish_unbuilt(dir: &Path, names: &[String], selected: &[bool], row: impl Fn(&str) -> Value) {
    for (k, name) in names.iter().enumerate() {
        if selected[k] && !published(dir, k) { publish(dir, k, &row(name)); }
    }
}

/// The memory a lane needs to start a module (see [`admits`]): a build near its memory limit holds lanes back rather than
/// have the kernel kill one.
const ADMISSION_MARGIN: u64 = 1 << 30;
/// How often a lane held back for memory looks again.
const ADMISSION_POLL: Duration = Duration::from_millis(250);
/// How long a lane other than lane 0 stays held back, with at most one other lane building, before it retires and gives
/// its memory back: memory that stays short without the modules of several lanes in flight is the lanes' retained
/// memory, and the build goes on in fewer lanes.
const RETIRE_AFTER: Duration = Duration::from_secs(30);

/// What a lane does about the next module it could start, by the build's memory.
enum Admission { Start, Wait, Retire }

/// The memory the build can still take: the system's available memory, within the limit of each cgroup it runs in (its
/// headroom there counts the inactive file pages, which the kernel reclaims first).
fn available_memory() -> u64 {
    let meminfo = fs::read_to_string("/proc/meminfo").expect("read /proc/meminfo");
    let mut available = meminfo.lines().find_map(|l| l.strip_prefix("MemAvailable:")?.split_whitespace().next()?.parse::<u64>().ok())
        .expect("MemAvailable") * 1024;
    let cgroup = fs::read_to_string("/proc/self/cgroup").expect("read /proc/self/cgroup");
    let mut dir = Path::new("/sys/fs/cgroup").join(cgroup.trim().split_once("::").expect("a cgroup v2 path").1.trim_start_matches('/'));
    loop {
        let read = |f: &str| fs::read_to_string(dir.join(f)).ok();
        if let (Some(max), Some(current), Some(stat)) = (read("memory.max"), read("memory.current"), read("memory.stat"))
            && let (Ok(max), Ok(current)) = (max.trim().parse::<u64>(), current.trim().parse::<u64>())
        {
            let inactive_file = stat.lines().find_map(|l| l.strip_prefix("inactive_file ")?.parse::<u64>().ok()).unwrap_or(0);
            available = available.min((max + inactive_file).saturating_sub(current));
        }
        if !dir.pop() || dir == Path::new("/sys/fs") { return available; }
    }
}

/// Whether lane `index` starts a module, with `available` memory, the lanes `gone` and the other lanes `building` one:
/// with [`ADMISSION_MARGIN`] available; with less, only the first lane not gone and only while no other lane builds,
/// so that the build goes on one module at a time whatever its memory. A lane holds no unpublished claim while it
/// waits, and the first lane not gone always runs (its supervisor forks it again after a crash, and marks it gone when
/// it ends for good, which makes the next lane the first).
fn admits(index: usize, available: u64, gone: &[bool], building: &std::collections::BTreeSet<usize>) -> bool {
    available >= ADMISSION_MARGIN || building.is_empty() && (0..gone.len()).find(|&i| !gone[i]) == Some(index)
}

/// One lane's share of a build with others: it claims the ready module with the longest remaining import path, then
/// restores the imports it lacks from their checkpoints and builds it. Lanes share nothing but the checkpoint directory.
pub(super) struct Lane {
    selected: Vec<bool>,
    /// Each module's source size plus its heaviest chain of importers'.
    priority: Vec<u64>,
    /// The modules this lane builds.
    pub(super) owned: Vec<bool>,
    /// The modules this lane holds or has queued, built or restored.
    local: Vec<bool>,
    queue: std::collections::VecDeque<usize>,
    deps: usize,
    imports: Vec<Vec<usize>>,
    /// Modules known published or claimed: both only ever become true.
    published: Vec<bool>,
    claimed: Vec<bool>,
    /// Wakes the lane when another lane claims or publishes a module.
    watch: Watch,
    /// The lanes known gone: those only ever become gone.
    gone: Vec<bool>,
    /// Whether the lane is held back for memory, which it reported.
    held: bool,
    /// Since when it is held back with at most one other lane building.
    starved: Option<std::time::Instant>,
}

/// An inotify watch on the checkpoint directory for created claims and published modules.
#[cfg(target_os = "linux")]
struct Watch(std::os::fd::OwnedFd);

#[cfg(target_os = "macos")]
struct Watch;

#[cfg(target_os = "macos")]
impl Watch {
    fn new(_: &Path) -> Self { Self }
    fn drain(&self) {}
    fn wait(&self, timeout: Option<Duration>) {
        std::thread::sleep(timeout.unwrap_or(ADMISSION_POLL).min(ADMISSION_POLL));
    }
}

#[cfg(target_os = "linux")]
impl Watch {
    fn new(dir: &Path) -> Self {
        use std::os::{fd::FromRawFd, unix::ffi::OsStrExt};
        let fd = unsafe { libc::inotify_init1(libc::IN_NONBLOCK | libc::IN_CLOEXEC) };
        assert!(fd >= 0, "inotify_init1: {}", std::io::Error::last_os_error());
        let fd = unsafe { std::os::fd::OwnedFd::from_raw_fd(fd) };
        let path = std::ffi::CString::new(dir.as_os_str().as_bytes()).expect("checkpoint directory path");
        let wd = unsafe { libc::inotify_add_watch(std::os::fd::AsRawFd::as_raw_fd(&fd), path.as_ptr(), libc::IN_CREATE | libc::IN_MOVED_TO) };
        assert!(wd >= 0, "watch {}: {}", dir.display(), std::io::Error::last_os_error());
        Watch(fd)
    }

    /// Discard the events so far: the scan that follows sees their effects.
    fn drain(&self) {
        let mut buf = [0u8; 4096];
        while unsafe { libc::read(std::os::fd::AsRawFd::as_raw_fd(&self.0), buf.as_mut_ptr().cast(), buf.len()) } > 0 {}
    }

    /// Block until an event arrives after the last drain, or `timeout` passes.
    fn wait(&self, timeout: Option<Duration>) {
        let mut pfd = libc::pollfd { fd: std::os::fd::AsRawFd::as_raw_fd(&self.0), events: libc::POLLIN, revents: 0 };
        let timeout = timeout.map_or(-1, |t| t.as_millis() as libc::c_int);
        while unsafe { libc::poll(&mut pfd, 1, timeout) } < 0 {
            let err = std::io::Error::last_os_error();
            assert_eq!(err.kind(), std::io::ErrorKind::Interrupted, "poll checkpoint watch: {err}");
        }
    }
}

impl Lane {
    fn new(stripe: &Stripe, layout: &Layout, selected: &[bool], project: &Path) -> Self {
        let n = layout.names.len();
        let imports: Vec<Vec<usize>> = layout.imports.iter().map(|is| is.iter().map(|&(j, _)| j).filter(|&j| j >= layout.deps).collect()).collect();
        let mut importers = vec![Vec::new(); n];
        for k in layout.deps..n {
            if selected[k] { for &j in &imports[k] { importers[j].push(k); } }
        }
        let mut priority = vec![0u64; n];
        for k in (layout.deps..n).rev() {
            if !selected[k] { continue; }
            let source = project.join(layout.names[k].replace('.', "/")).with_extension("lean");
            let weight = fs::metadata(&source).map_or(1, |m| m.len().max(1));
            priority[k] = weight + importers[k].iter().map(|&d| priority[d]).max().unwrap_or(0);
        }
        let mut lane = Lane { selected: selected.to_vec(), priority, owned: vec![false; n], local: vec![false; n],
            queue: Default::default(), deps: layout.deps, imports, published: vec![false; n], claimed: vec![false; n],
            watch: Watch::new(&stripe.dir), gone: vec![false; stripe.count], held: false, starved: None };
        // A restarted lane takes back the modules it claimed and has not published.
        for k in layout.deps..n {
            if selected[k] && !stripe.published(k) && stripe.claimed_by(k) == Some(stripe.index) { lane.enqueue(k); }
        }
        lane
    }

    /// Queue `k` to build after the imports this lane does not hold yet, in build order.
    fn enqueue(&mut self, k: usize) {
        let mut need = Vec::new();
        let mut todo = self.imports[k].clone();
        while let Some(j) = todo.pop() {
            if self.local[j] { continue; }
            self.local[j] = true;
            need.push(j);
            todo.extend(self.imports[j].iter().copied());
        }
        need.sort_unstable();
        self.queue.extend(need);
        self.owned[k] = true;
        self.local[k] = true;
        self.queue.push_back(k);
    }

    /// The next module to restore or build, waiting for other lanes' checkpoints; none once every module is published, or
    /// when the lane retires for want of memory.
    pub(super) fn next(&mut self, stripe: &Stripe) -> Option<usize> {
        loop {
            if let Some(k) = self.queue.pop_front() { return Some(k); }
            self.watch.drain();
            // A lane gone releases its claims: what this lane knew claimed may be free again.
            if (0..stripe.count).any(|i| !self.gone[i] && stripe.gone(i)) {
                for i in 0..stripe.count { self.gone[i] = stripe.gone(i); }
                self.claimed.fill(false);
            }
            let mut best: Option<usize> = None;
            let mut unfinished = false;
            for k in self.deps..self.selected.len() {
                if !self.selected[k] || self.local[k] || self.is_published(stripe, k) { continue; }
                unfinished = true;
                if self.is_claimed(stripe, k) || !(0..self.imports[k].len()).all(|i| { let j = self.imports[k][i]; self.is_published(stripe, j) }) { continue; }
                if best.is_none_or(|b| self.priority[k] > self.priority[b]) { best = Some(k); }
            }
            match best {
                Some(k) => match self.admission(stripe) {
                    Admission::Start => if stripe.claim(k) { self.enqueue(k) } else { self.claimed[k] = true },
                    Admission::Wait => self.watch.wait(Some(ADMISSION_POLL)),
                    // A lane holds no unpublished claim here: what it built, the others restore.
                    Admission::Retire => {
                        eprintln!("lane {} retires: the build's memory stayed short for {} s with at most one other lane building",
                            stripe.index, RETIRE_AFTER.as_secs());
                        stripe.mark_gone();
                        return None;
                    }
                },
                None if unfinished => self.watch.wait(None),
                None => return None,
            }
        }
    }

    /// Whether the lane starts a module ([`admits`]), waits, or retires after [`RETIRE_AFTER`] held back with at most
    /// one other lane building, unless it is the first lane not gone, which never retires.
    fn admission(&mut self, stripe: &Stripe) -> Admission {
        let available = available_memory();
        let mut building: std::collections::BTreeSet<usize> = (self.deps..self.selected.len())
            .filter(|&j| self.selected[j] && !self.is_published(stripe, j))
            .filter_map(|j| stripe.claimed_by(j)).collect();
        building.retain(|&i| i != stripe.index && !self.gone[i]);
        if admits(stripe.index, available, &self.gone, &building) {
            self.held = false;
            self.starved = None;
            return Admission::Start;
        }
        if !self.held {
            eprintln!("lane {} holds back: {:.2} GiB of memory available", stripe.index, available as f64 / f64::from(1 << 30));
            self.held = true;
        }
        if building.len() > 1 {
            self.starved = None;
            return Admission::Wait;
        }
        let since = *self.starved.get_or_insert_with(std::time::Instant::now);
        let first = (0..stripe.count).find(|&i| !self.gone[i]);
        if first != Some(stripe.index) && since.elapsed() >= RETIRE_AFTER { Admission::Retire } else { Admission::Wait }
    }

    fn is_published(&mut self, stripe: &Stripe, k: usize) -> bool {
        self.published[k] = self.published[k] || stripe.published(k);
        self.published[k]
    }

    fn is_claimed(&mut self, stripe: &Stripe, k: usize) -> bool {
        self.claimed[k] = self.claimed[k] || stripe.claimed_by(k).is_some();
        self.claimed[k]
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Short of memory, the first lane not gone builds alone: when lane 0 ended for good, lane 1 takes over.
    #[test]
    fn the_first_lane_not_gone_builds_alone_short_of_memory() {
        let none = std::collections::BTreeSet::new();
        let low = ADMISSION_MARGIN - 1;
        assert!(admits(0, low, &[false, false, false], &none));
        assert!(!admits(1, low, &[false, false, false], &none));
        assert!(admits(1, low, &[true, false, false], &none));
        assert!(!admits(2, low, &[true, false, false], &none));
        assert!(!admits(1, low, &[true, false, false], &[2].into()));
        assert!(admits(2, ADMISSION_MARGIN, &[false, false, false], &[0, 1].into()));
    }
}
