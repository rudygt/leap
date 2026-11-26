//! Build artifacts are keyed by the compiler build and immutable input-file identities.
use std::fs::{self, File};
use std::io;
use std::os::fd::AsRawFd;
use std::path::{Path, PathBuf};
use std::time::{Duration, SystemTime};

/// The variable naming a run's own build cache.
const RUN_CACHE: &str = "LEAP_BUILD_CACHE";

/// A shared lease lasts for the entire file build, including accesses after the initial mapping.
pub(crate) struct Lease {
    pub path: PathBuf,
    file: File,
    /// The set's writer lock (`KEY.build`), held from acquisition until the set is published: one process at a time
    /// checks, makes or repairs a set, while sets of other keys are made at the same time.
    writer: Option<File>,
}

fn lock(file: &File, operation: i32) -> std::io::Result<()> {
    loop {
        if unsafe { libc::flock(file.as_raw_fd(), operation) } == 0 { return Ok(()); }
        let error = std::io::Error::last_os_error();
        if error.kind() != std::io::ErrorKind::Interrupted { return Err(error); }
    }
}

fn open_lock(path: &Path) -> std::io::Result<File> {
    File::options().read(true).write(true).create(true).truncate(false).open(path)
}

/// Open and lock the lock file at `path`, which prune may unlink: a lock taken on a file unlinked meanwhile is dropped
/// and taken again on the file now at `path`.
fn lock_path(path: &Path, operation: i32) -> std::io::Result<File> {
    use std::os::unix::fs::MetadataExt;
    loop {
        let file = open_lock(path)?;
        lock(&file, operation)?;
        match std::fs::metadata(path) {
            Ok(now) if now.ino() == file.metadata()?.ino() && now.dev() == file.metadata()?.dev() => return Ok(file),
            Ok(_) => {},
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => {},
            Err(e) => return Err(e),
        }
    }
}

fn process_gone(error: &std::io::Error) -> bool {
    error.kind() == std::io::ErrorKind::NotFound || error.raw_os_error() == Some(libc::ESRCH)
}

/// The cache of the project whose stock export is `source`; a run's own cache, `LEAP_BUILD_CACHE`, for every project
/// when it is set (a test run's, which the run removes).
fn project_cache(source: &Path) -> PathBuf {
    if let Some(run) = std::env::var_os(RUN_CACHE) {
        return PathBuf::from(run);
    }
    let source = std::fs::canonicalize(source).expect("export path");
    let identity = blake3::hash(source.as_os_str().as_encoded_bytes());
    let name = source.parent().and_then(Path::file_name).expect("export directory").to_string_lossy();
    PathBuf::from(std::env::var_os("HOME").expect("home directory"))
        .join("code/leap-scratch/build-cache").join(format!("{name}-{}", &identity.to_hex()[..16]))
}

impl Lease {
    pub fn acquire(source: &Path, key: &str) -> Self {
        Self::in_project(&project_cache(source), key)
    }

    fn in_project(root: &Path, key: &str) -> Self {
        std::fs::create_dir_all(root).expect("create project cache");
        // The set's writer lock first, then the project lock: no process waits for a set while holding the project
        // lock, which covers only opening a lease and pruning (prune unlinks the lease files of the sets it removes).
        let writer = lock_path(&root.join(format!("{key}.build")), libc::LOCK_EX).expect("lock cache set");
        let project = open_lock(&root.join(".lock")).expect("project cache lock");
        lock(&project, libc::LOCK_EX).expect("lock project cache");
        let file = open_lock(&root.join(format!("{key}.lease"))).expect("cache lease");
        lock(&file, libc::LOCK_SH).expect("lease cache");
        file.set_modified(SystemTime::now()).expect("touch cache lease");
        // Reserve space for this set before constructing a potentially large snapshot. A run's own cache keeps every
        // set until the run removes it.
        if !root.join(key).exists() && std::env::var_os(RUN_CACHE).is_none() {
            prune(root, key, SystemTime::now()).expect("prune project cache");
        }
        Self { path: root.join(key), file, writer: Some(writer) }
    }

    /// The set's writer lock serializes its writers. An exclusive entry lease also drains readers
    /// before an incomplete snapshot is replaced.
    pub(super) fn prepare_snapshot(&self, build: impl FnOnce(&Path)) -> io::Result<()> {
        let key = self.path.file_name().unwrap().to_str().unwrap();
        if SnapshotFiles::complete(&self.path, key)? { return Ok(()); }
        lock(&self.file, libc::LOCK_EX)?;
        if self.path.try_exists()? { fs::remove_dir_all(&self.path)?; }
        let staging = staging(&self.path);
        if staging.try_exists()? { fs::remove_dir_all(&staging)?; }
        fs::create_dir(&staging)?;
        let _slot = maker_slot(self.path.parent().unwrap())?;
        build(&staging);
        SnapshotFiles::seal(&staging, key)?;
        fs::rename(&staging, &self.path)?;
        File::open(self.path.parent().unwrap())?.sync_all()?;
        lock(&self.file, libc::LOCK_SH)
    }

    pub fn published(&mut self) {
        self.file.set_modified(SystemTime::now()).expect("touch cache lease");
        // The writer lock covers publication; subsequent runs can share the snapshot while this lease lives.
        self.writer.take();
    }
}

/// Lengths of the immutable payload files. Later parser and visibility caches share
/// this directory and are independent of the snapshot transaction.
#[derive(serde::Serialize, serde::Deserialize)]
struct SnapshotFiles {
    key: String,
    files: std::collections::BTreeMap<String, u64>,
}

impl SnapshotFiles {
    fn seal(dir: &Path, key: &str) -> io::Result<()> {
        let mut files = std::collections::BTreeMap::new();
        for entry in fs::read_dir(dir)? {
            let entry = entry?;
            let file = File::open(entry.path())?;
            file.sync_all()?;
            files.insert(entry.file_name().into_string().expect("snapshot file name"), file.metadata()?.len());
        }
        let manifest = Self { key: key.to_owned(), files };
        let marker = File::create_new(dir.join("snapshot.json"))?;
        serde_json::to_writer(&marker, &manifest)?;
        marker.sync_all()?;
        File::open(dir)?.sync_all()
    }

    fn complete(dir: &Path, key: &str) -> io::Result<bool> {
        let bytes = match fs::read(dir.join("snapshot.json")) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
            result => result?,
        };
        let Ok(manifest) = serde_json::from_slice::<Self>(&bytes) else { return Ok(false); };
        if manifest.key != key || manifest.files.is_empty() { return Ok(false); }
        for (name, len) in manifest.files {
            let metadata = match fs::symlink_metadata(dir.join(name)) {
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
                result => result?,
            };
            if !metadata.is_file() || metadata.len() != len { return Ok(false); }
        }
        Ok(true)
    }
}

/// The memory a set's making takes at its peak: the dependency snapshot's ingest reads the whole export (about 6 GB for
/// CompPoly's dependencies).
const MAKER_MEMORY: u64 = 8 << 30;

/// A slot for making a set (`.make-N`), of one per MAKER_MEMORY of the machine's memory: sets of different keys are made
/// at the same time as far as memory allows, and one at a time on a machine of less than twice that.
fn maker_slot(root: &Path) -> io::Result<File> {
    #[cfg(target_os = "macos")]
    let slots = 1; // One simultaneous dependency snapshot until its Mac footprint has been measured.
    #[cfg(target_os = "linux")]
    let slots = {
        let meminfo = fs::read_to_string("/proc/meminfo")?;
        let total: u64 = meminfo.lines().find_map(|l| l.strip_prefix("MemTotal:"))
            .and_then(|v| v.split_whitespace().next()?.parse().ok()).expect("MemTotal");
        ((total << 10) / MAKER_MEMORY).max(1)
    };
    loop {
        for slot in 0..slots {
            let file = open_lock(&root.join(format!(".make-{slot}")))?;
            if lock(&file, libc::LOCK_EX | libc::LOCK_NB).is_ok() { return Ok(file); }
        }
        std::thread::sleep(Duration::from_millis(500));
    }
}

/// Where a set is made before it is renamed into place: `KEY.tmp`, whose key prune reads back.
fn staging(path: &Path) -> PathBuf {
    let mut name = path.file_name().expect("cache set").to_owned();
    name.push(".tmp");
    path.with_file_name(name)
}

impl Drop for Lease {
    fn drop(&mut self) {
        // Retention is measured from the end of use, including runs longer than the idle timeout.
        let _ = self.file.set_modified(SystemTime::now());
    }
}

/// A proc maps pathname follows five whitespace-delimited fields and may itself contain spaces.
fn mapped_below(mut line: &[u8], prefix: &[u8]) -> bool {
    for _ in 0..5 {
        line = line.trim_ascii_start();
        let end = line.iter().position(u8::is_ascii_whitespace).unwrap_or(line.len());
        line = &line[end..];
    }
    line.trim_ascii_start().strip_prefix(prefix).is_some_and(|suffix| suffix.starts_with(b"/"))
}

/// Mappings and open files also protect consumers that do not acquire a lease.
fn process_holds(path: &Path) -> std::io::Result<bool> {
    use std::os::unix::fs::MetadataExt;
    use std::os::unix::ffi::OsStrExt;
    let prefix = path.as_os_str().as_bytes();
    for entry in std::fs::read_dir("/proc")? {
        let entry = entry?;
        if !entry.file_name().as_bytes().iter().all(u8::is_ascii_digit) { continue; }
        let process = entry.path();
        // The cache belongs to this user's compiler processes; other users' proc entries are not readable.
        match process.metadata() {
            Ok(metadata) if metadata.uid() != unsafe { libc::geteuid() } => continue,
            Ok(_) => {},
            Err(e) if process_gone(&e) => continue,
            Err(e) => return Err(e),
        }
        match std::fs::read(process.join("maps")) {
            Ok(maps) => {
                if maps.split(|b| *b == b'\n').any(|line| mapped_below(line, prefix)) { return Ok(true); }
            }
            Err(e) if process_gone(&e) || e.kind() == std::io::ErrorKind::PermissionDenied => continue,
            // Leases protect compiler runs even when ptrace restrictions hide their proc entries.
            Err(e) => return Err(e),
        }
        let fds = match std::fs::read_dir(process.join("fd")) {
            Ok(fds) => fds,
            Err(e) if process_gone(&e) || e.kind() == std::io::ErrorKind::PermissionDenied => continue,
            Err(e) => return Err(e),
        };
        for fd in fds {
            match std::fs::read_link(fd?.path()) {
                Ok(target) if target.starts_with(path) => return Ok(true),
                Ok(_) => {},
                Err(e) if process_gone(&e) || e.kind() == std::io::ErrorKind::PermissionDenied => {},
                Err(e) => return Err(e),
            }
        }
    }
    Ok(false)
}

/// Keep at most two sets per project, plus any excess held by running processes; idle sets expire after an hour.
fn prune(root: &Path, current: &str, now: SystemTime) -> std::io::Result<()> {
    let mut sets = Vec::new();
    for entry in std::fs::read_dir(root)? {
        let entry = entry?;
        if !entry.file_type()?.is_dir() { continue; }
        let name = entry.file_name().to_string_lossy().into_owned();
        // A key may contain dots (a bootstrap set's names the kernel base file).
        let key = name.strip_suffix(".tmp").unwrap_or(&name);
        if key == current {
            // The caller holds this set's writer lock, so another transaction cannot be writing here.
            if name.ends_with(".tmp") && process_holds(&entry.path()).is_ok_and(|held| !held) {
                std::fs::remove_dir_all(entry.path())?;
            }
            continue;
        }
        let lease_path = root.join(format!("{key}.lease"));
        let lease = open_lock(&lease_path)?;
        let used = lease.metadata()?.modified()?;
        sets.push((used, name, lease_path, lease));
    }
    sets.sort_by(|a, b| b.0.cmp(&a.0));
    let mut idle = Vec::new();
    // Count protected sets first, so an older active set takes precedence over a newer idle set.
    let mut retained: usize = 1;
    for (used, name, lease_path, lease) in sets {
        let path = root.join(&name);
        if lock(&lease, libc::LOCK_EX | libc::LOCK_NB).is_err() {
            retained += 1;
            continue;
        }
        match process_holds(&path) {
            Ok(false) => idle.push((used, name, lease_path, lease)),
            Ok(true) | Err(_) => retained += 1,
        }
    }
    for (used, name, lease_path, _lease) in idle {
        let expired = now.duration_since(used).unwrap_or_default() >= Duration::from_secs(3600);
        if expired || retained >= 2 || name.ends_with(".tmp") {
            std::fs::remove_dir_all(root.join(&name))?;
            // A transaction may share its key with the published set.
            if !name.ends_with(".tmp") {
                std::fs::remove_file(lease_path)?;
                // The set's writer lock goes with it unless a process holds it (or waits for it: lock_path).
                let writer = root.join(format!("{}.build", name));
                if let Ok(file) = open_lock(&writer) && lock(&file, libc::LOCK_EX | libc::LOCK_NB).is_ok() {
                    std::fs::remove_file(&writer)?;
                }
            }
            continue;
        }
        retained += 1;
    }
    Ok(())
}

struct Key(blake3::Hasher);

impl Key {
    fn new(kind: &[u8]) -> Self {
        let mut key = Self(blake3::Hasher::new());
        key.bytes(kind);
        key.bytes(env!("LEAP_BUILD_ID").as_bytes());
        key
    }
    fn bytes(&mut self, bytes: &[u8]) {
        self.0.update(&(bytes.len() as u64).to_le_bytes());
        self.0.update(bytes);
    }
    fn file(&mut self, path: &Path, symlink: bool) {
        if symlink {
            let metadata = std::fs::metadata(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
            self.bytes(&lean_rt::region::file_identity(&metadata));
            return;
        }
        // Regular files are keyed by their content.
        let mut file = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let mut content = blake3::Hasher::new();
        content.update_reader(&mut file).expect("hash build input");
        self.bytes(content.finalize().as_bytes());
    }
    fn finish(self) -> String { self.0.finalize().to_hex().to_string() }
}

pub(super) fn dependencies(dirs: &[&Path]) -> String {
    let mut key = Key::new(b"dependency snapshot");
    for dir in dirs {
        let mut files: Vec<_> = std::fs::read_dir(dir).expect("input directory")
            .map(|entry| {
                let entry = entry.expect("input entry");
                (entry.file_name(), entry.file_type().expect("build input").is_symlink())
            })
            .collect();
        files.sort_unstable_by(|a, b| a.0.cmp(&b.0));
        key.bytes(&(files.len() as u64).to_le_bytes());
        for (name, symlink) in files {
            key.bytes(name.as_encoded_bytes());
            key.file(&dir.join(name), symlink);
        }
    }
    key.finish()
}

/// The snapshot of a dependency set: the set's key, its modules' artifact hashes in build order.
pub(super) fn dependency_set(set: &crate::artifact::Hash) -> String {
    let mut key = Key::new(b"dependency set snapshot");
    key.bytes(set);
    key.finish()
}

/// Parsed stock parser entries and their visible dependency prefixes, before project entries are replaced.
pub(super) fn parser_plan(export: &Path, plan: &[u8]) -> String {
    let mut key = Key::new(b"parser import plan");
    key.bytes(&lean_rt::region::file_identity(&std::fs::metadata(export).expect("parser export")));
    key.bytes(plan);
    key.finish()
}

pub(super) fn parsers(export: &[u8], plan: &[u8], runtime: &[[u8; 32]]) -> String {
    let mut key = Key::new(b"dependency parsers");
    key.bytes(blake3::hash(export).as_bytes());
    key.bytes(plan);
    for fingerprint in runtime { key.bytes(fingerprint); }
    key.finish()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn mapped_paths_preserve_spaces_deleted_files_and_directory_boundaries() {
        let root = b"/cache/project one/set";
        for line in [
            b"1000-2000 r--p 00000000 09:02 123 /cache/project one/set/nodes.bin".as_slice(),
            b"1000-2000  r--p\t00000000 09:02   123    /cache/project one/set/nodes.bin (deleted)".as_slice(),
        ] { assert!(mapped_below(line, root)); }
        for line in [
            b"1000-2000 r--p 00000000 09:02 123 /cache/project one/set2/nodes.bin".as_slice(),
            b"1000-2000 r--p 00000000 09:02 123 /other/cache/project one/set/nodes.bin".as_slice(),
            b"1000-2000 rw-p 00000000 00:00 0 [anon:/cache/project one/set/nodes.bin]".as_slice(),
            b"1000-2000 rw-p 00000000 00:00 0".as_slice(),
        ] { assert!(!mapped_below(line, root)); }
    }

    struct Project(PathBuf);
    impl Project {
        fn new() -> Self {
            static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
            let path = std::env::temp_dir().join(format!("leap-retention-{}-{}", std::process::id(),
                NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
            std::fs::create_dir_all(&path).unwrap();
            Self(path)
        }
        fn set(&self, key: &str, age: u64) {
            std::fs::create_dir(self.0.join(key)).unwrap();
            open_lock(&self.0.join(format!("{}.lease", key.strip_suffix(".tmp").unwrap_or(key)))).unwrap()
                .set_modified(SystemTime::now() - Duration::from_secs(age)).unwrap();
        }
        fn acquire(&self, key: &str) -> Lease {
            let mut lease = Lease::in_project(&self.0, key);
            std::fs::create_dir_all(&lease.path).unwrap();
            lease.published();
            lease
        }
    }
    impl Drop for Project {
        fn drop(&mut self) { std::fs::remove_dir_all(&self.0).unwrap(); }
    }

    #[test]
    fn snapshot_repairs_incomplete_payloads_before_readers_use_them() {
        let project = Project::new();
        let key = "dependency";
        let acquire = || Lease::in_project(&project.0, key);
        let build = |dir: &Path| {
            fs::write(dir.join("env.bin"), b"environment").unwrap();
            fs::write(dir.join("dups.bin"), []).unwrap();
        };
        let prepare = || acquire().prepare_snapshot(build).unwrap();
        let snapshot = project.0.join(key);
        fs::create_dir(&snapshot).unwrap();
        fs::write(snapshot.join("env.bin"), []).unwrap();
        prepare();
        fs::write(snapshot.join("parser.bin"), b"derived").unwrap();
        acquire().prepare_snapshot(|_| panic!("complete snapshot rebuilt")).unwrap();
        for (file, replacement) in [
            ("env.bin", Some(&b""[..])),
            ("env.bin", Some(&b"environ"[..])),
            ("dups.bin", None),
            ("snapshot.json", Some(&b"{"[..])),
            ("snapshot.json", None),
        ] {
            match replacement {
                Some(bytes) => fs::write(snapshot.join(file), bytes).unwrap(),
                None => fs::remove_file(snapshot.join(file)).unwrap(),
            }
            prepare();
            assert_eq!(fs::read(snapshot.join("env.bin")).unwrap(), b"environment");
            assert!(SnapshotFiles::complete(&snapshot, key).unwrap());
        }
    }

    #[test]
    fn snapshot_repair_waits_for_readers_and_shares_the_rebuilt_entry() {
        use std::sync::mpsc;
        let project = Project::new();
        let reader = project.acquire("dependency");
        let root = &project.0;
        std::thread::scope(|threads| {
            let (started, ready) = mpsc::channel();
            let (writing, wrote) = mpsc::channel();
            threads.spawn(move || {
                let mut writer = Lease::in_project(root, "dependency");
                started.send(()).unwrap();
                writer.prepare_snapshot(|dir| {
                    fs::write(dir.join("env.bin"), b"environment").unwrap();
                    writing.send(()).unwrap();
                }).unwrap();
                writer.published();
                let next = Lease::in_project(root, "dependency");
                next.prepare_snapshot(|_| panic!("second reader rebuilt")).unwrap();
            });
            ready.recv().unwrap();
            assert!(wrote.recv_timeout(Duration::from_millis(50)).is_err());
            drop(reader);
            wrote.recv().unwrap();
        });
    }

    #[test]
    fn another_key_is_leased_while_a_set_is_made() {
        use std::sync::mpsc;
        let project = Project::new();
        let root = &project.0;
        let env = |dir: &Path| fs::write(dir.join("env.bin"), b"environment").unwrap();
        std::thread::scope(|threads| {
            let (making, made) = mpsc::channel();
            let (finish, finishing) = mpsc::channel::<()>();
            threads.spawn(move || {
                let mut first = Lease::in_project(root, "first-bootstrap.kernelbase-1");
                first.prepare_snapshot(|dir| {
                    env(dir);
                    making.send(()).unwrap();
                    finishing.recv().unwrap();
                }).unwrap();
                first.published();
            });
            made.recv().unwrap();
            // While the first set is being made, another key is leased (pruning on the way leaves the first set alone);
            // its set is made once a maker slot is free.
            let mut second = Lease::in_project(root, "second");
            assert!(root.join("first-bootstrap.kernelbase-1.tmp").is_dir());
            finish.send(()).unwrap();
            second.prepare_snapshot(env).unwrap();
            second.published();
        });
        assert!(SnapshotFiles::complete(&root.join("first-bootstrap.kernelbase-1"), "first-bootstrap.kernelbase-1").unwrap());
        assert!(SnapshotFiles::complete(&root.join("second"), "second").unwrap());
    }

    #[test]
    fn retention_expires_idle_sets_and_caps_recent_sets() {
        let project = Project::new();
        project.set("expired", 3601);
        project.set("older", 20);
        project.set("newer", 10);
        let current = project.acquire("current");
        assert!(!project.0.join("expired").exists());
        assert!(!project.0.join("older").exists());
        assert!(project.0.join("newer").is_dir());
        assert!(current.path.is_dir());
        drop(current);
        // Hits renew last use, and dropping the lease records when the run actually finished.
        let lease = project.acquire("current");
        lease.file.set_modified(SystemTime::now() - Duration::from_secs(7200)).unwrap();
        drop(lease);
        assert!(project.0.join("current.lease").metadata().unwrap().modified().unwrap().elapsed().unwrap() < Duration::from_secs(5));
    }

    #[test]
    fn cache_hits_renew_without_scanning_other_sets() {
        let project = Project::new();
        project.set("current", 0);
        project.set("expired", 7200);
        let current = project.acquire("current");
        assert!(project.0.join("expired").is_dir());
        drop(current);
        let next = project.acquire("next");
        assert!(!project.0.join("expired").exists());
        drop(next);
    }

    #[test]
    fn retention_protects_active_leases_before_retaining_idle_sets() {
        let project = Project::new();
        let active = project.acquire("active");
        active.file.set_modified(SystemTime::now() - Duration::from_secs(7200)).unwrap();
        project.set("recent", 1);
        let current = project.acquire("current");
        assert!(active.path.is_dir());
        assert!(!project.0.join("recent").exists());
        drop(current);
        drop(active);
    }

    #[test]
    fn retention_protects_open_files_and_mappings_without_leases() {
        let project = Project::new();
        project.set("open", 7200);
        project.set("mapped", 7200);
        let open = File::create(project.0.join("open/data")).unwrap();
        let mapped_path = project.0.join("mapped/data");
        std::fs::write(&mapped_path, b"snapshot").unwrap();
        let file = File::open(&mapped_path).unwrap();
        let map = unsafe { memmap2::Mmap::map(&file).unwrap() };
        drop(file);
        assert!(process_holds(&project.0.join("open")).unwrap());
        assert!(process_holds(&project.0.join("mapped")).unwrap());
        let current = project.acquire("current");
        assert!(project.0.join("open").exists());
        assert!(project.0.join("mapped").exists());
        drop(open);
        drop(map);
        drop(current);
        let current = project.acquire("next");
        assert!(!project.0.join("open").exists());
        assert!(!project.0.join("mapped").exists());
        drop(current);
    }

    #[test]
    fn retention_cleans_abandoned_snapshot_transactions() {
        let project = Project::new();
        project.set("aborted.123.tmp", 0);
        project.set("current.456.tmp", 0);
        let current = project.acquire("current");
        assert!(!project.0.join("aborted.123.tmp").exists());
        assert!(!project.0.join("current.456.tmp").exists());
        drop(current);
    }

    #[test]
    fn input_identity_covers_rewrites_links_parser_plan_and_runtime_images() {
        let dir = std::env::temp_dir().join(format!("leap-cache-{}", std::process::id()));
        std::fs::create_dir_all(dir.join("inputs")).unwrap();
        let source = dir.join("source");
        std::fs::write(&source, b"first").unwrap();
        std::os::unix::fs::symlink(&source, dir.join("inputs/0.bin")).unwrap();
        let plan = dir.join("inputs/modules.txt");
        std::fs::write(&plan, b"Dependency\n").unwrap();
        let dirs = &[dir.join("inputs")];
        let before = dependencies(&[&dirs[0]]);
        std::fs::write(&plan, b"Dependency\n").unwrap();
        assert_eq!(before, dependencies(&[&dirs[0]]), "regenerated import plans keep their identity");
        let time = source.metadata().unwrap().modified().unwrap();
        // The filesystem's change timestamp advances on clock ticks, even though it has nanosecond fields.
        std::thread::sleep(std::time::Duration::from_millis(10));
        std::fs::write(&source, b"other").unwrap();
        std::fs::File::options().write(true).open(&source).unwrap().set_modified(time).unwrap();
        assert_ne!(before, dependencies(&[&dirs[0]]));
        let rewritten = dependencies(&[&dirs[0]]);
        let replacement = dir.join("replacement");
        std::fs::write(&replacement, b"third").unwrap();
        std::fs::File::options().write(true).open(&replacement).unwrap().set_modified(time).unwrap();
        std::fs::rename(replacement, &source).unwrap();
        assert_ne!(rewritten, dependencies(&[&dirs[0]]), "replaced input inode");
        let first = parsers(b"first", b"module A", &[[1; 32]]);
        assert_ne!(first, parsers(b"other", b"module A", &[[1; 32]]));
        assert_ne!(first, parsers(b"first", b"module B", &[[1; 32]]));
        assert_ne!(first, parsers(b"first", b"module A", &[[2; 32]]));
        let prepared = parser_plan(&source, b"module A");
        assert_ne!(prepared, parser_plan(&source, b"module B"));
        std::thread::sleep(std::time::Duration::from_millis(10));
        std::fs::write(&source, b"four!").unwrap();
        std::fs::File::options().write(true).open(&source).unwrap().set_modified(time).unwrap();
        assert_ne!(prepared, parser_plan(&source, b"module A"), "rewritten parser exports invalidate their import plan");
        std::fs::remove_dir_all(dir).unwrap();
    }
}
