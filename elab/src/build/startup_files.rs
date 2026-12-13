//! What a build's startup reads from disk, learned from one cold startup and read into the page cache at the start of
//! the next: from a cold page cache the startup otherwise waits on its page faults one page at a time, at a small
//! fraction of the rate concurrent large reads get from the same disk.
//!
//! A build that starts with no list, or with one some of whose files have changed, records one at the end of its
//! startup if that startup ran cold ([`COLD_FAULTS`] major page faults or more since the build started): the pages of
//! the read-only file mappings of its process and of the processes it started (the kernel worker) that are in the page
//! cache, by file and range, with each file's size, device and inode, in the leap cache (`startup-files/KEY`, KEY of
//! the executable as it is on disk, the build's inputs and toolchain). From a cold page cache, those are the pages the
//! startup read, unless the startup made one of leap's large caches ([`cache_written`]): then the whole cache is in the
//! page cache because it was written, and the list waits for the next cold startup.
//!
//! A build that finds a list reads its ranges at its start, in pieces of up to 8 MiB on parallel threads, before it
//! maps any of them, and keeps the list as it is: what the page cache holds after such a startup is no longer what the
//! startup read. A list it cannot read whole, or with a listed file that is gone, is no longer a regular file, or has
//! another size, device or inode (leap replaces its files by renaming a new one into place), it does not use: its
//! startup runs as without a list and records a new one. Reading only fills the page cache, so a list costs reads and
//! never changes what the build does. A list no build has used for [`KEEP`] is removed.

#![forbid(unsafe_code)]

use std::os::unix::fs::MetadataExt;
use std::path::{Path, PathBuf};

/// How long a list no build uses is kept.
const KEEP: std::time::Duration = std::time::Duration::from_secs(14 * 24 * 3600);

/// The major page faults from which a startup counts as cold: a cold startup takes hundreds of thousands, a warm one
/// almost none.
const COLD_FAULTS: u64 = 20_000;

/// The pieces the list's ranges are read in.
const PIECE: u64 = 8 << 20;

/// Whether this process wrote one of leap's large caches ([`cache_written`]) since its build's [`prefetch`].
static WROTE: std::sync::atomic::AtomicBool = std::sync::atomic::AtomicBool::new(false);

/// Note that this process wrote one of leap's large caches the startup maps (the startup region pack, a dependency
/// snapshot): its startup records no list.
pub(crate) fn cache_written() {
    WROTE.store(true, std::sync::atomic::Ordering::Relaxed);
}

/// A build's start as [`record`] needs it: whether it found a list none of whose files changed, and the major page
/// faults this process had then.
pub(super) struct Started {
    found: bool,
    faults: u64,
}

/// A listed file: its path, size, device and inode when the list was recorded, and its ranges as `(offset, length)`.
#[derive(Clone, Debug, PartialEq)]
struct Listed {
    path: PathBuf,
    id: [u64; 3],
    ranges: Vec<(u64, u64)>,
}

/// A file's size, device and inode.
fn identity(meta: &std::fs::Metadata) -> [u64; 3] {
    [meta.len(), meta.dev(), meta.ino()]
}

/// The list's file for the build of `inputs` by this executable, as it is on disk, over the toolchain set in
/// `LEAP_TOOLCHAIN`.
fn list_path(inputs: &super::Inputs) -> PathBuf {
    let mut h = blake3::Hasher::new();
    let exe = std::env::current_exe().expect("this executable");
    h.update(exe.as_os_str().as_encoded_bytes());
    if let Ok(meta) = std::fs::metadata(&exe) {
        for x in identity(&meta) {
            h.update(&x.to_le_bytes());
        }
        h.update(&meta.mtime().to_le_bytes());
        h.update(&meta.mtime_nsec().to_le_bytes());
    }
    for a in inputs.args() {
        h.update(a.as_bytes());
        h.update(&[0]);
    }
    h.update(std::env::var_os("LEAP_TOOLCHAIN").unwrap_or_default().as_encoded_bytes());
    crate::elab::lean_meta::cache_dir().join("startup-files").join(crate::artifact::hex(h.finalize().as_bytes()))
}

/// Process `pid` and its descendants.
fn tree(pid: u32, out: &mut Vec<u32>) {
    out.push(pid);
    let Ok(tasks) = std::fs::read_dir(format!("/proc/{pid}/task")) else { return };
    for t in tasks.flatten() {
        let Ok(children) = std::fs::read_to_string(t.path().join("children")) else { continue };
        for c in children.split_whitespace().filter_map(|c| c.parse().ok()) {
            tree(c, out);
        }
    }
}

/// Process `pid`'s major page faults (`/proc/PID/stat`'s tenth field after the command).
fn major_faults(pid: u32) -> u64 {
    let Ok(stat) = std::fs::read_to_string(format!("/proc/{pid}/stat")) else { return 0 };
    stat.rsplit_once(')').and_then(|(_, rest)| rest.split_whitespace().nth(9)).and_then(|f| f.parse().ok()).unwrap_or(0)
}

/// The read-only file mappings of process `pid`, added to `out` by path.
fn mappings(pid: u32, out: &mut std::collections::BTreeMap<PathBuf, Vec<(u64, u64)>>) {
    let Ok(maps) = std::fs::read_to_string(format!("/proc/{pid}/maps")) else { return };
    for line in maps.lines() {
        // `start-end perms offset dev inode path`
        let mut f = line.split_whitespace();
        let (Some(range), Some(perms), Some(offset), Some(_), Some(inode)) = (f.next(), f.next(), f.next(), f.next(), f.next()) else { continue };
        let path: Vec<&str> = f.collect();
        if inode == "0" || path.is_empty() || !perms.starts_with('r') || perms.as_bytes()[1] == b'w' || line.ends_with("(deleted)") { continue; }
        let Some((start, end)) = range.split_once('-') else { continue };
        let (Ok(start), Ok(end), Ok(offset)) = (u64::from_str_radix(start, 16), u64::from_str_radix(end, 16), u64::from_str_radix(offset, 16)) else { continue };
        out.entry(PathBuf::from(path.join(" "))).or_default().push((offset, end - start));
    }
}

/// `ranges` of a file of `size` bytes, as `(offset, length)`, cut at its end and merged where they overlap or touch,
/// in file order.
fn merge(ranges: &mut [(u64, u64)], size: u64) -> Vec<(u64, u64)> {
    ranges.sort_unstable();
    let mut merged: Vec<(u64, u64)> = Vec::new();
    for &(off, len) in ranges.iter() {
        let end = off.saturating_add(len).min(size);
        if off >= end { continue; }
        match merged.last_mut() {
            Some(last) if off <= last.0 + last.1 => last.1 = last.1.max(end - last.0),
            _ => merged.push((off, end - off)),
        }
    }
    merged
}

/// The runs of `file[off..off + len]` (`off` on a page boundary) that are in the page cache, as `(offset, length)`.
fn resident(file: &std::fs::File, off: u64, len: u64) -> Vec<(u64, u64)> {
    let Ok((map, 0)) = crate::artifact::map_immutable_range(file, off as usize, len as usize) else { return Vec::new() };
    let Ok((page, pages)) = leap_sys::mmap::resident_pages(&map) else { return Vec::new() };
    let page = page as u64;
    let mut runs: Vec<(u64, u64)> = Vec::new();
    for (i, _) in pages.iter().enumerate().filter(|(_, r)| **r) {
        let at = off + i as u64 * page;
        let n = page.min(off + len - at);
        match runs.last_mut() {
            Some(last) if last.0 + last.1 == at => last.1 += n,
            _ => runs.push((at, n)),
        }
    }
    runs
}

/// The list's text for `files`: a line `PATH\tSIZE\tDEVICE\tINODE\tOFFSET\tLENGTH` for each range. A path a line
/// could not hold (a tab or a line break in it) is left out.
fn to_text(files: &[Listed]) -> String {
    let mut text = String::new();
    for f in files {
        let path = f.path.to_string_lossy();
        if path.contains(['\t', '\n']) { continue; }
        let [size, dev, ino] = f.id;
        for (off, len) in &f.ranges {
            text.push_str(&format!("{path}\t{size}\t{dev}\t{ino}\t{off}\t{len}\n"));
        }
    }
    text
}

/// The files of a list's text, their ranges in its order, and whether every line had [`to_text`]'s shape (the others
/// are skipped).
fn parse(text: &str) -> (Vec<Listed>, bool) {
    let mut files: Vec<Listed> = Vec::new();
    let mut whole = true;
    for line in text.lines() {
        let f: Vec<&str> = line.split('\t').collect();
        let [path, rest @ ..] = f.as_slice() else { whole = false; continue };
        let Ok(nums) = rest.iter().map(|x| x.parse::<u64>()).collect::<Result<Vec<_>, _>>() else { whole = false; continue };
        let [size, dev, ino, off, len] = nums[..] else { whole = false; continue };
        let path = Path::new(path);
        match files.last_mut() {
            Some(m) if m.path == path && m.id == [size, dev, ino] => m.ranges.push((off, len)),
            _ => files.push(Listed { path: path.to_path_buf(), id: [size, dev, ino], ranges: vec![(off, len)] }),
        }
    }
    (files, whole)
}

/// Whether the listed file is still the one the list was recorded from: a regular file of its size, device and inode.
fn unchanged(f: &Listed) -> bool {
    std::fs::metadata(&f.path).is_ok_and(|meta| meta.is_file() && identity(&meta) == f.id)
}

/// The pieces, as `(file, offset, length)`, of the ranges of `files` that are unchanged, each range cut at its file's
/// size; and whether some file has changed.
fn pieces(files: &[Listed]) -> (Vec<(usize, u64, u64)>, bool) {
    let mut out = Vec::new();
    let mut changed = false;
    for (i, f) in files.iter().enumerate() {
        if !unchanged(f) {
            changed = true;
            continue;
        }
        for &(off, len) in &f.ranges {
            let end = off.saturating_add(len).min(f.id[0]);
            let mut at = off;
            while at < end {
                let n = PIECE.min(end - at);
                out.push((i, at, n));
                at += n;
            }
        }
    }
    // Interleave the files' pieces so that each thread's contiguous share spans many of them.
    out.sort_unstable_by_key(|&(_, at, n)| (at / PIECE, std::cmp::Reverse(n)));
    (out, changed)
}

/// Read `pieces` of `files` into the page cache, on parallel threads.
fn read(files: &[Listed], pieces: &[(usize, u64, u64)]) {
    super::par::map(pieces, |&(i, at, n)| {
        use std::os::unix::fs::FileExt;
        let Ok(file) = std::fs::File::open(&files[i].path) else { return };
        let mut buf = vec![0u8; (n as usize).min(1 << 20)];
        let mut pos = at;
        while pos < at + n {
            let want = ((at + n - pos) as usize).min(buf.len());
            match file.read_at(&mut buf[..want], pos) {
                Ok(0) | Err(_) => break,
                Ok(k) => pos += k as u64,
            }
        }
    });
}

/// At the start of a build of `inputs`: read into the page cache the ranges of its list (see the module's comment).
pub(super) fn prefetch(inputs: &super::Inputs) -> Started {
    WROTE.store(false, std::sync::atomic::Ordering::Relaxed);
    let faults = major_faults(std::process::id());
    let list = list_path(inputs);
    let Ok(text) = std::fs::read_to_string(&list) else { return Started { found: false, faults } };
    let _ = std::fs::File::options().append(true).open(&list).and_then(|f| f.set_modified(std::time::SystemTime::now()));
    let (files, whole) = parse(&text);
    let (pieces, changed) = pieces(&files);
    // A list that no longer holds is not used: the startup runs as without it, cold from a cold page cache, and records
    // a new one. Read in part, it would make the startup warm enough to never record one again.
    if !whole || changed || files.is_empty() { return Started { found: false, faults }; }
    read(&files, &pieces);
    Started { found: true, faults }
}

/// At the end of the startup of a build of `inputs` that `started`: record its list if it started without a usable one
/// and ran cold (see the module's comment).
pub(super) fn record(inputs: &super::Inputs, started: &Started) {
    if started.found || WROTE.load(std::sync::atomic::Ordering::Relaxed) { return; }
    let mut pids = Vec::new();
    tree(std::process::id(), &mut pids);
    let faults: u64 = pids.iter().map(|&p| major_faults(p)).sum();
    if faults.saturating_sub(started.faults) < COLD_FAULTS { return; }
    let mut by_path = std::collections::BTreeMap::new();
    for &p in &pids {
        mappings(p, &mut by_path);
    }
    let mut files = Vec::new();
    for (path, mut ranges) in by_path {
        let Ok(file) = std::fs::File::open(&path) else { continue };
        let Ok(meta) = file.metadata() else { continue };
        if !meta.is_file() { continue; }
        let id = identity(&meta);
        let ranges: Vec<_> = merge(&mut ranges, id[0]).into_iter().flat_map(|(off, len)| resident(&file, off, len)).collect();
        if !ranges.is_empty() {
            files.push(Listed { path, id, ranges });
        }
    }
    let file = list_path(inputs);
    let dir = file.parent().expect("the lists' directory");
    let _ = std::fs::create_dir_all(dir);
    let now = std::time::SystemTime::now();
    for e in std::fs::read_dir(dir).into_iter().flatten().flatten() {
        if e.metadata().and_then(|m| m.modified()).is_ok_and(|t| now.duration_since(t).is_ok_and(|age| age > KEEP)) {
            let _ = std::fs::remove_file(e.path());
        }
    }
    // Each recording process writes a file of its own and renames it into place: concurrent builds of one key leave
    // one whole list.
    let tmp = file.with_extension(format!("tmp{}", std::process::id()));
    if std::fs::write(&tmp, to_text(&files)).is_ok() {
        let _ = std::fs::rename(&tmp, &file);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A directory of its own for test `name`, empty.
    fn scratch(name: &str) -> PathBuf {
        let dir = std::env::temp_dir().join(format!("leap-startup-files-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&dir);
        std::fs::create_dir_all(&dir).unwrap();
        dir
    }

    fn listed(dir: &Path, name: &str, bytes: usize) -> Listed {
        let path = dir.join(name);
        std::fs::write(&path, vec![7u8; bytes]).unwrap();
        Listed { id: identity(&std::fs::metadata(&path).unwrap()), path, ranges: vec![(0, bytes as u64)] }
    }

    #[test]
    fn merge_cuts_at_the_end_and_joins_overlapping_and_touching_ranges() {
        let mut ranges = vec![(8192, 4096), (0, 4096), (4096, 2048), (20000, 100), (30000, 4096), (40000, 10), (u64::MAX - 1, 9)];
        assert_eq!(merge(&mut ranges, 32000), vec![(0, 6144), (8192, 4096), (20000, 100), (30000, 2000)]);
    }

    #[test]
    fn a_list_reads_back_as_written_and_malformed_lines_are_skipped() {
        let files = vec![
            Listed { path: "/a/b".into(), id: [100, 1, 2], ranges: vec![(0, 50), (60, 40)] },
            Listed { path: "/a/c d".into(), id: [9, 1, 3], ranges: vec![(0, 9)] },
            Listed { path: "/a/tab\there".into(), id: [9, 1, 4], ranges: vec![(0, 9)] },
        ];
        let text = format!("{}junk\n/a/e\t1\t2\n/a/f\tx\t1\t1\t0\t1\n", to_text(&files));
        assert_eq!(parse(&text), (files[..2].to_vec(), false));
        assert_eq!(parse(&to_text(&files)), (files[..2].to_vec(), true));
    }

    #[test]
    fn a_changed_missing_or_replaced_file_is_not_read_and_marks_the_list_changed() {
        let dir = scratch("changed");
        let kept = listed(&dir, "kept", 20 << 20);
        let (pieces_of_kept, changed) = pieces(std::slice::from_ref(&kept));
        assert!(!changed);
        assert_eq!(pieces_of_kept.iter().map(|p| p.2).sum::<u64>(), 20 << 20);
        assert!(pieces_of_kept.iter().all(|p| p.2 <= PIECE));
        // The same size, renamed into place: another inode.
        let replaced = listed(&dir, "replaced", 4096);
        let next = dir.join("next");
        std::fs::write(&next, vec![1u8; 4096]).unwrap();
        std::fs::rename(&next, &replaced.path).unwrap();
        let grown = listed(&dir, "grown", 4096);
        std::fs::write(&grown.path, vec![1u8; 8192]).unwrap();
        let gone = listed(&dir, "gone", 4096);
        std::fs::remove_file(&gone.path).unwrap();
        let not_a_file = Listed { path: dir.clone(), id: kept.id, ranges: vec![(0, 4096)] };
        for f in [replaced, grown, gone, not_a_file] {
            let (p, changed) = pieces(&[f]);
            assert!(changed && p.is_empty());
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn ranges_past_a_files_end_are_cut_and_reading_them_returns() {
        let dir = scratch("cut");
        let mut f = listed(&dir, "f", 10_000);
        f.ranges = vec![(8192, 1 << 30), (u64::MAX - 10, 100), (20_000, 5)];
        let files = [f];
        let (p, changed) = pieces(&files);
        assert!(!changed);
        assert_eq!(p, vec![(0, 8192, 10_000 - 8192)]);
        read(&files, &p);
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
