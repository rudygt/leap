//! Independent file-system work of a build's command line and its sets, spread over threads: a workspace with Mathlib
//! has thousands of artifacts and sources, each a few system calls apart from the others.

/// How many threads take a share of the items.
const THREADS: usize = 16;

/// `f` of each of `items`, in order, on up to [`THREADS`] threads, each taking a contiguous share.
pub(crate) fn map<T: Sync, U: Send>(items: &[T], f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    map_with_threads(items, THREADS, f)
}

/// Like [`map`], capped at `max_threads` worker threads.
pub(crate) fn map_with_threads<T: Sync, U: Send>(items: &[T], max_threads: usize, f: impl Fn(&T) -> U + Sync) -> Vec<U> {
    if items.len() <= 1 || max_threads <= 1 {
        return items.iter().map(f).collect();
    }
    let share = items.len().div_ceil(max_threads).max(1);
    std::thread::scope(|s| {
        let mut chunks = items.chunks(share);
        let first = chunks.next().unwrap_or(&[]);
        let parts: Vec<_> = chunks.map(|part| s.spawn(|| part.iter().map(&f).collect::<Vec<U>>())).collect();
        let mut out: Vec<U> = first.iter().map(&f).collect();
        for part in parts {
            out.extend(part.join().unwrap_or_else(|panic| std::panic::resume_unwind(panic)));
        }
        out
    })
}

/// Remove the directory `dir` and what it holds, its files' entries removed in parallel ([`map`]): a set's directory
/// holds a link to each of its artifacts.
pub(crate) fn remove_dir_all(dir: &std::path::Path) -> std::io::Result<()> {
    let mut files = Vec::new();
    for e in std::fs::read_dir(dir.join("artifacts")).into_iter().flatten() {
        files.push(e?.path());
    }
    for r in map(&files, |f| std::fs::remove_file(f)) {
        r?;
    }
    std::fs::remove_dir_all(dir)
}

#[cfg(test)]
mod tests {
    #[test]
    fn map_keeps_the_order() {
        let items: Vec<u32> = (0..1000).collect();
        assert_eq!(super::map(&items, |x| x * 2), items.iter().map(|x| x * 2).collect::<Vec<_>>());
        assert!(super::map(&[] as &[u32], |x| *x).is_empty());
    }

    #[test]
    fn map_after_zygote_freeze_does_not_hang() {
        let base: Vec<Vec<u8>> = (0..1000).map(|i| vec![i as u8; 256]).collect();
        leap_sys::allocator::collect(true);
        leap_sys::allocator::seal_meta_for_fork();
        leap_sys::allocator::zygote_after_first_fork();
        let items: Vec<usize> = (0..9033).collect();
        for _ in 0..5 {
            let res: Vec<([u8; 32], bool)> = super::map(&items, |&k| {
                let s = format!("Module.Name.{k}.extra.padding");
                let mut h = [0u8; 32];
                h[0] = (s.len() & 0xff) as u8;
                (h, k % 2 == 0)
            });
            assert_eq!(res.len(), 9033);
        }
        leap_sys::allocator::zygote_restore_after_lanes();
        std::mem::forget(base);
    }
}
