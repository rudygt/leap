//! Reserved memory mappings, copy-on-write snapshot arrays, two-segment slabs, immutable file mappings, and huge-page
//! collapsing.
use std::cell::Cell;
use std::fs::File;
use std::io;
use std::os::fd::AsRawFd;
use std::os::unix::fs::FileExt;
use std::path::Path;
use std::sync::{Arc, Once};

/// The default capacity of a [`MapVec`].
pub const MAPVEC_CAP: usize = 1 << 30;

const MAX_POOLED_MAPS_PER_BUCKET: usize = 32;
const MAX_POOLED_MAPS_TOTAL: usize = 128;
const MAP_POOL_WARM_BYTES: usize = 128 * 1024;
const SLAB_POOL_WARM_BYTES: usize = 128 * 1024;

struct MapAllocPool {
    buckets: Vec<((usize, usize), Vec<usize>)>,
    total: usize,
}

static MAP_ALLOC_POOL: std::sync::Mutex<MapAllocPool> = std::sync::Mutex::new(MapAllocPool {
    buckets: Vec::new(),
    total: 0,
});

fn reserve_raw_bytes(bytes: usize) -> *mut libc::c_void {
    // SAFETY: an anonymous private mapping, owned by the allocation; pages are committed when written.
    let p = unsafe {
        libc::mmap(
            std::ptr::null_mut(),
            bytes,
            libc::PROT_READ | libc::PROT_WRITE,
            libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE,
            -1,
            0,
        )
    };
    assert!(p != libc::MAP_FAILED, "reserving a mapped array");
    p
}

fn unmap_raw_bytes(ptr: *mut libc::c_void, bytes: usize) {
    // SAFETY: `ptr` was allocated by `libc::mmap` with length `bytes` and is uniquely owned here.
    unsafe {
        libc::munmap(ptr, bytes);
    }
}

/// Unmap every pooled anonymous [`MapAllocation`] (called at build end so process mappings stay flat).
pub fn drain_map_allocation_pool() {
    let drained = {
        let _host = crate::allocator::enter_process_heap();
        let mut pool = MAP_ALLOC_POOL.lock().unwrap_or_else(|e| e.into_inner());
        pool.total = 0;
        std::mem::take(&mut pool.buckets)
    };
    for ((bytes, _tag), ptrs) in drained {
        for ptr in ptrs {
            unmap_raw_bytes(ptr as *mut libc::c_void, bytes);
        }
    }
}

struct MapAllocation<T: Copy> {
    ptr: *mut T,
    bytes: usize,
    file: Option<memmap2::Mmap>,
    pooled: bool,
    pool_tag: usize,
}

// SAFETY: owning a reservation confers no access. An array or slab writes its own cells,
// and a published prefix or read-only file mapping only borrows immutable initialized cells.
unsafe impl<T: Copy + Send> Send for MapAllocation<T> {}
unsafe impl<T: Copy + Sync> Sync for MapAllocation<T> {}

impl<T: Copy> Drop for MapAllocation<T> {
    fn drop(&mut self) {
        if self.bytes > 0 {
            if self.pooled && self.file.is_none() {
                let mut returned = false;
                {
                    let _host = crate::allocator::enter_process_heap();
                    let mut pool = MAP_ALLOC_POOL.lock().unwrap_or_else(|e| e.into_inner());
                    if pool.total < MAX_POOLED_MAPS_TOTAL {
                        let key = (self.bytes, self.pool_tag);
                        if let Some((_, v)) = pool.buckets.iter_mut().find(|(k, _)| *k == key) {
                            if v.len() < MAX_POOLED_MAPS_PER_BUCKET {
                                v.push(self.ptr as usize);
                                pool.total += 1;
                                returned = true;
                            }
                        } else {
                            let mut v = Vec::with_capacity(8);
                            v.push(self.ptr as usize);
                            pool.buckets.push((key, v));
                            pool.total += 1;
                            returned = true;
                        }
                    }
                }
                if returned {
                    return;
                }
            }
            unmap_raw_bytes(self.ptr.cast(), self.bytes);
        }
    }
}

impl<T: Copy> MapAllocation<T> {
    fn reserve(cap: usize) -> Arc<Self> {
        let bytes = cap.checked_mul(size_of::<T>()).expect("mapped array size");
        let p = reserve_raw_bytes(bytes);
        Arc::new(Self { ptr: p.cast(), bytes, file: None, pooled: false, pool_tag: 0 })
    }

    fn reserve_pooled(cap: usize, pool_tag: usize) -> Arc<Self> {
        let min_bytes = cap.checked_mul(size_of::<T>()).expect("mapped array size").max(4096);
        let bytes = min_bytes.next_power_of_two();
        let key = (bytes, pool_tag);
        let popped = {
            let _host = crate::allocator::enter_process_heap();
            let mut pool = MAP_ALLOC_POOL.lock().unwrap_or_else(|e| e.into_inner());
            let hit = pool.buckets.iter_mut().find(|(k, _)| *k == key).and_then(|(_, v)| v.pop());
            if hit.is_some() {
                pool.total -= 1;
            }
            hit
        };
        let p = match popped {
            Some(addr) => addr as *mut libc::c_void,
            None => reserve_raw_bytes(bytes),
        };
        Arc::new(Self { ptr: p.cast(), bytes, file: None, pooled: true, pool_tag })
    }

    fn map_file(&self, file: &File, cap: usize) -> usize
    where
        T: bytemuck::Pod,
    {
        let bytes = file.metadata().expect("snapshot file").len() as usize;
        assert!(bytes % size_of::<T>() == 0 && bytes / size_of::<T>() <= cap, "bad mapped array length");
        if bytes > 0 {
            // SAFETY: replaces the start of the reservation by a private copy-on-write mapping of the file, which
            // is only ever replaced atomically, never modified in place.
            let p = unsafe {
                libc::mmap(
                    self.ptr as *mut libc::c_void,
                    bytes,
                    libc::PROT_READ | libc::PROT_WRITE,
                    libc::MAP_PRIVATE | libc::MAP_FIXED,
                    file.as_raw_fd(),
                    0,
                )
            };
            assert!(p == self.ptr as *mut libc::c_void, "mapping a snapshot array");
        }
        bytes / size_of::<T>()
    }

    #[inline(always)]
    fn slice(&self, start: usize, len: usize) -> &[T] {
        raw_slice_at(self.ptr, start, len)
    }

    #[inline(always)]
    fn write_slice(&self, off: usize, xs: &[T]) {
        // SAFETY: callers verify `off..off + xs.len()` lies within `self`'s reservation and does not alias live borrows.
        unsafe { std::ptr::copy_nonoverlapping(xs.as_ptr(), self.ptr.add(off), xs.len()) };
    }

    /// Return whole pages in `[min_byte, end_byte)` of this private mapping to the OS; returns the OS page size.
    fn release_pages(&self, min_byte: usize, end_byte: usize) -> usize {
        // SAFETY: `sysconf` queries the OS page size; `madvise` operates on whole pages of this private mapping
        // strictly beyond the live prefix (`T: Copy`, no drop glue).
        unsafe {
            let page = libc::sysconf(libc::_SC_PAGESIZE);
            assert!(page > 0, "the OS page size");
            let page = page as usize;
            let begin = min_byte.div_ceil(page) * page;
            let end = end_byte.div_ceil(page) * page;
            if begin < end {
                let result = libc::madvise((self.ptr as *mut u8).add(begin).cast(), end - begin, libc::MADV_DONTNEED);
                assert_eq!(result, 0, "release unused term pages: {}", io::Error::last_os_error());
            }
            page
        }
    }
}

/// Map an immutable file read-only: callers only pass files written atomically by rename and never mutated in place.
pub fn map_immutable(file: &File) -> io::Result<memmap2::Mmap> {
    // SAFETY: leap's artifacts, snapshots, exports, and caches are replaced only by atomic rename, never written in place.
    unsafe { memmap2::Mmap::map(file) }
}

#[inline(always)]
fn raw_slice_at<'a, T>(ptr: *const T, start: usize, len: usize) -> &'a [T] {
    // SAFETY: callers guarantee `ptr.add(start)..ptr.add(start + len)` is valid, initialized, and immutable for `'a`.
    unsafe { std::slice::from_raw_parts(ptr.add(start), len) }
}

/// Map a byte range of an immutable file read-only, page-aligning the mapping offset and returning `(mmap, prefix)`
/// where `&mmap[prefix..prefix + len]` is the requested slice.
pub fn map_immutable_range(file: &File, offset: usize, len: usize, page: usize) -> io::Result<(memmap2::Mmap, usize)> {
    let aligned = (offset / page) * page;
    let prefix = offset - aligned;
    // SAFETY: callers only pass immutable files replaced atomically by rename, never mutated in place.
    let mmap = unsafe { memmap2::MmapOptions::new().offset(aligned as u64).len(prefix + len).map(file)? };
    Ok((mmap, prefix))
}

struct SharedFileSlice {
    _mmap: memmap2::Mmap,
    slice: &'static [u8],
}

type SharedFileKey = ([u8; 32], usize, usize);
static SHARED_FILE_SLICES: std::sync::OnceLock<std::sync::RwLock<std::collections::HashMap<SharedFileKey, SharedFileSlice>>> =
    std::sync::OnceLock::new();

/// Map `[offset, offset + len)` of an immutable file once across the whole process (for threaded builds),
/// reusing the read-only `MADV_RANDOM` mapping across all module threads until [`drain_shared_file_slices`].
pub fn map_shared_file_slice(key: SharedFileKey, path: &Path, offset: usize, len: usize, page: usize) -> io::Result<&'static [u8]> {
    let table = SHARED_FILE_SLICES.get_or_init(|| {
        let _host = crate::allocator::enter_process_heap();
        std::sync::RwLock::new(std::collections::HashMap::new())
    });
    if let Some(entry) = table.read().unwrap_or_else(|e| e.into_inner()).get(&key) {
        return Ok(entry.slice);
    }
    let file = File::open(path)?;
    let (mmap, prefix) = map_immutable_range(&file, offset, len, page)?;
    let _ = mmap.advise(memmap2::Advice::Random);
    let ptr = mmap.as_ptr();
    let slice: &'static [u8] = raw_slice_at(ptr, prefix, len);
    let _host = crate::allocator::enter_process_heap();
    let mut guard = table.write().unwrap_or_else(|e| e.into_inner());
    let entry = guard.entry(key).or_insert(SharedFileSlice { _mmap: mmap, slice });
    Ok(entry.slice)
}

/// Release clean pages of all cached read-only shared file slices (`MADV_DONTNEED`) so
/// long-lived threaded builds do not accumulate gigabytes of resident file PTEs in PSS.
pub fn release_shared_file_slice_pages() {
    if let Some(table) = SHARED_FILE_SLICES.get() {
        let guard = table.read().unwrap_or_else(|e| e.into_inner());
        for entry in guard.values() {
            let _ = release_mmap_pages(&entry._mmap);
        }
    }
}

static RETIRED_RESTAGE_MMAPS: std::sync::Mutex<Vec<(u64, usize, usize)>> = std::sync::Mutex::new(Vec::new());

/// Record a superseded restaged file mapping (`simp-*.bin` / `inst-*.bin`) whose `Mmap` handle was
/// intentionally forgotten for live readers, so its clean pages can be released (`MADV_DONTNEED`)
/// once every module thread from `publish_epoch()` has finished.
pub fn record_retired_restage_mmap(ptr: usize, len: usize) {
    if !crate::allocator::threads_mode() || len == 0 {
        return;
    }
    let epoch = crate::allocator::publish_epoch();
    let _host = crate::allocator::enter_process_heap();
    RETIRED_RESTAGE_MMAPS.lock().unwrap_or_else(|e| e.into_inner()).push((epoch, ptr, len));
}

/// Release clean pages of any retired restaged file mappings no live module thread can read any longer.
pub fn drain_retired_restage_mmaps() {
    if !crate::allocator::threads_mode() {
        return;
    }
    let oldest = crate::allocator::oldest_reader_epoch();
    let _host = crate::allocator::enter_process_heap();
    let mut guard = RETIRED_RESTAGE_MMAPS.lock().unwrap_or_else(|e| e.into_inner());
    guard.retain(|&(epoch, ptr, len)| {
        if epoch < oldest {
            let lo = (ptr + 4095) & !4095;
            let hi = (ptr + len) & !4095;
            if hi > lo {
                // SAFETY: `[lo, hi)` is page-aligned inside a read-only forgotten `Mmap` of an immutable
                // restaged `simp-*.bin` / `inst-*.bin` file, and `epoch < oldest_reader_epoch()` ensures
                // no live reader references this generation.
                unsafe { libc::madvise(lo as *mut libc::c_void, hi - lo, libc::MADV_DONTNEED); }
            }
            false
        } else {
            true
        }
    });
}

/// Unmap every cached shared file slice (called at build end after all module threads have joined).
pub fn drain_shared_file_slices() {
    if let Some(table) = SHARED_FILE_SLICES.get() {
        let drained = {
            let _host = crate::allocator::enter_process_heap();
            std::mem::take(&mut *table.write().unwrap_or_else(|e| e.into_inner()))
        };
        drop(drained);
    }
}

/// Release clean pages of an immutable read-only file mapping back to the OS (`MADV_DONTNEED`),
/// dropping them from this process's page tables while keeping the pages in the kernel page cache.
pub fn release_mmap_pages(image: &memmap2::Mmap) -> io::Result<()> {
    // SAFETY: callers only pass read-only mappings of immutable files (written atomically by rename,
    // never mutated in place), so `MADV_DONTNEED` only unmaps clean file-backed PTEs and subsequent
    // reads fault the identical immutable bytes back from the page cache.
    unsafe { image.unchecked_advise(memmap2::UncheckedAdvice::DontNeed) }
}

/// A read-only published prefix of a [`MapVec`] or read-only file mapping.
#[derive(Clone)]
pub struct MapPrefix<T: Copy> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy> MapPrefix<T> {
    pub fn from_static(xs: &'static [T]) -> Self {
        let mapping = Arc::new(MapAllocation { ptr: xs.as_ptr().cast_mut(), bytes: 0, file: None, pooled: false, pool_tag: 0 });
        Self { mapping, len: xs.len() }
    }

    pub fn from_mmap(image: memmap2::Mmap, prefix: Option<usize>) -> Self
    where
        T: bytemuck::Pod,
    {
        let slice = bytemuck::cast_slice::<u8, T>(&image[..]);
        let len = prefix.unwrap_or(slice.len());
        assert!(len <= slice.len(), "snapshot slice prefix {len} exceeds {}", slice.len());
        let ptr = slice.as_ptr().cast_mut();
        let mapping = Arc::new(MapAllocation { ptr, bytes: 0, file: Some(image), pooled: false, pool_tag: 0 });
        Self { mapping, len }
    }

    pub fn release_file_pages(&self) -> io::Result<()> {
        if let Some(image) = &self.mapping.file {
            release_mmap_pages(image)?;
        }
        Ok(())
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.mapping.slice(0, self.len)
    }
}

const PUB_L2_BITS: usize = 5;
const PUB_L2_LEN: usize = 1 << PUB_L2_BITS; // 32 chunks per L2 block
const PUB_L2_MASK: usize = PUB_L2_LEN - 1;
const PUB_L1_BITS: usize = 5;
const PUB_L1_LEN: usize = 1 << PUB_L1_BITS; // 32 L2 blocks per L1 block (= 1,024 chunks)
const PUB_L1_MASK: usize = PUB_L1_LEN - 1;

type PubChunkEntry<T> = (Box<[std::mem::MaybeUninit<T>]>, u32, u64);
type PubL2<T> = Vec<PubChunkEntry<T>>;
type PubL1<T> = Vec<PubL2<T>>;

struct PubChunks<T: Copy> {
    /// 3-level persistent chunk tree (`root[ci >> 10][(ci >> 5) & 31][ci & 31]`) holding post-base
    /// zygote entries in `pub_arena`. Each epoch transition copies only the path to the tail
    /// (O(1) bytes instead of O(chunk_count)) and retires every replaced generation.
    root: Vec<PubL1<T>>,
    /// Total number of allocated chunks across `root`.
    chunk_count: usize,
    /// Contiguous allocations for slices larger than `chunk_len`, keyed by `(start - base_len, data)`
    /// in ascending offset order.
    oversized: Vec<(usize, Box<[T]>)>,
    oversized_epoch: u64,
    chunk_len: usize,
    epoch: u64,
    active: bool,
}

impl<T: Copy> Default for PubChunks<T> {
    fn default() -> Self {
        Self {
            root: Vec::new(),
            chunk_count: 0,
            oversized: Vec::new(),
            oversized_epoch: 0,
            chunk_len: 0,
            epoch: 0,
            active: false,
        }
    }
}

/// The chunk table a reader reads: its own, or the publisher's as sealed (a view's).
enum PubRead<'a, T: Copy + 'static> {
    Own(std::cell::Ref<'a, PubChunks<T>>),
    Sealed(&'static PubChunks<T>),
}

impl<T: Copy + 'static> std::ops::Deref for PubRead<'_, T> {
    type Target = PubChunks<T>;
    #[inline(always)]
    fn deref(&self) -> &PubChunks<T> {
        match self {
            Self::Own(r) => r,
            Self::Sealed(s) => s,
        }
    }
}

#[inline(always)]
fn pub_read<'a, T: Copy + 'static>(
    own: &'a std::cell::RefCell<PubChunks<T>>, sealed: Option<&'static PubChunks<T>>,
) -> PubRead<'a, T> {
    match sealed {
        Some(s) => PubRead::Sealed(s),
        None => PubRead::Own(own.borrow()),
    }
}

fn clone_vec_retiring_old<E>(v: &mut Vec<E>, min_cap: usize) {
    let cap = v.len().max(min_cap);
    let mut fresh = {
        let _eph = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_ephemeral);
        Vec::with_capacity(cap)
    };
    let mut old = std::mem::take(v);
    let old_ptr = old.as_ptr() as usize;
    let old_bytes = old.capacity() * std::mem::size_of::<E>();
    fresh.extend(old.drain(..));
    std::mem::forget(old);
    if old_bytes > 0 {
        crate::allocator::retire_published_generation(old_ptr, old_bytes, true);
    }
    *v = fresh;
}

impl<T: Copy> PubChunks<T> {
    #[inline(always)]
    fn chunk_get(&self, ci: usize) -> Option<(&[std::mem::MaybeUninit<T>], usize)> {
        let l0 = ci >> (PUB_L1_BITS + PUB_L2_BITS);
        let l1 = (ci >> PUB_L2_BITS) & PUB_L1_MASK;
        let l2 = ci & PUB_L2_MASK;
        self.root.get(l0)?.get(l1)?.get(l2).map(|(b, u, _)| (&**b, *u as usize))
    }

    fn flatten_ptrs(&self) -> Box<[*const T]> {
        let mut out = Vec::with_capacity(self.chunk_count);
        for l1 in &self.root {
            for l2 in l1 {
                for (b, _, _) in l2 {
                    out.push(b.as_ptr().cast::<T>());
                }
            }
        }
        out.into_boxed_slice()
    }

    fn flatten_ptrs_and_lens(&self) -> (Box<[*const T]>, Box<[u32]>) {
        let mut ptrs = Vec::with_capacity(self.chunk_count);
        let mut lens = Vec::with_capacity(self.chunk_count);
        for l1 in &self.root {
            for l2 in l1 {
                for (b, u, _) in l2 {
                    ptrs.push(b.as_ptr().cast::<T>());
                    lens.push(*u);
                }
            }
        }
        (ptrs.into_boxed_slice(), lens.into_boxed_slice())
    }

    fn flatten_oversized(&self) -> Box<[(usize, *const T, usize)]> {
        if self.oversized.is_empty() {
            return Box::default();
        }
        self.oversized.iter().map(|(os, buf)| (*os, buf.as_ptr(), buf.len())).collect()
    }

    /// Promote a completed (or skipped-past) partial chunk from `pub_eph` into immortal `pub_dense`
    /// once, retiring or freeing its ephemeral working copy so `pub_eph` never retains full chunks.
    fn finalize_chunk(&mut self, ci: usize) {
        let l0 = ci >> (PUB_L1_BITS + PUB_L2_BITS);
        let l1 = (ci >> PUB_L2_BITS) & PUB_L1_MASK;
        let l2 = ci & PUB_L2_MASK;
        let entry = &mut self.root[l0][l1][l2];
        let old_eph_epoch = entry.2;
        if old_eph_epoch == 0 {
            return;
        }
        let keep = (entry.1 as usize).min(self.chunk_len);
        let mut dense: Box<[std::mem::MaybeUninit<T>]> = {
            let _dense = crate::allocator::enter_zygote_dense();
            vec![std::mem::MaybeUninit::uninit(); self.chunk_len].into_boxed_slice()
        };
        dense[..keep].copy_from_slice(&entry.0[..keep]);
        let old_ch = std::mem::replace(&mut entry.0, dense);
        entry.2 = 0;
        if self.epoch > 0 && old_eph_epoch == self.epoch {
            // Allocated in the current epoch (never forked): `free()` retires unsealed `pub_eph` immediately.
            drop(old_ch);
        } else {
            let old_ptr = old_ch.as_ptr() as usize;
            let old_bytes = old_ch.len() * std::mem::size_of::<T>();
            std::mem::forget(old_ch);
            crate::allocator::retire_published_generation(old_ptr, old_bytes, true);
        }
    }

    fn advance_epoch(&mut self, cur: u64, target_ci: usize, copy_tail_rem: usize) {
        if self.epoch >= cur {
            return;
        }
        let clen = self.chunk_len;
        if self.root.capacity() > 0 {
            let cap = self.root.len() + 1;
            clone_vec_retiring_old(&mut self.root, cap);
            let last_l0 = self.root.len().saturating_sub(1);
            if let Some(l1_vec) = self.root.get_mut(last_l0) {
                let cap1 = (l1_vec.len() + 1).min(PUB_L1_LEN);
                clone_vec_retiring_old(l1_vec, cap1);
                let last_l1 = l1_vec.len().saturating_sub(1);
                if let Some(l2_vec) = l1_vec.get_mut(last_l1) {
                    let cap2 = (l2_vec.len() + 1).min(PUB_L2_LEN);
                    clone_vec_retiring_old(l2_vec, cap2);
                }
            }
            if copy_tail_rem > 0 && target_ci < self.chunk_count {
                let t0 = target_ci >> (PUB_L1_BITS + PUB_L2_BITS);
                let t1 = (target_ci >> PUB_L2_BITS) & PUB_L1_MASK;
                let t2 = target_ci & PUB_L2_MASK;
                if t0 != last_l0 {
                    let cap1 = self.root[t0].len();
                    clone_vec_retiring_old(&mut self.root[t0], cap1);
                }
                let t1_is_cloned_last = t0 == last_l0 && t1 + 1 == self.root[t0].len();
                if !t1_is_cloned_last {
                    let cap2 = self.root[t0][t1].len();
                    clone_vec_retiring_old(&mut self.root[t0][t1], cap2);
                }
                let entry = &mut self.root[t0][t1][t2];
                let keep = (entry.1 as usize).max(copy_tail_rem).min(clen);
                let routing = crate::allocator::zygote_routing();
                let mut copy: Box<[std::mem::MaybeUninit<T>]> = {
                    let _ded = routing.then(crate::allocator::enter_zygote_dedicated_pages);
                    vec![std::mem::MaybeUninit::uninit(); clen].into_boxed_slice()
                };
                copy[..keep].copy_from_slice(&entry.0[..keep]);
                let old_ch = std::mem::replace(&mut entry.0, copy);
                let old_eph_epoch = std::mem::replace(&mut entry.2, cur.max(1));
                let old_ptr = old_ch.as_ptr() as usize;
                let old_bytes = old_ch.len() * std::mem::size_of::<T>();
                std::mem::forget(old_ch);
                crate::allocator::retire_published_generation(old_ptr, old_bytes, old_eph_epoch != 0);
            }
        }
        self.epoch = cur;
    }

    fn push_chunk(&mut self) {
        let routing = crate::allocator::zygote_routing();
        if self.chunk_count > 0 && routing {
            self.finalize_chunk(self.chunk_count - 1);
        }
        let need_l0 = match self.root.last() {
            None => true,
            Some(l1) => l1.len() == PUB_L1_LEN && l1.last().is_some_and(|l2| l2.len() == PUB_L2_LEN),
        };
        if need_l0 {
            if self.root.len() == self.root.capacity() {
                let next_cap = (self.root.len() * 2).max(4);
                clone_vec_retiring_old(&mut self.root, next_cap);
            }
            let new_l1 = {
                let _eph = routing.then(crate::allocator::enter_zygote_ephemeral);
                Vec::with_capacity(4)
            };
            self.root.push(new_l1);
        }
        let l1 = self.root.last_mut().unwrap();
        let need_l1 = l1.last().is_none_or(|l2| l2.len() == PUB_L2_LEN);
        if need_l1 {
            if l1.len() == l1.capacity() {
                let next_cap = (l1.len() * 2).max(4).min(PUB_L1_LEN);
                clone_vec_retiring_old(l1, next_cap);
            }
            let new_l2 = {
                let _eph = routing.then(crate::allocator::enter_zygote_ephemeral);
                Vec::with_capacity(4)
            };
            l1.push(new_l2);
        }
        let l2 = l1.last_mut().unwrap();
        if l2.len() == l2.capacity() {
            let next_cap = (l2.len() * 2).max(4).min(PUB_L2_LEN);
            clone_vec_retiring_old(l2, next_cap);
        }
        let buf = {
            let _ded = routing.then(crate::allocator::enter_zygote_dedicated_pages);
            vec![std::mem::MaybeUninit::uninit(); self.chunk_len].into_boxed_slice()
        };
        l2.push((buf, 0, if routing { self.epoch.max(1) } else { 0 }));
        self.chunk_count += 1;
    }

    #[inline]
    fn write_elem(&mut self, ci: usize, co: usize, x: T) {
        while self.chunk_count <= ci {
            self.push_chunk();
        }
        let l0 = ci >> (PUB_L1_BITS + PUB_L2_BITS);
        let l1 = (ci >> PUB_L2_BITS) & PUB_L1_MASK;
        let l2 = ci & PUB_L2_MASK;
        let entry = &mut self.root[l0][l1][l2];
        entry.0[co].write(x);
        entry.1 = entry.1.max((co + 1) as u32);
        if entry.1 as usize == self.chunk_len && entry.2 != 0 {
            self.finalize_chunk(ci);
        }
    }
}

/// A growable array of plain values in one reserved mapping, starting with a snapshot file's values mapped
/// copy-on-write: the file is not copied, and appending never moves the values.
pub struct MapVec<T: Copy + 'static, const CAP: usize = MAPVEC_CAP> {
    base: Option<Arc<MapAllocation<T>>>,
    base_ptr: *const T,
    base_len: usize,
    zygote: Option<Arc<MapAllocation<T>>>,
    zygote_ptr: *const T,
    /// Total length frozen across `base` (0..base_len) and `zygote` (base_len..zygote_len).
    zygote_len: usize,
    /// Post-base zygote entries stored in power-of-2 `pub_arena` chunks so zygote appends never write to
    /// `PROT_READ` `mmap` VMAs mapped by live lanes.
    pub_chunks: std::cell::RefCell<PubChunks<T>>,
    /// In a view, the publisher's chunk table as sealed, read in place of `pub_chunks`.
    sealed_pub: Option<&'static PubChunks<T>>,
    pub_chunks_active: bool,
    pub_chunk_shift: u32,
    pub_chunk_mask: usize,
    /// Flat read-only chunk pointers built once in `layer_for_lane` or `view` (zero `RefCell` / tree walk).
    lane_pub_chunks: Box<[*const T]>,
    lane_pub_oversized: Box<[(usize, *const T, usize)]>,
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: Cell<usize>,
    /// High-water mark of elements published via [`Self::publish_prefix`]: cells below this index stay immutable.
    published: Cell<usize>,
}

impl<T: Copy + 'static, const CAP: usize> MapVec<T, CAP> {
    /// The values of the file at `path`, then room for more.
    pub fn of_file(path: &Path) -> Self
    where
        T: bytemuck::Pod,
    {
        let file = File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Self::from_file(&file)
    }

    pub fn from_file(file: &File) -> Self
    where
        T: bytemuck::Pod,
    {
        let mapping = MapAllocation::reserve(CAP);
        let ptr = mapping.ptr;
        let len = mapping.map_file(file, CAP);
        Self {
            base: None, base_ptr: std::ptr::null(), base_len: 0,
            zygote: None, zygote_ptr: std::ptr::null(), zygote_len: 0,
            pub_chunks: Default::default(), sealed_pub: None,
            pub_chunks_active: false,
            pub_chunk_shift: 0,
            pub_chunk_mask: 0,
            lane_pub_chunks: Box::default(),
            lane_pub_oversized: Box::default(),
            mapping, ptr, len: Cell::new(len), published: Cell::new(0),
        }
    }

    /// Freeze the current mapping as an immutable layer (`base` on first call in the zygote,
    /// `zygote` on second call in a forked lane) and switch appends to a fresh mapping (or 4 KiB
    /// `pub_arena` chunks in a frozen zygote).
    pub fn layer_for_lane(&mut self) {
        let frozen_len = self.len.get();
        if self.base.is_none() {
            if crate::allocator::zygote_routing() {
                let raw = (16384 / std::mem::size_of::<T>().max(1)).max(1);
                let clen = raw.next_power_of_two();
                let mut pc = self.pub_chunks.borrow_mut();
                pc.chunk_len = clen;
                pc.epoch = crate::allocator::publish_epoch();
                pc.active = true;
                drop(pc);
                self.pub_chunks_active = true;
                self.pub_chunk_shift = clen.trailing_zeros();
                self.pub_chunk_mask = clen - 1;
                self.base_ptr = self.mapping.ptr;
                self.base = Some(self.mapping.clone());
                self.base_len = frozen_len;
                self.zygote_len = frozen_len;
                self.published.set(self.published.get().max(frozen_len));
                return;
            }
            let own_cap = CAP.saturating_sub(frozen_len).max(1);
            let fresh = MapAllocation::reserve(own_cap);
            let fresh_ptr = fresh.ptr;
            let old = std::mem::replace(&mut self.mapping, fresh);
            self.base_ptr = old.ptr;
            self.base = Some(old);
            self.base_len = frozen_len;
            self.zygote_len = frozen_len;
            self.ptr = fresh_ptr;
            self.published.set(self.published.get().max(frozen_len));
            return;
        }
        assert!(self.zygote.is_none(), "a lane forked from a lane");
        let own_cap = CAP.saturating_sub(frozen_len).max(1);
        let fresh = MapAllocation::reserve(own_cap);
        let fresh_ptr = fresh.ptr;
        let old = std::mem::replace(&mut self.mapping, fresh);
        if self.pub_chunks_active {
            // In a lane forked from a pub-chunked zygote, flatten `pub_chunks` once into a lane-private
            // pointer slice for `base_len..frozen_len` and route new lane appends (`>= frozen_len`) into `fresh`.
            {
                let pc = self.pub_chunks.borrow();
                self.lane_pub_chunks = pc.flatten_ptrs();
                self.lane_pub_oversized = pc.flatten_oversized();
            }
            self.pub_chunks_active = false;
            self.zygote_len = frozen_len;
            self.pub_chunks_active = false;
            std::mem::forget(old);
        } else {
            self.zygote_ptr = old.ptr;
            self.zygote = Some(old);
            self.zygote_len = frozen_len;
        }
        self.ptr = fresh_ptr;
        self.published.set(self.published.get().max(frozen_len));
    }

    /// A read-only shallow view of a frozen base `MapVec` that is never mutated again (e.g. `StrTable`'s
    /// frozen base `bytes`/`ends` after `zygote_active` is set). Avoids reserving a fresh virtual mapping
    /// and keeps `as_slice()` working in O(1).
    pub fn view_frozen_base(sealed: &'static Self) -> Self {
        assert_eq!(sealed.zygote_len, 0, "view_frozen_base on a layered MapVec");
        assert!(sealed.base.is_none() && !sealed.pub_chunks_active, "view_frozen_base on a pub-chunked MapVec");
        let len = sealed.len.get();
        Self {
            base: None, base_ptr: std::ptr::null(), base_len: 0,
            zygote: None, zygote_ptr: std::ptr::null(), zygote_len: 0,
            pub_chunks: Default::default(), sealed_pub: None,
            pub_chunks_active: false,
            pub_chunk_shift: 0,
            pub_chunk_mask: 0,
            lane_pub_chunks: Box::default(),
            lane_pub_oversized: Box::default(),
            mapping: sealed.mapping.clone(),
            ptr: sealed.ptr,
            len: Cell::new(len),
            published: Cell::new(len),
        }
    }

    /// A module thread's array over `sealed`'s values as sealed: those read through `sealed`'s mappings, or in a
    /// pub-chunked `sealed` (a frozen zygote's) through its chunk table as sealed; appends in a mapping of its own.
    pub fn view(sealed: &'static Self) -> Self {
        assert!(sealed.zygote.is_none() && sealed.sealed_pub.is_none(), "a view of a lane's array");
        let len = sealed.len.get();
        let own = MapAllocation::reserve_pooled(CAP.saturating_sub(len).max(1), 0);
        let ptr = own.ptr;
        let sealed_chunks = crate::generation::sealed_ref(&sealed.pub_chunks);
        // The `Arc` clones below write the mappings' counts: atomic, to become `&'static` borrows with the read-only base.
        let (base, base_ptr, base_len, zygote, zygote_ptr, sealed_pub, lane_pub_chunks, lane_pub_oversized) = if sealed_chunks.active {
            let b = sealed.base.as_ref().expect("a pub-chunked array's base");
            (Some(b.clone()), sealed.base_ptr, sealed.base_len, None, std::ptr::null(), Some(sealed_chunks),
             sealed_chunks.flatten_ptrs(), sealed_chunks.flatten_oversized())
        } else {
            match &sealed.base {
                None => (Some(sealed.mapping.clone()), sealed.ptr as *const T, len, None, std::ptr::null(), None, Box::default(), Box::default()),
                Some(b) => (Some(b.clone()), sealed.base_ptr, sealed.base_len, Some(sealed.mapping.clone()), sealed.ptr as *const T, None, Box::default(), Box::default()),
            }
        };
        Self {
            base, base_ptr, base_len, zygote, zygote_ptr, zygote_len: len,
            pub_chunks: Default::default(), sealed_pub,
            pub_chunks_active: false,
            pub_chunk_shift: sealed.pub_chunk_shift,
            pub_chunk_mask: sealed.pub_chunk_mask,
            lane_pub_chunks, lane_pub_oversized,
            mapping: own, ptr, len: Cell::new(len), published: Cell::new(sealed.published.get().max(len)),
        }
    }

    #[inline]
    pub fn base_len(&self) -> usize {
        self.zygote_len
    }

    #[inline]
    pub fn len(&self) -> usize {
        self.len.get()
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len.get() == 0
    }

    #[inline]
    pub fn push(&mut self, x: T) {
        self.push_shared(x);
    }

    fn write_pub(&self, start: usize, xs: &[T]) {
        self.write_pub_with_epoch(start, xs, crate::allocator::publish_epoch());
    }

    fn write_pub_with_epoch(&self, start: usize, xs: &[T], cur: u64) {
        let _shared = crate::allocator::enter_zygote_shared();
        let mut pc = self.pub_chunks.borrow_mut();
        let clen = pc.chunk_len;
        let shift = self.pub_chunk_shift;
        let mask = self.pub_chunk_mask;
        let used = start - self.base_len;
        if pc.epoch < cur {
            let target_ci = used >> shift;
            let rem = if xs.len() <= clen { used & mask } else { 0 };
            pc.advance_epoch(cur, target_ci, rem);
        }
        if xs.len() > clen {
            let buf: Box<[T]> = xs.to_vec().into_boxed_slice();
            if pc.oversized_epoch < cur {
                if pc.oversized.capacity() > 0 {
                    let cap = pc.oversized.len() + 1;
                    clone_vec_retiring_old(&mut pc.oversized, cap);
                }
                pc.oversized_epoch = cur;
            } else if pc.oversized.len() == pc.oversized.capacity() {
                let next_cap = (pc.oversized.len() * 2).max(4);
                clone_vec_retiring_old(&mut pc.oversized, next_cap);
            }
            pc.oversized.push((used, buf));
            return;
        }
        for (k, &x) in xs.iter().enumerate() {
            let idx = used + k;
            let ci = idx >> shift;
            let co = idx & mask;
            pc.write_elem(ci, co, x);
        }
    }

    #[inline(always)]
    fn write_at(&self, start: usize, xs: &[T]) {
        if self.pub_chunks_active && crate::allocator::zygote_routing() {
            self.write_pub(start, xs);
            return;
        }
        debug_assert!(start >= self.zygote_len);
        let off = start - self.zygote_len;
        self.mapping.write_slice(off, xs);
    }

    /// Append `x` through a shared reference. Sound because the backing mmap reservation never moves
    /// and appending only writes past the previous length without invalidating existing slices.
    #[inline(always)]
    pub fn push_shared(&self, x: T) {
        let len = self.len.get();
        let next = len + 1;
        assert!(next <= CAP, "mapped array exceeds its capacity of {CAP}");
        if self.pub_chunks_active && crate::allocator::zygote_routing() {
            self.write_pub(len, std::slice::from_ref(&x));
        } else {
            debug_assert!(len >= self.zygote_len);
            self.mapping.write_slice(len - self.zygote_len, std::slice::from_ref(&x));
        }
        self.len.set(next);
    }

    pub fn extend_from_slice(&mut self, xs: &[T]) {
        self.extend_from_slice_shared(xs);
    }

    pub fn extend_from_slice_shared(&self, xs: &[T]) {
        let len = self.len.get();
        let next = len.checked_add(xs.len()).expect("mapped array length overflow");
        assert!(next <= CAP, "mapped array exceeds its capacity of {CAP}");
        self.write_at(len, xs);
        self.len.set(next);
    }

    #[inline(always)]
    fn raw_slice(&self, ptr: *const T, off: usize, len: usize) -> &[T] {
        // SAFETY: caller guarantees `off..off + len` lies wholly within one initialized layer.
        unsafe { std::slice::from_raw_parts(ptr.add(off), len) }
    }

    #[cold]
    #[inline(never)]
    fn get_slow(&self, i: usize) -> &T {
        &self.slice_range(i, i + 1)[0]
    }

    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<&T> {
        if i >= self.len.get() {
            return None;
        }
        let (ptr, off) = if i < self.base_len {
            (self.base_ptr, i)
        } else if i < self.zygote_len {
            if !self.lane_pub_chunks.is_empty() && self.lane_pub_oversized.is_empty() {
                let s = i - self.base_len;
                (self.lane_pub_chunks[s >> self.pub_chunk_shift], s & self.pub_chunk_mask)
            } else {
                return Some(self.get_slow(i));
            }
        } else if !self.pub_chunks_active {
            (self.ptr as *const T, i - self.zygote_len)
        } else {
            return Some(self.get_slow(i));
        };
        Some(&self.raw_slice(ptr, off, 1)[0])
    }

    /// Pad `len` to the start of the next `pub_chunks` chunk when an upcoming contiguous slice
    /// of `count` elements would otherwise straddle a chunk boundary in the zygote publish arena.
    pub fn align_pub_chunk(&self, count: usize) {
        if count == 0 || !self.pub_chunks_active || !crate::allocator::zygote_routing() {
            return;
        }
        let clen = 1usize << self.pub_chunk_shift;
        if count > clen {
            return;
        }
        let len = self.len.get();
        let used = len - self.base_len;
        let co = used & self.pub_chunk_mask;
        if co != 0 && co + count > clen {
            let next_used = ((used >> self.pub_chunk_shift) + 1) << self.pub_chunk_shift;
            let next_len = self.base_len + next_used;
            assert!(next_len <= CAP, "mapped array exceeds its capacity of {CAP}");
            self.len.set(next_len);
        }
    }

    #[inline]
    pub fn slice_range(&self, start: usize, end: usize) -> &[T] {
        assert!(start <= end && end <= self.len.get());
        if start == end {
            return &[];
        }
        let (ptr, off) = if end <= self.base_len {
            (self.base_ptr, start)
        } else if end <= self.zygote_len && (!self.lane_pub_chunks.is_empty() || !self.lane_pub_oversized.is_empty()) {
            assert!(start >= self.base_len, "slice crosses MapVec base boundary ({start}..{end}, base={})", self.base_len);
            let s = start - self.base_len;
            let e = end - self.base_len;
            if !self.lane_pub_oversized.is_empty() {
                let pos = self.lane_pub_oversized.partition_point(|&(os, _, _)| os <= s);
                if pos > 0 {
                    let (os, buf_ptr, buf_len) = self.lane_pub_oversized[pos - 1];
                    if s < os + buf_len {
                        assert!(e <= os + buf_len, "MapVec::slice_range crosses oversized entry ({start}..{end})");
                        (buf_ptr, s - os)
                    } else {
                        let ci = s >> self.pub_chunk_shift;
                        let co = s & self.pub_chunk_mask;
                        assert_eq!((e - 1) >> self.pub_chunk_shift, ci, "MapVec::slice_range crosses pub_chunk boundary ({start}..{end})");
                        (self.lane_pub_chunks[ci], co)
                    }
                } else {
                    let ci = s >> self.pub_chunk_shift;
                    let co = s & self.pub_chunk_mask;
                    assert_eq!((e - 1) >> self.pub_chunk_shift, ci, "MapVec::slice_range crosses pub_chunk boundary ({start}..{end})");
                    (self.lane_pub_chunks[ci], co)
                }
            } else {
                let ci = s >> self.pub_chunk_shift;
                let co = s & self.pub_chunk_mask;
                assert_eq!((e - 1) >> self.pub_chunk_shift, ci, "MapVec::slice_range crosses pub_chunk boundary ({start}..{end})");
                (self.lane_pub_chunks[ci], co)
            }
        } else if self.pub_chunks_active && (crate::allocator::zygote_routing() || end <= self.zygote_len) {
            assert!(start >= self.base_len, "slice crosses MapVec base boundary ({start}..{end}, base={})", self.base_len);
            let pc = pub_read(&self.pub_chunks, self.sealed_pub);
            let s = start - self.base_len;
            let e = end - self.base_len;
            let shift = self.pub_chunk_shift;
            let mask = self.pub_chunk_mask;
            if !pc.oversized.is_empty() {
                let pos = pc.oversized.partition_point(|(os, _)| *os <= s);
                if pos > 0 {
                    let (os, buf) = &pc.oversized[pos - 1];
                    if s < os + buf.len() {
                        assert!(e <= os + buf.len(), "MapVec::slice_range crosses oversized entry ({start}..{end})");
                        (buf.as_ptr(), s - os)
                    } else {
                        let ci = s >> shift;
                        let co = s & mask;
                        assert_eq!((e - 1) >> shift, ci, "MapVec::slice_range crosses pub_chunk boundary ({start}..{end})");
                        let (ch, _) = pc.chunk_get(ci).expect("MapVec pub chunk missing");
                        (ch.as_ptr().cast::<T>(), co)
                    }
                } else {
                    let ci = s >> shift;
                    let co = s & mask;
                    assert_eq!((e - 1) >> shift, ci, "MapVec::slice_range crosses pub_chunk boundary ({start}..{end})");
                    let (ch, _) = pc.chunk_get(ci).expect("MapVec pub chunk missing");
                    (ch.as_ptr().cast::<T>(), co)
                }
            } else {
                let ci = s >> shift;
                let co = s & mask;
                assert_eq!((e - 1) >> shift, ci, "MapVec::slice_range crosses pub_chunk boundary ({start}..{end})");
                let (ch, _) = pc.chunk_get(ci).expect("MapVec pub chunk missing");
                (ch.as_ptr().cast::<T>(), co)
            }
        } else if end <= self.zygote_len {
            assert!(start >= self.base_len, "slice crosses MapVec base boundary ({start}..{end}, base={})", self.base_len);
            (self.zygote_ptr, start - self.base_len)
        } else {
            assert!(start >= self.zygote_len, "slice crosses MapVec lane boundary ({start}..{end}, frozen={})", self.zygote_len);
            (self.ptr as *const T, start - self.zygote_len)
        };
        self.raw_slice(ptr, off, end - start)
    }

    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        assert_eq!(self.zygote_len, 0, "as_slice called on lane-layered MapVec");
        self.mapping.slice(0, self.len.get())
    }

    /// Keep a prefix initialized and immutable for the lifetime of the returned view.
    pub fn publish_prefix(&self, len: usize) -> MapPrefix<T> {
        assert_eq!(self.zygote_len, 0, "publish_prefix called on lane-layered MapVec");
        assert!(len <= self.len.get());
        self.published.set(self.published.get().max(len));
        MapPrefix { mapping: self.mapping.clone(), len }
    }

    pub fn truncate(&mut self, len: usize) {
        assert!(len >= self.published.get() && len <= self.len.get(), "truncating past published prefix or length");
        self.len.set(len);
    }

    /// Replace the `i`-th value (a mapped file's page is copied on the first write).
    pub fn set(&mut self, i: usize, x: T) {
        assert!(i >= self.published.get() && i < self.len.get(), "setting published or past the end");
        self.write_at(i, std::slice::from_ref(&x));
    }
}

impl<T: Copy + 'static, const CAP: usize> Drop for MapVec<T, CAP> {
    fn drop(&mut self) {
        if self.mapping.pooled {
            let own_len = self.len.get().saturating_sub(self.zygote_len);
            let written_bytes = own_len.saturating_mul(size_of::<T>());
            if written_bytes > MAP_POOL_WARM_BYTES {
                self.mapping.release_pages(MAP_POOL_WARM_BYTES, written_bytes);
            }
        }
    }
}

impl<T: Copy + 'static, const CAP: usize> Default for MapVec<T, CAP> {
    fn default() -> Self {
        let mapping = if crate::allocator::in_module_thread() {
            MapAllocation::reserve_pooled(CAP, 0)
        } else {
            MapAllocation::reserve(CAP)
        };
        let ptr = mapping.ptr;
        Self {
            base: None, base_ptr: std::ptr::null(), base_len: 0,
            zygote: None, zygote_ptr: std::ptr::null(), zygote_len: 0,
            pub_chunks: Default::default(), sealed_pub: None,
            pub_chunks_active: false,
            pub_chunk_shift: 0,
            pub_chunk_mask: 0,
            lane_pub_chunks: Box::default(),
            lane_pub_oversized: Box::default(),
            mapping, ptr, len: Cell::new(0), published: Cell::new(0),
        }
    }
}

impl<T: Copy + 'static, const CAP: usize> std::ops::Index<usize> for MapVec<T, CAP> {
    type Output = T;
    #[inline(always)]
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("MapVec index out of bounds")
    }
}

const SLAB_PUB_CHUNK_SHIFT: usize = 11;
const SLAB_PUB_CHUNK_LEN: usize = 1 << SLAB_PUB_CHUNK_SHIFT; // 2048 elems (32 KiB for StoredNode, 8 KiB for u32)
const SLAB_PUB_CHUNK_MASK: usize = SLAB_PUB_CHUNK_LEN - 1;

/// A two-segment reserved mapping: a local segment at `0..LOCAL_CAP` that can be truncated and
/// reclaimed, and an append-only persistent segment starting at `LOCAL_CAP`, so one index space
/// covers both.
pub struct Slab<T: Copy + 'static, const LOCAL_CAP: usize> {
    base_mapping: Option<Arc<MapAllocation<T>>>,
    base_ptr: *const T,
    /// Pre-offset `base_ptr.wrapping_add(LOCAL_CAP)` for single-instruction persisted reads.
    base_pptr: *const T,
    base_plen: usize,
    zygote_mapping: Option<Arc<MapAllocation<T>>>,
    zygote_ptr: *const T,
    /// Total persistent entries frozen across `base` (0..base_plen) and `zygote` (base_plen..zygote_plen).
    zygote_plen: usize,
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    /// Active local-segment base pointer (`priv_local.as_ptr()` in zygote, `ptr` in lanes/single-process).
    local_ptr: *const T,
    /// Pre-offset `ptr.wrapping_add(LOCAL_CAP)` for single-instruction lane persisted reads.
    own_pptr: *const T,
    len: usize,
    plen: Cell<usize>,
    persistent_capacity: usize,
    /// Largest local prefix truncated since unused pages were returned to the OS.
    truncated: usize,
    /// Number of local entries frozen in `base_mapping` at `freeze_base()`.
    base_local_len: usize,
    /// Zygote-private local segment (`MADV_DONTFORK`) so transient local expressions in the zygote
    /// never dirty shared mmap pages inherited by live lanes.
    priv_local: Option<Vec<T>>,
    /// Post-base persisted entries in the zygote (`pub_arena` chunks of 128, zero writes to sealed pages).
    pub_persisted: std::cell::RefCell<PubChunks<T>>,
    /// In a view, the publisher's persisted chunks as sealed, read in place of `pub_persisted`.
    sealed_pub: Option<&'static PubChunks<T>>,
    pub_persisted_active: bool,
    /// Flat read-only chunk pointers (8 B/entry) and initialized lengths built once in `layer_for_lane` or `view`.
    lane_pub_ptrs: Box<[*const T]>,
    lane_pub_lens: Box<[u32]>,
}

/// A read-only prefix of the entries persisted at the time it was taken.
pub struct PersistedSlab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy + 'static, const LOCAL_CAP: usize> PersistedSlab<T, LOCAL_CAP> {
    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.mapping.slice(LOCAL_CAP, self.len)
    }
}

impl<T: Copy + 'static, const LOCAL_CAP: usize> Drop for Slab<T, LOCAL_CAP> {
    fn drop(&mut self) {
        if self.mapping.pooled {
            let local_bytes = self.len.saturating_mul(size_of::<T>());
            if local_bytes > SLAB_POOL_WARM_BYTES {
                self.mapping.release_pages(SLAB_POOL_WARM_BYTES, local_bytes);
            }
            let own_plen = self.plen.get().saturating_sub(self.zygote_plen);
            let pers_bytes = own_plen.saturating_mul(size_of::<T>());
            if pers_bytes > SLAB_POOL_WARM_BYTES {
                let pers_off = LOCAL_CAP.saturating_mul(size_of::<T>());
                self.mapping.release_pages(pers_off + SLAB_POOL_WARM_BYTES, pers_off + pers_bytes);
            }
        }
    }
}

impl<T: Copy + 'static, const LOCAL_CAP: usize> Slab<T, LOCAL_CAP> {
    pub fn new(persistent_capacity: usize) -> Self {
        let cap = LOCAL_CAP.checked_add(persistent_capacity).expect("slab capacity overflow");
        let mapping = if crate::allocator::in_module_thread() {
            MapAllocation::reserve_pooled(
                cap,
                LOCAL_CAP.checked_mul(size_of::<T>()).expect("slab local byte offset"),
            )
        } else {
            MapAllocation::reserve(cap)
        };
        let ptr = mapping.ptr;
        Self {
            base_mapping: None, base_ptr: std::ptr::null(), base_pptr: std::ptr::null(), base_plen: 0,
            zygote_mapping: None, zygote_ptr: std::ptr::null(), zygote_plen: 0,
            mapping, ptr, local_ptr: ptr as *const T, own_pptr: (ptr as *const T).wrapping_add(LOCAL_CAP),
            len: 0, plen: Cell::new(0), persistent_capacity, truncated: 0,
            base_local_len: 0,
            priv_local: None,
            pub_persisted: Default::default(),
            sealed_pub: None,
            pub_persisted_active: false,
            lane_pub_ptrs: Box::default(),
            lane_pub_lens: Box::default(),
        }
    }

    /// Freeze the current persisted segment as an immutable layer (`base` on first call in the
    /// zygote, `zygote` on second call in a forked lane) and switch local + new persisted entries
    /// to a fresh mapping.
    pub fn layer_for_lane(&mut self) {
        let frozen_plen = self.plen.get();
        let routing = crate::allocator::zygote_routing();
        let fresh = if routing && self.base_mapping.is_none() {
            MapAllocation::reserve(1)
        } else {
            let own_pcap = self.persistent_capacity.saturating_sub(frozen_plen).max(1);
            let cap = LOCAL_CAP.checked_add(own_pcap).expect("lane slab capacity overflow");
            MapAllocation::reserve(cap)
        };
        let fresh_ptr = fresh.ptr;
        let old = std::mem::replace(&mut self.mapping, fresh);
        let old_priv = self.priv_local.take();
        if self.len > 0 {
            let src_slice = if !routing && old_priv.is_some() {
                // `old_priv` lives in the zygote's `MADV_DONTFORK` heap; the immutable checkpoint
                // local prefix `0..self.len` is preserved in `self.base_mapping`.
                assert!(self.len <= self.base_local_len, "unrewound zygote local slab entries at fork");
                self.base_mapping.as_ref().expect("base slab mapping").slice(0, self.len)
            } else {
                old.slice(0, self.len)
            };
            if routing {
                let _priv = crate::allocator::enter_zygote_private();
                let mut pl = Vec::with_capacity(self.len.max(64));
                pl.extend_from_slice(src_slice);
                self.priv_local = Some(pl);
            } else {
                self.mapping.write_slice(0, src_slice);
            }
        } else if routing {
            let _priv = crate::allocator::enter_zygote_private();
            self.priv_local = Some(Vec::with_capacity(64));
        }
        if let Some(prev) = old_priv {
            std::mem::forget(prev);
        }
        if self.base_mapping.is_none() {
            if routing {
                let mut pp = self.pub_persisted.borrow_mut();
                pp.chunk_len = SLAB_PUB_CHUNK_LEN;
                pp.epoch = crate::allocator::publish_epoch();
                pp.active = true;
                drop(pp);
                self.pub_persisted_active = true;
            }
            self.base_ptr = old.ptr;
            self.base_pptr = (old.ptr as *const T).wrapping_add(LOCAL_CAP);
            self.base_mapping = Some(old);
            self.base_plen = frozen_plen;
            self.base_local_len = self.len;
            self.zygote_plen = frozen_plen;
        } else {
            assert!(self.zygote_mapping.is_none(), "a lane forked from a lane");
            if self.pub_persisted_active {
                let (ptrs, lens) = self.pub_persisted.borrow().flatten_ptrs_and_lens();
                self.lane_pub_ptrs = ptrs;
                self.lane_pub_lens = lens;
                self.zygote_plen = frozen_plen;
                self.pub_persisted_active = false;
                std::mem::forget(old);
            } else {
                self.zygote_ptr = old.ptr;
                self.zygote_mapping = Some(old);
                self.zygote_plen = frozen_plen;
            }
        }
        self.ptr = fresh_ptr;
        self.local_ptr = self.priv_local.as_ref().map_or(fresh_ptr as *const T, Vec::as_ptr);
        self.own_pptr = (fresh_ptr as *const T).wrapping_add(LOCAL_CAP);
        self.truncated = 0;
    }

    /// A module thread's slab over `sealed`'s persisted entries as sealed (through its mappings, or its persisted
    /// chunks as sealed in a frozen zygote's), with a copy of its local entries and a mapping of its own.
    pub fn view(sealed: &'static Self) -> Self {
        assert!(sealed.zygote_mapping.is_none() && sealed.sealed_pub.is_none(), "a view of a lane's slab");
        let plen = sealed.plen.get();
        let own_pcap = sealed.persistent_capacity.saturating_sub(plen).max(1);
        let mapping = MapAllocation::reserve_pooled(
            LOCAL_CAP.checked_add(own_pcap).expect("slab view capacity overflow"),
            LOCAL_CAP.checked_mul(size_of::<T>()).expect("slab local byte offset"),
        );
        let ptr = mapping.ptr;
        if sealed.len > 0 {
            // A zygote's local entries are in its private heap: those of the checkpoint are in the base mapping.
            let local = if sealed.priv_local.is_some() {
                assert!(sealed.len <= sealed.base_local_len, "unrewound zygote local slab entries at the seal");
                sealed.base_mapping.as_ref().expect("base slab mapping").slice(0, sealed.len)
            } else {
                sealed.mapping.slice(0, sealed.len)
            };
            mapping.write_slice(0, local);
        }
        // The `Arc` clones below write the mappings' counts: atomic, to become `&'static` borrows with the read-only base.
        let (base_mapping, base_ptr, base_plen, zygote_mapping, zygote_ptr, sealed_pub, lane_pub_ptrs, lane_pub_lens) = if sealed.pub_persisted_active {
            let chunks = crate::generation::sealed_ref(&sealed.pub_persisted);
            let (ptrs, lens) = chunks.flatten_ptrs_and_lens();
            (sealed.base_mapping.clone(), sealed.base_ptr, sealed.base_plen, None, std::ptr::null(), Some(chunks), ptrs, lens)
        } else {
            match &sealed.base_mapping {
                None => (Some(sealed.mapping.clone()), sealed.mapping.ptr as *const T, plen, None, std::ptr::null(), None, Box::default(), Box::default()),
                Some(b) => (Some(b.clone()), sealed.base_ptr, sealed.base_plen, Some(sealed.mapping.clone()), sealed.ptr as *const T, None, Box::default(), Box::default()),
            }
        };
        let base_pptr = base_ptr.wrapping_add(LOCAL_CAP);
        let local_ptr = ptr as *const T;
        let own_pptr = (ptr as *const T).wrapping_add(LOCAL_CAP);
        Self {
            base_mapping, base_ptr, base_pptr, base_plen, zygote_mapping, zygote_ptr, zygote_plen: plen,
            mapping, ptr, local_ptr, own_pptr, len: sealed.len, plen: Cell::new(plen), persistent_capacity: sealed.persistent_capacity,
            truncated: 0, base_local_len: sealed.base_local_len, priv_local: None,
            pub_persisted: Default::default(), sealed_pub, pub_persisted_active: false,
            lane_pub_ptrs, lane_pub_lens,
        }
    }

    #[inline(always)]
    pub fn base_plen(&self) -> usize {
        self.zygote_plen
    }

    #[inline(always)]
    fn slice(&self, start: usize, len: usize) -> &[T] {
        self.mapping.slice(start, len)
    }

    #[inline(always)]
    fn write_one(&self, idx: usize, x: T) {
        self.mapping.write_slice(idx, std::slice::from_ref(&x));
    }

    #[inline(always)]
    fn raw_slice(&self, ptr: *const T, off: usize, len: usize) -> &[T] {
        // SAFETY: caller guarantees `off..off + len` lies wholly within one initialized segment.
        unsafe { std::slice::from_raw_parts(ptr.add(off), len) }
    }

    #[cold]
    #[inline(never)]
    fn persisted_at_slow(&self, from: usize) -> &T {
        &self.persisted_from(from)[0]
    }

    #[inline(always)]
    pub fn persisted_at(&self, from: usize) -> &T {
        debug_assert!(from < self.plen.get());
        if from < self.base_plen {
            return &self.raw_slice(self.base_pptr, from, 1)[0];
        }
        if from < self.zygote_plen {
            if !self.lane_pub_ptrs.is_empty() {
                let idx = from - self.base_plen;
                return &self.raw_slice(self.lane_pub_ptrs[idx >> SLAB_PUB_CHUNK_SHIFT], idx & SLAB_PUB_CHUNK_MASK, 1)[0];
            }
            if !self.pub_persisted_active {
                return &self.raw_slice(self.zygote_ptr, LOCAL_CAP + (from - self.base_plen), 1)[0];
            }
            return self.persisted_at_slow(from);
        }
        if !self.pub_persisted_active {
            return &self.raw_slice(self.own_pptr, from - self.zygote_plen, 1)[0];
        }
        self.persisted_at_slow(from)
    }

    #[inline(always)]
    pub fn at(&self, i: usize) -> &T {
        debug_assert!(i < self.len || (i >= LOCAL_CAP && i < LOCAL_CAP + self.plen.get()));
        if i < LOCAL_CAP {
            return &self.raw_slice(self.local_ptr, i, 1)[0];
        }
        self.persisted_at(i - LOCAL_CAP)
    }

    pub fn len(&self) -> usize {
        self.len
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    #[inline(always)]
    pub fn plen(&self) -> usize {
        self.plen.get()
    }

    #[inline(always)]
    pub fn persistent_capacity(&self) -> usize {
        self.persistent_capacity
    }

    #[inline(always)]
    pub fn push(&mut self, x: T) {
        assert!(self.len < LOCAL_CAP, "a declaration made more than {LOCAL_CAP} terms");
        if let Some(pl) = &mut self.priv_local {
            let _priv = crate::allocator::enter_zygote_private();
            pl.push(x);
            self.local_ptr = pl.as_ptr();
            self.len += 1;
            return;
        }
        self.write_one(self.len, x);
        self.len += 1;
    }

    pub fn truncate(&mut self, n: usize) {
        self.truncated = self.truncated.max(self.len);
        self.len = self.len.min(n);
        if let Some(pl) = &mut self.priv_local {
            pl.truncate(self.len);
        }
    }

    pub fn release_unused(&mut self) -> usize {
        if self.priv_local.is_some() {
            return 0;
        }
        let size = size_of::<T>();
        // Keep a small reusable prefix; persistent entries live beyond the local address range.
        let min_byte = (self.len * size).max(1 << 20);
        let end_byte = self.truncated * size;
        let page = self.mapping.release_pages(min_byte, end_byte);
        self.truncated = self.len;
        page
    }

    #[inline(always)]
    pub fn local(&self) -> &[T] {
        if let Some(pl) = &self.priv_local {
            return pl.as_slice();
        }
        self.slice(0, self.len)
    }

    #[inline(always)]
    pub fn persisted(&self) -> &[T] {
        assert_eq!(self.zygote_plen, 0, "persisted() called on lane-layered Slab");
        self.slice(LOCAL_CAP, self.plen.get())
    }

    #[inline(always)]
    pub fn own_persisted(&self) -> &[T] {
        self.slice(LOCAL_CAP, self.plen.get() - self.zygote_plen)
    }

    /// A slice covering persisted entries starting at global persisted index `from`, lying wholly in
    /// one segment (`base`, `zygote`, or `own`).
    #[inline]
    pub fn persisted_from(&self, from: usize) -> &[T] {
        let plen = self.plen.get();
        if from >= plen {
            return &[];
        }
        let (ptr, off, len) = if from < self.base_plen {
            (self.base_ptr, LOCAL_CAP + from, self.base_plen - from)
        } else if from < self.zygote_plen {
            if !self.lane_pub_ptrs.is_empty() {
                let idx = from - self.base_plen;
                let ci = idx >> SLAB_PUB_CHUNK_SHIFT;
                let co = idx & SLAB_PUB_CHUNK_MASK;
                let Some(&ch_ptr) = self.lane_pub_ptrs.get(ci) else {
                    return &[];
                };
                let init_end = self.lane_pub_lens[ci];
                let chunk_end = (ci << SLAB_PUB_CHUNK_SHIFT) + init_end as usize;
                let end = (self.zygote_plen - self.base_plen).min(chunk_end);
                if idx >= end {
                    return &[];
                }
                (ch_ptr, co, end - idx)
            } else if self.pub_persisted_active {
                let pp = pub_read(&self.pub_persisted, self.sealed_pub);
                let idx = from - self.base_plen;
                let ci = idx >> SLAB_PUB_CHUNK_SHIFT;
                let co = idx & SLAB_PUB_CHUNK_MASK;
                let Some((ch, init_end)) = pp.chunk_get(ci) else {
                    return &[];
                };
                let chunk_end = (ci << SLAB_PUB_CHUNK_SHIFT) + init_end;
                let end = (self.zygote_plen - self.base_plen).min(chunk_end);
                if idx >= end {
                    return &[];
                }
                (ch.as_ptr().cast::<T>(), co, end - idx)
            } else {
                (self.zygote_ptr, LOCAL_CAP + (from - self.base_plen), self.zygote_plen - from)
            }
        } else if self.pub_persisted_active && crate::allocator::zygote_routing() {
            let pp = pub_read(&self.pub_persisted, self.sealed_pub);
            let idx = from - self.base_plen;
            let ci = idx >> SLAB_PUB_CHUNK_SHIFT;
            let co = idx & SLAB_PUB_CHUNK_MASK;
            let Some((ch, init_end)) = pp.chunk_get(ci) else {
                return &[];
            };
            let chunk_end = (ci << SLAB_PUB_CHUNK_SHIFT) + init_end;
            let end = (plen - self.base_plen).min(chunk_end);
            if idx >= end {
                return &[];
            }
            (ch.as_ptr().cast::<T>(), co, end - idx)
        } else {
            (self.ptr as *const T, LOCAL_CAP + (from - self.zygote_plen), plen - from)
        };
        self.raw_slice(ptr, off, len)
    }

    pub fn persisted_prefix(&self) -> PersistedSlab<T, LOCAL_CAP> {
        assert_eq!(self.zygote_plen, 0, "persisted_prefix() called on lane-layered Slab");
        PersistedSlab { mapping: self.mapping.clone(), len: self.plen.get() }
    }

    pub fn persist(&mut self, x: T) {
        self.persist_shared(x);
    }

    /// Advance `plen` to the next multiple of `align` past `zygote_plen` without writing to the
    /// preceding page, so post-fork zygote persists land on fresh pages.
    pub fn align_persisted(&self, align: usize) {
        let plen = self.plen.get();
        let rel = plen - self.base_plen;
        let rem = rel % align;
        if rem != 0 {
            let next = plen + (align - rem);
            assert!(next <= self.persistent_capacity, "persistent slab full on epoch align");
            self.plen.set(next);
        }
    }

    #[cold]
    fn persist_pub(&self, p: usize, x: T) {
        let _shared = crate::allocator::enter_zygote_shared();
        let cur = crate::allocator::publish_epoch();
        let mut pp = self.pub_persisted.borrow_mut();
        let idx = p - self.base_plen;
        let ci = idx >> SLAB_PUB_CHUNK_SHIFT;
        let co = idx & SLAB_PUB_CHUNK_MASK;
        if pp.epoch < cur {
            pp.advance_epoch(cur, ci, co);
        }
        pp.write_elem(ci, co, x);
    }

    /// Append `x` to the persistent segment through `&self`. Sound because the slab is a fixed
    /// mmap reservation and writes occur strictly past `LOCAL_CAP + (plen - zygote_plen)`.
    #[inline(always)]
    pub fn persist_shared(&self, x: T) {
        let plen = self.plen.get();
        debug_assert!(plen < self.persistent_capacity);
        if self.pub_persisted_active && crate::allocator::zygote_routing() {
            self.persist_pub(plen, x);
            self.plen.set(plen + 1);
            return;
        }
        self.write_one(LOCAL_CAP + (plen - self.zygote_plen), x);
        self.plen.set(plen + 1);
    }
}

const ZYGOTE_STR_CHUNK_SHIFT: usize = 6;
const ZYGOTE_STR_CHUNK_LEN: usize = 1 << ZYGOTE_STR_CHUNK_SHIFT;
const ZYGOTE_STR_CHUNK_MASK: usize = ZYGOTE_STR_CHUNK_LEN - 1;

#[derive(Default)]
struct ZygoteStrs {
    chunks: Vec<&'static [&'static str]>,
    chunks_epoch: u64,
    tail: Vec<&'static str>,
}

impl ZygoteStrs {
    #[inline(always)]
    fn len(&self) -> usize {
        (self.chunks.len() << ZYGOTE_STR_CHUNK_SHIFT) + self.tail.len()
    }

    #[inline(always)]
    fn get(&self, i: usize) -> &'static str {
        let c = i >> ZYGOTE_STR_CHUNK_SHIFT;
        if c < self.chunks.len() {
            self.chunks[c][i & ZYGOTE_STR_CHUNK_MASK]
        } else {
            self.tail[i & ZYGOTE_STR_CHUNK_MASK]
        }
    }

    fn ensure_epoch(&mut self) {
        if self.tail.capacity() > 0 {
            let mut fresh = {
                let _eph = crate::allocator::enter_zygote_ephemeral();
                Vec::with_capacity(ZYGOTE_STR_CHUNK_LEN)
            };
            fresh.extend_from_slice(&self.tail);
            let old = std::mem::replace(&mut self.tail, fresh);
            let old_ptr = old.as_ptr() as usize;
            let old_bytes = old.capacity() * std::mem::size_of::<&'static str>();
            std::mem::forget(old);
            crate::allocator::retire_published_generation(old_ptr, old_bytes, true);
        }
    }

    #[inline]
    fn push(&mut self, s: &'static str, cur_epoch: u64) {
        if self.tail.capacity() == 0 {
            let _eph = crate::allocator::enter_zygote_ephemeral();
            self.tail = Vec::with_capacity(ZYGOTE_STR_CHUNK_LEN);
        }
        self.tail.push(s);
        if self.tail.len() == ZYGOTE_STR_CHUNK_LEN {
            let old_tail = std::mem::take(&mut self.tail);
            let full: &'static [&'static str] = {
                let _dense = crate::allocator::enter_zygote_dense();
                let mut v = Vec::with_capacity(ZYGOTE_STR_CHUNK_LEN);
                v.extend_from_slice(&old_tail);
                Box::leak(v.into_boxed_slice())
            };
            let old_tail_ptr = old_tail.as_ptr() as usize;
            let old_tail_bytes = old_tail.capacity() * std::mem::size_of::<&'static str>();
            std::mem::forget(old_tail);
            crate::allocator::retire_published_generation(old_tail_ptr, old_tail_bytes, true);
            if self.chunks_epoch < cur_epoch {
                if self.chunks.capacity() > 0 {
                    let cap = self.chunks.len() + 1;
                    let mut fresh = {
                        let _ded = crate::allocator::enter_zygote_dedicated_pages();
                        Vec::with_capacity(cap)
                    };
                    fresh.extend_from_slice(&self.chunks);
                    let old = std::mem::replace(&mut self.chunks, fresh);
                    let old_ptr = old.as_ptr() as usize;
                    let old_bytes = old.capacity() * std::mem::size_of::<&'static [&'static str]>();
                    std::mem::forget(old);
                    crate::allocator::retire_published_generation(old_ptr, old_bytes, true);
                }
                self.chunks_epoch = cur_epoch;
            } else if self.chunks.len() == self.chunks.capacity() {
                let cap = (self.chunks.len() * 2).max(4);
                let mut fresh = {
                    let _ded = crate::allocator::enter_zygote_dedicated_pages();
                    Vec::with_capacity(cap)
                };
                fresh.extend_from_slice(&self.chunks);
                let old = std::mem::replace(&mut self.chunks, fresh);
                let old_ptr = old.as_ptr() as usize;
                let old_bytes = old.capacity() * std::mem::size_of::<&'static [&'static str]>();
                std::mem::forget(old);
                crate::allocator::retire_published_generation(old_ptr, old_bytes, true);
            }
            self.chunks.push(full);
        }
    }
}

/// An append-only UTF-8 string table backed by [`MapVec`] byte and end-offset arrays.
#[derive(Default)]
pub struct StrTable {
    bytes: MapVec<u8>,
    ends: MapVec<u32>,
    zygote_active: bool,
    zygote_base: usize,
    zygote_strs: std::cell::RefCell<ZygoteStrs>,
    zygote_epoch: Cell<u64>,
    lane_base: usize,
    /// Lane-private immutable copy of `zygote_strs` directory built once in `layer_for_lane` (zero `RefCell`).
    lane_zygote_chunks: Box<[&'static [&'static str]]>,
    lane_zygote_tail: Box<[&'static str]>,
    lane_strs: std::cell::RefCell<Vec<&'static str>>,
    /// In a view, the publisher's strings after `zygote_base` as sealed, read in place of `zygote_strs`.
    sealed_strs: Option<&'static ZygoteStrs>,
}

/// A read-only published snapshot of a [`StrTable`].
#[derive(Clone)]
pub struct PublishedStrTable {
    bytes: MapPrefix<u8>,
    ends: MapPrefix<u32>,
}

fn validate_str_table(bytes: &[u8], ends: &[u32]) {
    let mut prev = 0usize;
    for &end in ends {
        let end = end as usize;
        assert!(end >= prev && end <= bytes.len(), "bad string table offsets: {prev}..{end} in {}", bytes.len());
        assert!(std::str::from_utf8(&bytes[prev..end]).is_ok(), "non-UTF-8 string table entry");
        prev = end;
    }
}

#[inline(always)]
fn unchecked_entry<'a>(bytes: &'a [u8], ends: &[u32], id: u32) -> &'a str {
    let start = if id == 0 { 0 } else { ends[id as usize - 1] };
    let range = start as usize..ends[id as usize] as usize;
    // SAFETY: every entry in `StrTable` / `PublishedStrTable` is either pushed from `&str` or validated by
    // `validate_str_table` on load.
    unsafe { std::str::from_utf8_unchecked(&bytes[range]) }
}

impl StrTable {
    /// Load a string table from `bytes_path` and `ends_path`, validating UTF-8 and offset monotonicity once.
    pub fn of_files(bytes_path: &Path, ends_path: &Path) -> Self {
        let bytes = MapVec::of_file(bytes_path);
        let ends = MapVec::of_file(ends_path);
        validate_str_table(bytes.as_slice(), ends.as_slice());
        Self {
            bytes, ends,
            zygote_active: false, zygote_base: 0,
            zygote_strs: Default::default(), zygote_epoch: Cell::new(0),
            lane_base: 0, lane_zygote_chunks: Box::default(), lane_zygote_tail: Box::default(),
            lane_strs: Default::default(), sealed_strs: None,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        if self.zygote_active {
            if self.lane_base > 0 {
                self.lane_base + self.lane_strs.borrow().len()
            } else {
                self.zygote_base + self.zygote_strs.borrow().len()
            }
        } else {
            self.ends.len()
        }
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len() == 0
    }

    pub fn layer_for_lane(&mut self) {
        if !self.zygote_active && crate::allocator::zygote_routing() {
            self.zygote_active = true;
            self.zygote_base = self.ends.len();
            self.zygote_epoch.set(crate::allocator::publish_epoch());
            return;
        }
        if self.zygote_active {
            {
                let zs = self.zygote_strs.borrow();
                self.lane_base = self.zygote_base + zs.len();
                self.lane_zygote_chunks = zs.chunks.as_slice().into();
                self.lane_zygote_tail = zs.tail.as_slice().into();
            }
            let old = std::mem::take(&mut *self.lane_strs.borrow_mut());
            std::mem::forget(old);
            return;
        }
        self.bytes.layer_for_lane();
        self.ends.layer_for_lane();
    }

    /// A module thread's table over `sealed`'s strings as sealed, adding strings of its own.
    pub fn view(sealed: &'static Self) -> Self {
        assert_eq!(sealed.lane_base, 0, "a view of a lane's string table");
        let (lane_base, sealed_strs, lane_zygote_chunks, lane_zygote_tail) = if sealed.zygote_active {
            let z = crate::generation::sealed_ref(&sealed.zygote_strs);
            let lane_base = sealed.zygote_base + z.len();
            assert!(lane_base > 0, "a view of an empty zygote string table");
            (lane_base, Some(z), z.chunks.as_slice().into(), z.tail.as_slice().into())
        } else {
            (0, None, Box::default(), Box::default())
        };
        Self {
            bytes: if sealed.zygote_active { MapVec::view_frozen_base(&sealed.bytes) } else { MapVec::view(&sealed.bytes) },
            ends: if sealed.zygote_active { MapVec::view_frozen_base(&sealed.ends) } else { MapVec::view(&sealed.ends) },
            zygote_active: sealed.zygote_active,
            zygote_base: sealed.zygote_base,
            zygote_strs: Default::default(),
            zygote_epoch: Cell::new(sealed.zygote_epoch.get()),
            lane_base,
            lane_zygote_chunks,
            lane_zygote_tail,
            lane_strs: Default::default(),
            sealed_strs,
        }
    }

    #[inline(always)]
    #[cold]
    #[inline(never)]
    fn get_zygote(&self, i: usize) -> &str {
        if self.lane_base > 0 {
            if i >= self.lane_base {
                return self.lane_strs.borrow()[i - self.lane_base];
            }
            let j = i - self.zygote_base;
            let c = j >> ZYGOTE_STR_CHUNK_SHIFT;
            return if c < self.lane_zygote_chunks.len() {
                self.lane_zygote_chunks[c][j & ZYGOTE_STR_CHUNK_MASK]
            } else {
                self.lane_zygote_tail[j & ZYGOTE_STR_CHUNK_MASK]
            };
        }
        match self.sealed_strs {
            Some(z) => z.get(i - self.zygote_base),
            None => self.zygote_strs.borrow().get(i - self.zygote_base),
        }
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> &str {
        let i = id as usize;
        if self.zygote_active {
            if i < self.zygote_base {
                return unchecked_entry(self.bytes.as_slice(), self.ends.as_slice(), id);
            }
            return self.get_zygote(i);
        }
        let start = if id == 0 { 0 } else { self.ends[i - 1] } as usize;
        let end = self.ends[i] as usize;
        let bytes = self.bytes.slice_range(start, end);
        // SAFETY: every entry in `StrTable` is pushed from `&str` or validated on load.
        unsafe { std::str::from_utf8_unchecked(bytes) }
    }

    /// Append `s` and return its new id.
    #[inline]
    pub fn push(&self, s: &str) -> u32 {
        if self.zygote_active {
            if crate::allocator::zygote_routing() {
                let _shared = crate::allocator::enter_zygote_shared();
                let cur = crate::allocator::publish_epoch();
                let mut v = self.zygote_strs.borrow_mut();
                if self.zygote_epoch.get() < cur {
                    v.ensure_epoch();
                    self.zygote_epoch.set(cur);
                }
                let id = (self.zygote_base + v.len()) as u32;
                let leaked: &'static str = Box::leak(Box::<str>::from(s));
                v.push(leaked, cur);
                return id;
            }
            let mut v = self.lane_strs.borrow_mut();
            let id = (self.lane_base + v.len()) as u32;
            let leaked: &'static str = Box::leak(Box::<str>::from(s));
            v.push(leaked);
            return id;
        }
        let id = self.ends.len() as u32;
        self.bytes.extend_from_slice_shared(s.as_bytes());
        let end = u32::try_from(self.bytes.len()).expect("string table byte length fits in u32");
        self.ends.push_shared(end);
        id
    }

    pub fn bytes(&self) -> &[u8] {
        self.bytes.as_slice()
    }

    pub fn ends(&self) -> &[u32] {
        self.ends.as_slice()
    }

    pub fn truncate(&mut self, len: usize) {
        let byte_len = if len == 0 { 0 } else { self.ends[len - 1] as usize };
        self.bytes.truncate(byte_len);
        self.ends.truncate(len);
    }

    pub fn publish_prefix(&self) -> PublishedStrTable {
        let ends = self.ends.publish_prefix(self.ends.len());
        let bytes = self.bytes.publish_prefix(self.bytes.len());
        PublishedStrTable { bytes, ends }
    }
}

impl PublishedStrTable {
    #[inline(always)]
    pub fn get(&self, id: u32) -> &str {
        unchecked_entry(self.bytes.as_slice(), self.ends.as_slice(), id)
    }
}

/// Back each 2 MiB range of this process's anonymous base (mimalloc arenas `[anon:mimalloc]` and unnamed `MapVec` /
/// `Slab` mappings) that is nearly all resident with a huge page, once before the first fork: the fork copies one PMD
/// entry where it would copy 512 PTEs, and the forked process clears one when it exits. Ranges with absent pages stay
/// as they are so collapsing them does not make sparse holes resident.
pub fn collapse_heap() {
    // Once, before the first fork: a range collapsed later is copied while the children forked before map its old pages.
    static ONCE: Once = Once::new();
    if ONCE.is_completed() {
        return;
    }
    ONCE.call_once(|| ());
    const PAGE: usize = 4096;
    const HUGE: usize = 2 << 20;
    const PAGES: usize = HUGE / PAGE;
    /// The resident pages of a range it takes to collapse it.
    const FULL: usize = PAGES - PAGES / 16;
    /// `MADV_COLLAPSE` (Linux 6.1).
    const MADV_COLLAPSE: libc::c_int = 25;
    let smaps = std::fs::read_to_string("/proc/self/smaps").expect("/proc/self/smaps");
    let pagemap = File::open("/proc/self/pagemap").expect("/proc/self/pagemap");
    let mut entries = vec![0u8; PAGES * 8];
    let mut head_entries = Vec::new();
    let mut candidates: Vec<(usize, usize, usize, usize)> = Vec::new();
    let mut cur: Option<(usize, usize, usize, usize)> = None;
    for line in smaps.lines() {
        if let Some((range, rest)) = line.split_once(' ')
            && let Some((a, b)) = range.split_once('-')
            && !a.is_empty()
            && a.bytes().all(|c| c.is_ascii_hexdigit())
            && !b.is_empty()
            && b.bytes().all(|c| c.is_ascii_hexdigit())
        {
            if let Some(vma) = cur.take() {
                candidates.push(vma);
            }
            let mut parts = rest.split_whitespace();
            let perms = parts.next().unwrap_or("");
            let _offset = parts.next();
            let _dev = parts.next();
            let _inode = parts.next();
            let path = parts.next().unwrap_or("");
            if perms == "rw-p" && (path.is_empty() || path == "[anon:mimalloc]")
                && let (Ok(a), Ok(b)) = (usize::from_str_radix(a, 16), usize::from_str_radix(b, 16))
                && b.saturating_sub(a) >= HUGE
            {
                cur = Some((a, b, 0, 0));
            }
        } else if let Some((_, _, rss_kib, anon_huge_kib)) = &mut cur {
            if let Some(v) = line.strip_prefix("Rss:") {
                if let Some(n) = v.split_whitespace().next().and_then(|s| s.parse::<usize>().ok()) {
                    *rss_kib = n;
                }
            } else if let Some(v) = line.strip_prefix("AnonHugePages:") {
                if let Some(n) = v.split_whitespace().next().and_then(|s| s.parse::<usize>().ok()) {
                    *anon_huge_kib = n;
                }
            }
        }
    }
    if let Some(vma) = cur.take() {
        candidates.push(vma);
    }
    for (a, b, rss_kib, anon_huge_kib) in candidates {
        if rss_kib < FULL * 4 || rss_kib.saturating_sub(anon_huge_kib) < FULL * 4 {
            continue;
        }
        let mut remaining_pages = rss_kib / 4;
        let mut at = a.next_multiple_of(HUGE);
        if at > a && at <= b {
            let head_pages = (at - a) / PAGE;
            head_entries.resize(head_pages * 8, 0);
            if pagemap.read_exact_at(&mut head_entries, (a / PAGE * 8) as u64).is_ok() {
                let head_res = head_entries.chunks_exact(8)
                    .filter(|e| u64::from_le_bytes((*e).try_into().unwrap()) >> 63 == 1)
                    .count();
                remaining_pages = remaining_pages.saturating_sub(head_res);
            }
        }
        while at + HUGE <= b && remaining_pages >= FULL {
            if pagemap.read_exact_at(&mut entries, (at / PAGE * 8) as u64).is_err() {
                break;
            }
            let resident = entries.chunks_exact(8).filter(|e| u64::from_le_bytes((*e).try_into().unwrap()) >> 63 == 1).count();
            remaining_pages = remaining_pages.saturating_sub(resident);
            // A range the kernel cannot collapse now (its pages pinned, or no huge page free) stays as it is.
            if resident >= FULL {
                // SAFETY: `at..at + HUGE` is a 2 MiB-aligned anonymous mapping from `/proc/self/smaps`;
                // `MADV_COLLAPSE` only changes page table backing without altering bytes.
                unsafe {
                    libc::madvise(at as *mut libc::c_void, HUGE, MADV_COLLAPSE);
                }
            }
            at += HUGE;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn slab_reclamation_preserves_live_partial_pages_and_persisted_terms() {
        const LOCAL_CAP: usize = 1 << 24;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(1);
        let count = (4 << 20) / 8;
        let kept = (2 << 20) / 8 + 3;
        for i in 0..count {
            slab.push(i as u64 + 1);
        }
        slab.persist(0x123456789);
        slab.truncate(kept);
        let page = slab.release_unused();
        for i in 0..kept {
            assert_eq!(*slab.at(i), i as u64 + 1);
        }
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
        let discarded = (kept * 8).div_ceil(page) * page / 8;
        // The discarded page remains mapped and is demand-zero memory.
        assert_eq!(slab.mapping.slice(discarded, 1)[0], 0);
        for i in kept..count {
            slab.push(i as u64 + 2);
        }
        slab.release_unused();
        for i in kept..count {
            assert_eq!(*slab.at(i), i as u64 + 2);
        }
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
    }

    #[test]
    fn pub_chunks_oversized_slice_and_slab_initialized_extent() {
        // Test Finding #11: MapVec pub_chunks handles slices longer than chunk_len (e.g. 1,025 u32s).
        let mut mv = MapVec::<u32>::default();
        mv.extend_from_slice(&[10, 20, 30]);
        {
            let mut pc = mv.pub_chunks.borrow_mut();
            pc.chunk_len = 1024;
            pc.active = true;
            drop(pc);
            mv.pub_chunks_active = true;
            mv.pub_chunk_shift = 10;
            mv.pub_chunk_mask = 1023;
            mv.base_ptr = mv.mapping.ptr;
            mv.base = Some(mv.mapping.clone());
            mv.base_len = 3;
            mv.zygote_len = 3;
        }
        // Directly exercise `write_pub_with_epoch` + `slice_range` with normal entries before and
        // after an oversized slice whose ending offset mod chunk_len (5) is smaller than chunk 0's
        // extent (100), across an epoch boundary (regression for Astra Finding #11 re-check).
        let s0 = mv.len();
        let prefix_small: Vec<u32> = (0..100u32).map(|i| 1000 + i).collect();
        mv.write_pub_with_epoch(s0, &prefix_small, 1);
        mv.len.set(s0 + prefix_small.len());
        // 1953 elements: 100 + 1953 = 2053 = 2 * 1024 + 5 (rem = 5 < 100).
        let big: Vec<u32> = (0..1953u32).map(|i| i * 3 + 7).collect();
        let s1 = mv.len();
        mv.write_pub_with_epoch(s1, &big, 1);
        mv.len.set(s1 + big.len());
        // Advance epoch to 2 so the epoch-copy path runs with `rem = 5 < chunk0.used = 100`.
        let s2 = mv.len();
        mv.write_pub_with_epoch(s2, &[99, 100], 2);
        mv.len.set(s2 + 2);
        mv.zygote_len = mv.len();
        assert_eq!(mv.slice_range(0, 3), &[10, 20, 30]);
        assert_eq!(mv.slice_range(s0, s0 + prefix_small.len()), prefix_small.as_slice());
        assert_eq!(mv.slice_range(s1, s1 + big.len()), big.as_slice());
        assert_eq!(mv.slice_range(s1 + 500, s1 + 505), &big[500..505]);
        assert_eq!(*mv.get(s1 + 1952).unwrap(), big[1952]);
        assert_eq!(mv.slice_range(s2, s2 + 2), &[99, 100]);
        // Also exercise lane-flattened pub_chunks lookup (with oversized entries).
        mv.layer_for_lane();
        assert!(!mv.lane_pub_chunks.is_empty());
        assert_eq!(mv.slice_range(0, 3), &[10, 20, 30]);
        assert_eq!(mv.slice_range(s0, s0 + prefix_small.len()), prefix_small.as_slice());
        assert_eq!(mv.slice_range(s1, s1 + big.len()), big.as_slice());
        assert_eq!(mv.slice_range(s1 + 500, s1 + 505), &big[500..505]);
        assert_eq!(mv.slice_range(s2, s2 + 2), &[99, 100]);

        // Test Finding #10: Slab::persisted_from exposes only initialized elements, not chunk-aligned padding.
        const LOCAL_CAP: usize = 64;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(4096);
        {
            let mut pp = slab.pub_persisted.borrow_mut();
            pp.chunk_len = SLAB_PUB_CHUNK_LEN;
            pp.active = true;
        }
        slab.pub_persisted_active = true;
        slab.base_plen = 0;
        // Write 3 entries in chunk 0, then align to SLAB_PUB_CHUNK_LEN, then write 2 entries in chunk 1.
        for i in 0..3u64 {
            let p = slab.plen.get();
            slab.persist_pub(p, 100 + i);
            slab.plen.set(p + 1);
        }
        slab.align_persisted(SLAB_PUB_CHUNK_LEN);
        assert_eq!(slab.plen(), SLAB_PUB_CHUNK_LEN);
        for i in 0..2u64 {
            let p = slab.plen.get();
            slab.persist_pub(p, 200 + i);
            slab.plen.set(p + 1);
        }
        slab.zygote_plen = slab.plen();
        assert_eq!(slab.persisted_from(0), &[100, 101, 102]);
        assert_eq!(slab.persisted_from(1), &[101, 102]);
        assert_eq!(slab.persisted_from(3), &[]);
        assert_eq!(slab.persisted_from(SLAB_PUB_CHUNK_LEN), &[200, 201]);
        // Also exercise lane-flattened pub_persisted lookup.
        slab.base_mapping = Some(slab.mapping.clone());
        slab.layer_for_lane();
        assert!(!slab.lane_pub_ptrs.is_empty());
        assert_eq!(slab.persisted_from(0), &[100, 101, 102]);
        assert_eq!(slab.persisted_from(1), &[101, 102]);
        assert_eq!(slab.persisted_from(3), &[]);
        assert_eq!(slab.persisted_from(SLAB_PUB_CHUNK_LEN), &[200, 201]);
    }

    #[test]
    fn pub_chunks_three_level_tree_spans_multiple_l0_and_epochs() {
        let mut mv = MapVec::<u32>::default();
        mv.extend_from_slice(&[1, 2]);
        {
            let mut pc = mv.pub_chunks.borrow_mut();
            pc.chunk_len = 4; // small chunk so 4,500 elems cross 1,125 chunks (> 1 L0 block of 1,024 chunks)
            pc.active = true;
            drop(pc);
            mv.pub_chunks_active = true;
            mv.pub_chunk_shift = 2;
            mv.pub_chunk_mask = 3;
            mv.base_ptr = mv.mapping.ptr;
            mv.base = Some(mv.mapping.clone());
            mv.base_len = 2;
            mv.zygote_len = 2;
        }
        let mut expected = vec![1u32, 2u32];
        for epoch in 1u64..=1500 {
            let s = mv.len();
            let batch = [(epoch as u32) * 10 + 1, (epoch as u32) * 10 + 2, (epoch as u32) * 10 + 3];
            mv.write_pub_with_epoch(s, &batch, epoch);
            mv.len.set(s + batch.len());
            expected.extend_from_slice(&batch);
        }
        mv.zygote_len = mv.len();
        assert_eq!(mv.len(), expected.len());
        for (i, &want) in expected.iter().enumerate() {
            assert_eq!(*mv.get(i).unwrap(), want, "mismatch at index {i}");
        }
        mv.layer_for_lane();
        assert_eq!(mv.lane_pub_chunks.len(), 1125);
        for (i, &want) in expected.iter().enumerate() {
            assert_eq!(*mv.get(i).unwrap(), want, "lane mismatch at index {i}");
        }
    }
}
