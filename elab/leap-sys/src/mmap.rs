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
    append_handle: usize,
    append_elem_off: usize,
    pooled: bool,
    pool_tag: usize,
}

// SAFETY: owning a reservation confers no access. An array or slab writes its own cells,
// and a published prefix or read-only file mapping only borrows immutable initialized cells.
unsafe impl<T: Copy + Send> Send for MapAllocation<T> {}
unsafe impl<T: Copy + Sync> Sync for MapAllocation<T> {}

impl<T: Copy> Drop for MapAllocation<T> {
    fn drop(&mut self) {
        if self.append_handle != 0 {
            crate::allocator::leap_allocator_unregister_append_region(self.append_handle);
        }
        if self.bytes > 0 {
            if self.pooled && self.file.is_none() && self.append_handle == 0 {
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
    fn reserve_raw(cap: usize) -> Self {
        let bytes = cap.checked_mul(size_of::<T>()).expect("mapped array size");
        let p = reserve_raw_bytes(bytes);
        Self { ptr: p.cast(), bytes, file: None, append_handle: 0, append_elem_off: 0, pooled: false, pool_tag: 0 }
    }

    fn reserve(cap: usize) -> Arc<Self> {
        Arc::new(Self::reserve_raw(cap))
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
        Arc::new(Self { ptr: p.cast(), bytes, file: None, append_handle: 0, append_elem_off: 0, pooled: true, pool_tag })
    }

    /// Reserve a contiguous anonymous private mapping registered as a page-sealed zygote append
    /// region (excluded from `write_watch` only beyond `sealed_end`, `MADV_NOHUGEPAGE`).
    fn reserve_append(cap: usize) -> Arc<Self> {
        let mut alloc = Self::reserve_raw(cap);
        let lo = alloc.ptr as usize;
        let hi = lo + alloc.bytes;
        alloc.append_handle = crate::allocator::leap_allocator_register_append_region(lo, hi);
        let _shared = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_shared);
        Arc::new(alloc)
    }

    /// Register an existing uniquely-owned anonymous mapping as a page-sealed zygote append region
    /// starting at element offset `elem_off`, with `[0..flushed_elems)` already sealed.
    fn register_existing_append(&mut self, elem_off: usize, flushed_elems: usize) {
        let lo = (self.ptr as usize) + elem_off * size_of::<T>();
        let hi = (self.ptr as usize) + self.bytes;
        self.append_elem_off = elem_off;
        self.append_handle = crate::allocator::leap_allocator_register_append_region(lo, hi);
        self.advance_append_sealed(flushed_elems);
    }

    #[inline]
    fn advance_append_sealed(&self, flushed_elems: usize) {
        if self.append_handle != 0 {
            let new_sealed = (self.ptr as usize) + (self.append_elem_off + flushed_elems) * size_of::<T>();
            crate::allocator::leap_allocator_advance_append_region(self.append_handle, new_sealed);
        }
    }

    #[inline(always)]
    fn write_append_slice(&self, off: usize, xs: &[T]) {
        self.write_slice(self.append_elem_off + off, xs);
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
        // SAFETY: callers only request initialized prefixes within `self`'s reservation or mapped file.
        unsafe { std::slice::from_raw_parts(self.ptr.add(start), len) }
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

/// Map a byte range of an immutable file read-only, page-aligning the mapping offset and returning `(mmap, prefix)`
/// where `&mmap[prefix..prefix + len]` is the requested slice.
#[inline(always)]
fn raw_slice_at<'a, T>(ptr: *const T, start: usize, len: usize) -> &'a [T] {
    // SAFETY: callers guarantee `ptr.add(start)..ptr.add(start + len)` is valid, initialized, and immutable for `'a`.
    unsafe { std::slice::from_raw_parts(ptr.add(start), len) }
}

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

/// Which pages of the file mapping `map` are in the page cache (`mincore`): the OS page size and one flag per page of
/// it. Nothing of the mapping is read, so the file may change meanwhile.
pub fn resident_pages(map: &memmap2::Mmap) -> io::Result<(usize, Vec<bool>)> {
    let mut flags = Vec::new();
    // SAFETY: `sysconf` queries the OS page size. `map` is a live mapping of `map.len()` bytes, checked to start on a
    // page boundary, and `flags` holds one byte for each page it spans, as `mincore` writes; it writes nothing else.
    let (page, rc) = unsafe {
        let page = libc::sysconf(libc::_SC_PAGESIZE);
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        if !(map.as_ptr() as usize).is_multiple_of(page) {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "mapping not page-aligned"));
        }
        flags.resize(map.len().div_ceil(page), 0u8);
        (page, libc::mincore(map.as_ptr().cast_mut().cast(), map.len(), flags.as_mut_ptr()))
    };
    if rc != 0 {
        return Err(io::Error::last_os_error());
    }
    Ok((page, flags.into_iter().map(|f| f & 1 != 0).collect()))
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
        let mapping = Arc::new(MapAllocation { ptr: xs.as_ptr().cast_mut(), bytes: 0, file: None, append_handle: 0, append_elem_off: 0, pooled: false, pool_tag: 0 });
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
        let mapping = Arc::new(MapAllocation { ptr, bytes: 0, file: Some(image), append_handle: 0, append_elem_off: 0, pooled: false, pool_tag: 0 });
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

/// Smallest positive element count whose byte size is an exact multiple of 4 KiB (`lcm(4096, size_of::<T>()) / size_of::<T>()`).
const fn page_flush_elems<T>() -> usize {
    let s = std::mem::size_of::<T>();
    if s == 0 {
        return 4096;
    }
    let mut a = 4096usize;
    let mut b = s;
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    4096 / a
}

/// Unflushed tail buffer for a contiguous page-sealed zygote append mapping (`MapVec` / `Slab`).
///
/// Elements accumulate here in epoch-COW'd dedicated 4 KiB pages (`pub_ded`) until their count
/// reaches an exact multiple of `flush_elems` (an exact multiple of 4 KiB bytes), at which point
/// the whole tail flushes once into the never-before-written `[sealed_end, end)` region of the
/// contiguous `zygote` mapping and the old tail buffer is retired.
struct PageTail<T: Copy> {
    buf: Vec<T>,
    epoch: u64,
    flush_elems: usize,
}

impl<T: Copy> Default for PageTail<T> {
    fn default() -> Self {
        Self { buf: Vec::new(), epoch: 0, flush_elems: page_flush_elems::<T>() }
    }
}

impl<T: Copy> PageTail<T> {
    fn new(epoch: u64) -> Self {
        Self { buf: Vec::new(), epoch, flush_elems: page_flush_elems::<T>() }
    }

    fn retire_buf(buf: Vec<T>) {
        let ptr = buf.as_ptr() as usize;
        let bytes = buf.capacity() * std::mem::size_of::<T>();
        std::mem::forget(buf);
        if bytes > 0 {
            crate::allocator::retire_published_generation(ptr, bytes, true);
        }
    }

    fn ensure_writable(&mut self, cur: u64, extra: usize) {
        let need_len = self.buf.len() + extra;
        let need_cow = self.epoch < cur && self.buf.capacity() > 0;
        let need_grow = need_len > self.buf.capacity();
        if need_cow || need_grow {
            let cap = need_len.next_multiple_of(self.flush_elems);
            let mut fresh = {
                let _ded = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_dedicated_pages);
                Vec::with_capacity(cap)
            };
            fresh.extend_from_slice(&self.buf);
            let old = std::mem::replace(&mut self.buf, fresh);
            Self::retire_buf(old);
        }
        self.epoch = cur;
    }

    /// Append `xs` to the tail. When `buf.len() + xs.len()` is a multiple of `flush_elems`, flush
    /// the entire tail contiguously into `target` at element offset `flushed_off`, advance the
    /// append region's `sealed_end`, retire the old tail buffer, and return the flushed count.
    fn append(&mut self, cur: u64, xs: &[T], target: &MapAllocation<T>, flushed_off: usize) -> usize {
        if xs.is_empty() {
            return 0;
        }
        let prev_len = self.buf.len();
        let total = prev_len + xs.len();
        if total % self.flush_elems == 0 {
            if prev_len > 0 {
                target.write_append_slice(flushed_off, &self.buf);
            }
            target.write_append_slice(flushed_off + prev_len, xs);
            target.advance_append_sealed(flushed_off + total);
            if self.buf.capacity() > 0 {
                let old = std::mem::take(&mut self.buf);
                Self::retire_buf(old);
            }
            self.epoch = cur;
            return total;
        }
        self.ensure_writable(cur, xs.len());
        self.buf.extend_from_slice(xs);
        0
    }

    /// Pad a non-empty tail up to the next multiple of `flush_elems` and flush it into `target`,
    /// returning `(flushed_elems, pad_elems)`.
    fn flush_padded(&mut self, cur: u64, target: &MapAllocation<T>, flushed_off: usize) -> (usize, usize) {
        if self.buf.is_empty() {
            return (0, 0);
        }
        let fill = self.buf[0];
        let prev_len = self.buf.len();
        let total = prev_len.next_multiple_of(self.flush_elems);
        let pad = total - prev_len;
        target.write_append_slice(flushed_off, &self.buf);
        let chunk = [fill; 64];
        let mut written = 0;
        while written < pad {
            let n = (pad - written).min(chunk.len());
            target.write_append_slice(flushed_off + prev_len + written, &chunk[..n]);
            written += n;
        }
        target.advance_append_sealed(flushed_off + total);
        let old = std::mem::take(&mut self.buf);
        Self::retire_buf(old);
        self.epoch = cur;
        (total, pad)
    }
}

/// A growable array of plain values in one reserved mapping, starting with a snapshot file's values mapped
/// copy-on-write: the file is not copied, and appending never moves the values.
pub struct MapVec<T: Copy, const CAP: usize = MAPVEC_CAP> {
    base: Option<Arc<MapAllocation<T>>>,
    base_ptr: *const T,
    base_len: usize,
    zygote: Option<Arc<MapAllocation<T>>>,
    zygote_ptr: *const T,
    /// End of elements flushed contiguously into `zygote` (`base_len..zygote_flushed_len`).
    zygote_flushed_len: Cell<usize>,
    /// Equals `zygote_flushed_len` when `base_len == 0` (unified base+zygote), else `0`.
    fast_zygote_len: Cell<usize>,
    /// Total length frozen across `base` (`0..base_len`) and `zygote` + `tail` (`base_len..zygote_len`).
    zygote_len: usize,
    /// First index residing in `self.mapping` (`usize::MAX` while in zygote append mode; `0` when unlayered or tiny-copied).
    lane_start: usize,
    /// Unflushed post-base zygote tail (`zygote_flushed_len..len`, < 1 flush unit in normal use).
    pub_tail: std::cell::RefCell<PageTail<T>>,
    pub_tail_active: bool,
    file_backed: bool,
    lane_layered: bool,
    /// Read-only snapshot of `pub_tail.buf` captured once in `layer_for_lane` inside a forked lane.
    lane_tail_ptr: *const T,
    lane_tail_len: usize,
    mapping: Arc<MapAllocation<T>>,
    ptr: *mut T,
    len: Cell<usize>,
    /// High-water mark of elements published via [`Self::publish_prefix`]: cells below this index stay immutable.
    published: Cell<usize>,
}

impl<T: Copy, const CAP: usize> MapVec<T, CAP> {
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
            zygote: None, zygote_ptr: std::ptr::null(),
            zygote_flushed_len: Cell::new(0), fast_zygote_len: Cell::new(0),
            zygote_len: 0, lane_start: 0,
            pub_tail: Default::default(),
            pub_tail_active: false,
            file_backed: true,
            lane_layered: false,
            lane_tail_ptr: std::ptr::null(),
            lane_tail_len: 0,
            mapping, ptr, len: Cell::new(len), published: Cell::new(0),
        }
    }

    /// Create an empty `MapVec` already in contiguous page-sealed zygote append mode (no unused base mapping).
    fn new_zygote_only() -> Self {
        let zm = MapAllocation::reserve_append(CAP);
        let zygote_ptr = zm.ptr;
        let dummy = {
            let _shared = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_shared);
            MapAllocation::reserve(1)
        };
        let ptr = dummy.ptr;
        let base_dummy = dummy.clone();
        Self {
            base: Some(base_dummy), base_ptr: std::ptr::null(), base_len: 0,
            zygote: Some(zm), zygote_ptr,
            zygote_flushed_len: Cell::new(0), fast_zygote_len: Cell::new(0),
            zygote_len: 0, lane_start: usize::MAX,
            pub_tail: std::cell::RefCell::new(PageTail::new(crate::allocator::publish_epoch())),
            pub_tail_active: true,
            file_backed: false,
            lane_layered: false,
            lane_tail_ptr: std::ptr::null(),
            lane_tail_len: 0,
            mapping: dummy, ptr, len: Cell::new(0), published: Cell::new(0),
        }
    }

    /// Freeze the current mapping as an immutable layer (`base` on first call in the zygote,
    /// `zygote` on second call in a forked lane) and switch appends to a fresh mapping (or a
    /// contiguous page-sealed zygote append mapping in a frozen zygote).
    pub fn layer_for_lane(&mut self) {
        let frozen_len = self.len.get();
        if self.base.is_none() {
            if crate::allocator::zygote_routing() {
                let fresh = {
                    let _shared = crate::allocator::enter_zygote_shared();
                    MapAllocation::reserve(1)
                };
                let fresh_ptr = fresh.ptr;
                let mut old = std::mem::replace(&mut self.mapping, fresh);
                if !self.file_backed && Arc::get_mut(&mut old).is_some() {
                    let cur = crate::allocator::publish_epoch();
                    let flush_elems = page_flush_elems::<T>();
                    let flushed = (frozen_len / flush_elems) * flush_elems;
                    let mut tail = PageTail::new(cur);
                    if flushed < frozen_len {
                        let rem = frozen_len - flushed;
                        tail.ensure_writable(cur, rem);
                        tail.buf.extend_from_slice(old.slice(flushed, rem));
                        old.release_pages(flushed * size_of::<T>(), frozen_len * size_of::<T>());
                    }
                    Arc::get_mut(&mut old).expect("unique old MapAllocation").register_existing_append(0, flushed);
                    let base_dummy = self.mapping.clone();
                    self.base_ptr = std::ptr::null();
                    self.base = Some(base_dummy);
                    self.base_len = 0;
                    self.zygote_ptr = old.ptr;
                    self.zygote = Some(old);
                    self.zygote_flushed_len.set(flushed);
                    self.fast_zygote_len.set(flushed);
                    self.zygote_len = frozen_len;
                    self.lane_start = usize::MAX;
                    *self.pub_tail.borrow_mut() = tail;
                    self.pub_tail_active = true;
                    self.ptr = fresh_ptr;
                    self.published.set(self.published.get().max(frozen_len));
                    return;
                }
                let own_cap = CAP.saturating_sub(frozen_len).max(1);
                let zm = MapAllocation::reserve_append(own_cap);
                self.base_ptr = old.ptr;
                self.base = Some(old);
                self.base_len = frozen_len;
                self.zygote_ptr = zm.ptr;
                self.zygote = Some(zm);
                self.zygote_flushed_len.set(frozen_len);
                self.fast_zygote_len.set(0);
                self.zygote_len = frozen_len;
                self.lane_start = usize::MAX;
                *self.pub_tail.borrow_mut() = PageTail::new(crate::allocator::publish_epoch());
                self.pub_tail_active = true;
                self.ptr = fresh_ptr;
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
            self.zygote_flushed_len.set(frozen_len);
            self.fast_zygote_len.set(0);
            self.zygote_len = frozen_len;
            self.lane_start = frozen_len;
            self.ptr = fresh_ptr;
            self.published.set(self.published.get().max(frozen_len));
            return;
        }
        assert!(!self.lane_layered, "a lane forked from a lane");
        self.lane_layered = true;
        if frozen_len <= 256 {
            let fresh = MapAllocation::reserve(CAP);
            let fresh_ptr = fresh.ptr;
            if frozen_len > 0 {
                let mut tmp = Vec::with_capacity(frozen_len);
                for i in 0..frozen_len {
                    tmp.push(*self.get(i).expect("MapVec tiny-copy element"));
                }
                fresh.write_slice(0, &tmp);
            }
            let old = std::mem::replace(&mut self.mapping, fresh);
            self.base_len = 0;
            self.zygote_flushed_len.set(0);
            self.fast_zygote_len.set(0);
            self.zygote_len = 0;
            self.lane_start = 0;
            self.pub_tail_active = false;
            self.lane_tail_ptr = std::ptr::null();
            self.lane_tail_len = 0;
            self.ptr = fresh_ptr;
            self.published.set(self.published.get().max(frozen_len));
            std::mem::forget(old);
            return;
        }
        let own_cap = CAP.saturating_sub(frozen_len).max(1);
        let fresh = MapAllocation::reserve(own_cap);
        let fresh_ptr = fresh.ptr;
        let old = std::mem::replace(&mut self.mapping, fresh);
        if self.pub_tail_active {
            // In a lane forked from a page-sealed zygote, keep `zygote` (`base_len..zygote_flushed_len`)
            // and snapshot the tiny unflushed tail pointer (`zygote_flushed_len..frozen_len`), routing
            // new lane appends (`>= frozen_len`) into `fresh`.
            {
                let t = self.pub_tail.borrow();
                self.lane_tail_ptr = if t.buf.is_empty() { std::ptr::null() } else { t.buf.as_ptr() };
                self.lane_tail_len = t.buf.len();
            }
            self.zygote_len = frozen_len;
            self.lane_start = frozen_len;
            self.pub_tail_active = false;
            std::mem::forget(old);
        } else {
            self.zygote_ptr = old.ptr;
            self.zygote = Some(old);
            self.zygote_flushed_len.set(frozen_len);
            if self.base_len == 0 {
                self.fast_zygote_len.set(frozen_len);
            }
            self.zygote_len = frozen_len;
            self.lane_start = frozen_len;
        }
        self.ptr = fresh_ptr;
        self.published.set(self.published.get().max(frozen_len));
    }

    /// A read-only shallow view of a frozen base `MapVec` that is never mutated again (e.g. `StrTable`'s
    /// frozen base `bytes`/`ends` after `zygote_active` is set).
    pub fn view_frozen_base(sealed: &'static Self) -> Self
    where
        T: 'static,
    {
        assert_eq!(sealed.zygote_len, 0, "view_frozen_base on a layered MapVec");
        assert!(sealed.base.is_none() && !sealed.pub_tail_active && !sealed.lane_layered, "view_frozen_base on a page-sealed MapVec");
        let len = sealed.len.get();
        Self {
            base: None, base_ptr: std::ptr::null(), base_len: 0,
            zygote: None, zygote_ptr: std::ptr::null(),
            zygote_flushed_len: Cell::new(0), fast_zygote_len: Cell::new(0),
            zygote_len: 0, lane_start: 0,
            file_backed: sealed.file_backed,
            pub_tail: Default::default(),
            pub_tail_active: false,
            lane_layered: false,
            lane_tail_ptr: std::ptr::null(),
            lane_tail_len: 0,
            mapping: sealed.mapping.clone(),
            ptr: sealed.ptr,
            len: Cell::new(len),
            published: Cell::new(len),
        }
    }

    /// A module thread's array over `sealed`'s values as sealed: reads `base`, `zygote`, and the tiny
    /// unflushed `pub_tail` directly without locking or cloning; appends into a pooled mapping of its own.
    pub fn view(sealed: &'static Self) -> Self
    where
        T: 'static,
    {
        assert!(!sealed.lane_layered, "a view of a lane's array");
        let len = sealed.len.get();
        let own = MapAllocation::reserve_pooled(CAP.saturating_sub(len).max(1), 0);
        let ptr = own.ptr;
        let (base, base_ptr, base_len, zygote, zygote_ptr, zygote_flushed_len, lane_tail_ptr, lane_tail_len) =
            if sealed.pub_tail_active {
                let b = sealed.base.as_ref().expect("a page-sealed array's base");
                let z = sealed.zygote.as_ref().expect("a page-sealed array's zygote mapping");
                let t = crate::generation::sealed_ref(&sealed.pub_tail);
                let t_ptr = if t.buf.is_empty() { std::ptr::null() } else { t.buf.as_ptr() };
                (Some(b.clone()), sealed.base_ptr, sealed.base_len, Some(z.clone()), sealed.zygote_ptr,
                 sealed.zygote_flushed_len.get(), t_ptr, t.buf.len())
            } else {
                match &sealed.base {
                    None => (Some(sealed.mapping.clone()), sealed.ptr as *const T, len,
                             None, std::ptr::null(), len, std::ptr::null(), 0),
                    Some(b) => (Some(b.clone()), sealed.base_ptr, sealed.base_len,
                                Some(sealed.mapping.clone()), sealed.ptr as *const T, len, std::ptr::null(), 0),
                }
            };
        let fast_zygote_len = if base_len == 0 { zygote_flushed_len } else { 0 };
        Self {
            base, base_ptr, base_len,
            zygote, zygote_ptr,
            zygote_flushed_len: Cell::new(zygote_flushed_len),
            fast_zygote_len: Cell::new(fast_zygote_len),
            zygote_len: len,
            lane_start: len,
            file_backed: false,
            pub_tail: Default::default(),
            pub_tail_active: false,
            lane_layered: true,
            lane_tail_ptr,
            lane_tail_len,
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

    fn write_pub(&self, xs: &[T]) {
        self.write_pub_with_epoch(xs, crate::allocator::publish_epoch());
    }

    fn write_pub_with_epoch(&self, xs: &[T], cur: u64) {
        let _shared = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_shared);
        let target = self.zygote.as_ref().expect("MapVec zygote append mapping");
        let flushed_off = self.zygote_flushed_len.get() - self.base_len;
        let flushed = self.pub_tail.borrow_mut().append(cur, xs, target, flushed_off);
        if flushed > 0 {
            let next_flushed = self.zygote_flushed_len.get() + flushed;
            self.zygote_flushed_len.set(next_flushed);
            if self.base_len == 0 {
                self.fast_zygote_len.set(next_flushed);
            }
        }
    }

    #[inline(always)]
    fn write_at(&self, start: usize, xs: &[T]) {
        if self.pub_tail_active && crate::allocator::zygote_routing() {
            debug_assert_eq!(start, self.len.get());
            self.write_pub(xs);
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
        if self.pub_tail_active && crate::allocator::zygote_routing() {
            self.write_pub(std::slice::from_ref(&x));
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
        if i < self.base_len {
            return &self.raw_slice(self.base_ptr, i, 1)[0];
        }
        let flushed = self.zygote_flushed_len.get();
        if i < flushed {
            return &self.raw_slice(self.zygote_ptr, i - self.base_len, 1)[0];
        }
        if !self.lane_tail_ptr.is_null() && i >= flushed && i < self.zygote_len {
            return &self.raw_slice(self.lane_tail_ptr, i - flushed, 1)[0];
        }
        if self.pub_tail_active {
            let t = self.pub_tail.borrow();
            let ptr = t.buf.as_ptr();
            let off = i - flushed;
            debug_assert!(off < t.buf.len());
            return &self.raw_slice(ptr, off, 1)[0];
        }
        &self.raw_slice(self.ptr as *const T, i - self.zygote_len, 1)[0]
    }

    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<&T> {
        if i >= self.len.get() {
            return None;
        }
        if i >= self.lane_start {
            return Some(&self.raw_slice(self.ptr as *const T, i - self.lane_start, 1)[0]);
        }
        if i < self.fast_zygote_len.get() {
            return Some(&self.raw_slice(self.zygote_ptr, i, 1)[0]);
        }
        Some(self.get_slow(i))
    }

    /// Pad `len` to flush the partial zygote tail into `zygote` when an upcoming contiguous slice
    /// of `count` elements would otherwise push the tail past its page-flush boundary.
    pub fn align_pub_chunk(&self, count: usize) {
        if count == 0 || !self.pub_tail_active || !crate::allocator::zygote_routing() {
            return;
        }
        let mut t = self.pub_tail.borrow_mut();
        if t.buf.is_empty() {
            return;
        }
        let next_mult = t.buf.len().next_multiple_of(t.flush_elems);
        if t.buf.len() + count > next_mult {
            let cur = crate::allocator::publish_epoch();
            let target = self.zygote.as_ref().expect("MapVec zygote append mapping");
            let flushed_off = self.zygote_flushed_len.get() - self.base_len;
            let (flushed, pad) = t.flush_padded(cur, target, flushed_off);
            let next_len = self.len.get() + pad;
            assert!(next_len <= CAP, "mapped array exceeds its capacity of {CAP}");
            let next_flushed = self.zygote_flushed_len.get() + flushed;
            self.zygote_flushed_len.set(next_flushed);
            if self.base_len == 0 {
                self.fast_zygote_len.set(next_flushed);
            }
            self.len.set(next_len);
        }
    }

    #[cold]
    #[inline(never)]
    fn slice_range_slow(&self, start: usize, end: usize) -> &[T] {
        let flushed = self.zygote_flushed_len.get();
        if !self.lane_tail_ptr.is_null() && start >= flushed && end <= self.zygote_len {
            debug_assert!(end - flushed <= self.lane_tail_len);
            return self.raw_slice(self.lane_tail_ptr, start - flushed, end - start);
        }
        if self.pub_tail_active {
            assert!(start >= flushed, "MapVec::slice_range crosses zygote flush boundary ({start}..{end}, flushed={flushed})");
            let t = self.pub_tail.borrow();
            let ptr = t.buf.as_ptr();
            let off = start - flushed;
            assert!(end - flushed <= t.buf.len(), "MapVec::slice_range exceeds pub_tail ({start}..{end})");
            return self.raw_slice(ptr, off, end - start);
        }
        assert!(start >= self.zygote_len, "slice crosses MapVec lane boundary ({start}..{end}, frozen={})", self.zygote_len);
        self.raw_slice(self.ptr as *const T, start - self.zygote_len, end - start)
    }

    #[inline(always)]
    pub fn slice_range(&self, start: usize, end: usize) -> &[T] {
        assert!(start <= end && end <= self.len.get());
        if start == end {
            return &[];
        }
        if start >= self.lane_start {
            return self.raw_slice(self.ptr as *const T, start - self.lane_start, end - start);
        }
        if end <= self.fast_zygote_len.get() {
            return self.raw_slice(self.zygote_ptr, start, end - start);
        }
        if end <= self.base_len {
            return self.raw_slice(self.base_ptr, start, end - start);
        }
        if end <= self.zygote_flushed_len.get() {
            assert!(start >= self.base_len, "slice crosses MapVec base boundary ({start}..{end}, base={})", self.base_len);
            return self.raw_slice(self.zygote_ptr, start - self.base_len, end - start);
        }
        self.slice_range_slow(start, end)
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
        assert!(!self.pub_tail_active, "MapVec::set called on page-sealed zygote MapVec");
        self.write_at(i, std::slice::from_ref(&x));
    }
}

impl<T: Copy, const CAP: usize> Drop for MapVec<T, CAP> {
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

impl<T: Copy, const CAP: usize> Default for MapVec<T, CAP> {
    fn default() -> Self {
        let mapping = if crate::allocator::in_module_thread() {
            MapAllocation::reserve_pooled(CAP, 0)
        } else {
            MapAllocation::reserve(CAP)
        };
        let ptr = mapping.ptr;
        Self {
            base: None, base_ptr: std::ptr::null(), base_len: 0,
            zygote: None, zygote_ptr: std::ptr::null(),
            zygote_flushed_len: Cell::new(0), fast_zygote_len: Cell::new(0),
            zygote_len: 0, lane_start: 0,
            pub_tail: Default::default(),
            pub_tail_active: false,
            file_backed: false,
            lane_layered: false,
            lane_tail_ptr: std::ptr::null(),
            lane_tail_len: 0,
            mapping, ptr, len: Cell::new(0), published: Cell::new(0),
        }
    }
}

impl<T: Copy, const CAP: usize> std::ops::Index<usize> for MapVec<T, CAP> {
    type Output = T;
    #[inline(always)]
    fn index(&self, i: usize) -> &T {
        self.get(i).expect("MapVec index out of bounds")
    }
}

/// A two-segment reserved mapping: a local segment at `0..LOCAL_CAP` that can be truncated and
/// reclaimed, and an append-only persistent segment starting at `LOCAL_CAP`, so one index space
/// covers both.
pub struct Slab<T: Copy, const LOCAL_CAP: usize> {
    base_mapping: Option<Arc<MapAllocation<T>>>,
    base_ptr: *const T,
    /// Pre-offset `base_ptr.wrapping_add(LOCAL_CAP)` for single-instruction persisted reads.
    base_pptr: *const T,
    base_plen: usize,
    zygote_mapping: Option<Arc<MapAllocation<T>>>,
    /// Pointer to element `base_plen` inside `zygote_mapping` (already past `LOCAL_CAP` when non-append).
    zygote_ptr: *const T,
    /// End of persistent entries flushed contiguously into `zygote_mapping` (`base_plen..zygote_flushed_plen`).
    zygote_flushed_plen: Cell<usize>,
    /// Equals `zygote_flushed_plen` when `base_plen == 0` (unified base+zygote), else `0`.
    fast_zygote_plen: Cell<usize>,
    /// Total persistent entries frozen across `base` (`0..base_plen`) and `zygote` + `tail` (`base_plen..zygote_plen`).
    zygote_plen: usize,
    /// First persisted index residing in `self.mapping` (`usize::MAX` in zygote append mode).
    lane_start: usize,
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
    /// Number of local entries frozen in `base_mapping` (or `base_local` when unified) at `freeze_base()`.
    base_local_len: usize,
    /// Snapshot of the tiny checkpoint local prefix (`0..base_local_len`) when `base`+`zygote` are unified.
    base_local: Vec<T>,
    /// Zygote-private local segment (`MADV_DONTFORK`) so transient local expressions in the zygote
    /// never dirty shared mmap pages inherited by live lanes.
    priv_local: Option<Vec<T>>,
    /// Unflushed post-base persisted tail in the zygote (`zygote_flushed_plen..plen`, < 1 flush unit).
    pub_tail: std::cell::RefCell<PageTail<T>>,
    pub_tail_active: bool,
    lane_layered: bool,
    /// Read-only snapshot of `pub_tail.buf` captured once in `layer_for_lane` inside a forked lane.
    lane_tail_ptr: *const T,
    lane_tail_len: usize,
}

/// A read-only prefix of the entries persisted at the time it was taken.
pub struct PersistedSlab<T: Copy, const LOCAL_CAP: usize> {
    mapping: Arc<MapAllocation<T>>,
    len: usize,
}

impl<T: Copy, const LOCAL_CAP: usize> PersistedSlab<T, LOCAL_CAP> {
    #[inline(always)]
    pub fn as_slice(&self) -> &[T] {
        self.mapping.slice(LOCAL_CAP, self.len)
    }
}

impl<T: Copy, const LOCAL_CAP: usize> Drop for Slab<T, LOCAL_CAP> {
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

impl<T: Copy, const LOCAL_CAP: usize> Slab<T, LOCAL_CAP> {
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
            zygote_mapping: None, zygote_ptr: std::ptr::null(),
            zygote_flushed_plen: Cell::new(0), fast_zygote_plen: Cell::new(0),
            zygote_plen: 0, lane_start: 0,
            mapping, ptr, local_ptr: ptr as *const T, own_pptr: (ptr as *const T).wrapping_add(LOCAL_CAP),
            len: 0, plen: Cell::new(0), persistent_capacity, truncated: 0,
            base_local_len: 0,
            base_local: Vec::new(),
            priv_local: None,
            pub_tail: Default::default(),
            pub_tail_active: false,
            lane_layered: false,
            lane_tail_ptr: std::ptr::null(),
            lane_tail_len: 0,
        }
    }

    /// Freeze the current persisted segment as an immutable layer (`base` on first call in the
    /// zygote, `zygote` on second call in a forked lane) and switch local + new persisted entries
    /// to a fresh mapping (or a contiguous page-sealed zygote append mapping in a frozen zygote).
    pub fn layer_for_lane(&mut self) {
        let frozen_plen = self.plen.get();
        let routing = crate::allocator::zygote_routing();
        let fresh = if routing && self.base_mapping.is_none() {
            let _shared = crate::allocator::enter_zygote_shared();
            MapAllocation::reserve(1)
        } else {
            let own_pcap = self.persistent_capacity.saturating_sub(frozen_plen).max(1);
            let cap = LOCAL_CAP.checked_add(own_pcap).expect("lane slab capacity overflow");
            MapAllocation::reserve(cap)
        };
        let fresh_ptr = fresh.ptr;
        let mut old = std::mem::replace(&mut self.mapping, fresh);
        let old_priv = self.priv_local.take();
        if self.len > 0 {
            let src_slice = if !routing && old_priv.is_some() {
                // `old_priv` lives in the zygote's `MADV_DONTFORK` heap; the immutable checkpoint
                // local prefix `0..self.len` is preserved in `base_local` (unified) or `base_mapping`.
                assert!(self.len <= self.base_local_len, "unrewound zygote local slab entries at fork");
                if !self.base_local.is_empty() {
                    &self.base_local[..self.len]
                } else {
                    self.base_mapping.as_ref().expect("base slab mapping").slice(0, self.len)
                }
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
            if routing
                && (LOCAL_CAP * size_of::<T>()) % 4096 == 0
                && Arc::get_mut(&mut old).is_some()
            {
                let cur = crate::allocator::publish_epoch();
                if self.len > 0 {
                    let _dense = crate::allocator::enter_zygote_dense();
                    self.base_local = old.slice(0, self.len).to_vec();
                }
                let flush_elems = page_flush_elems::<T>();
                let flushed = (frozen_plen / flush_elems) * flush_elems;
                let mut tail = PageTail::new(cur);
                if flushed < frozen_plen {
                    let rem = frozen_plen - flushed;
                    tail.ensure_writable(cur, rem);
                    tail.buf.extend_from_slice(old.slice(LOCAL_CAP + flushed, rem));
                    old.release_pages(
                        (LOCAL_CAP + flushed) * size_of::<T>(),
                        (LOCAL_CAP + frozen_plen) * size_of::<T>(),
                    );
                }
                Arc::get_mut(&mut old).expect("unique old Slab MapAllocation").register_existing_append(LOCAL_CAP, flushed);
                let base_dummy = self.mapping.clone();
                self.zygote_ptr = (old.ptr as *const T).wrapping_add(LOCAL_CAP);
                self.zygote_mapping = Some(old);
                self.base_ptr = std::ptr::null();
                self.base_pptr = std::ptr::null();
                self.base_mapping = Some(base_dummy);
                self.base_plen = 0;
                self.base_local_len = self.len;
                self.zygote_flushed_plen.set(flushed);
                self.fast_zygote_plen.set(flushed);
                self.zygote_plen = frozen_plen;
                self.lane_start = usize::MAX;
                *self.pub_tail.borrow_mut() = tail;
                self.pub_tail_active = true;
            } else {
                if routing {
                    let own_pcap = self.persistent_capacity.saturating_sub(frozen_plen).max(1);
                    let zm = MapAllocation::reserve_append(own_pcap);
                    self.zygote_ptr = zm.ptr;
                    self.zygote_mapping = Some(zm);
                    *self.pub_tail.borrow_mut() = PageTail::new(crate::allocator::publish_epoch());
                    self.pub_tail_active = true;
                    self.lane_start = usize::MAX;
                } else {
                    self.lane_start = frozen_plen;
                }
                self.base_ptr = old.ptr;
                self.base_pptr = (old.ptr as *const T).wrapping_add(LOCAL_CAP);
                self.base_mapping = Some(old);
                self.base_plen = frozen_plen;
                self.base_local_len = self.len;
                self.zygote_flushed_plen.set(frozen_plen);
                self.fast_zygote_plen.set(0);
                self.zygote_plen = frozen_plen;
            }
        } else {
            assert!(!self.lane_layered, "a lane forked from a lane");
            self.lane_layered = true;
            if self.pub_tail_active {
                {
                    let t = self.pub_tail.borrow();
                    self.lane_tail_ptr = if t.buf.is_empty() { std::ptr::null() } else { t.buf.as_ptr() };
                    self.lane_tail_len = t.buf.len();
                }
                self.zygote_plen = frozen_plen;
                self.lane_start = frozen_plen;
                self.pub_tail_active = false;
                std::mem::forget(old);
            } else {
                self.zygote_ptr = (old.ptr as *const T).wrapping_add(LOCAL_CAP);
                self.zygote_mapping = Some(old);
                self.zygote_flushed_plen.set(frozen_plen);
                if self.base_plen == 0 {
                    self.fast_zygote_plen.set(frozen_plen);
                }
                self.zygote_plen = frozen_plen;
                self.lane_start = frozen_plen;
            }
        }
        self.ptr = fresh_ptr;
        self.local_ptr = self.priv_local.as_ref().map_or(fresh_ptr as *const T, Vec::as_ptr);
        self.own_pptr = (fresh_ptr as *const T).wrapping_add(LOCAL_CAP);
        self.truncated = 0;
    }

    /// A module thread's slab over `sealed`'s persisted values as sealed (base + contiguous zygote
    /// mapping + tiny unflushed `pub_tail`), with a copy of its local entries and a pooled mapping of its own.
    pub fn view(sealed: &'static Self) -> Self
    where
        T: 'static,
    {
        assert!(!sealed.lane_layered, "a view of a lane's slab");
        let plen = sealed.plen.get();
        let own_pcap = sealed.persistent_capacity.saturating_sub(plen).max(1);
        let mapping = MapAllocation::reserve_pooled(
            LOCAL_CAP.checked_add(own_pcap).expect("slab view capacity overflow"),
            LOCAL_CAP.checked_mul(size_of::<T>()).expect("slab local byte offset"),
        );
        let ptr = mapping.ptr;
        if sealed.len > 0 {
            let local = if sealed.priv_local.is_some() {
                assert!(sealed.len <= sealed.base_local_len, "unrewound zygote local slab entries at seal");
                if !sealed.base_local.is_empty() {
                    &sealed.base_local[..sealed.len]
                } else {
                    sealed.base_mapping.as_ref().expect("base slab mapping").slice(0, sealed.len)
                }
            } else {
                sealed.mapping.slice(0, sealed.len)
            };
            mapping.write_slice(0, local);
        }
        let (base_mapping, base_ptr, base_plen, zygote_mapping, zygote_ptr, zygote_flushed_plen, lane_tail_ptr, lane_tail_len) =
            if sealed.pub_tail_active {
                let b = sealed.base_mapping.as_ref().expect("base slab mapping");
                let z = sealed.zygote_mapping.as_ref().expect("zygote slab mapping");
                let t = crate::generation::sealed_ref(&sealed.pub_tail);
                let t_ptr = if t.buf.is_empty() { std::ptr::null() } else { t.buf.as_ptr() };
                (Some(b.clone()), sealed.base_ptr, sealed.base_plen, Some(z.clone()), sealed.zygote_ptr,
                 sealed.zygote_flushed_plen.get(), t_ptr, t.buf.len())
            } else {
                match &sealed.base_mapping {
                    None => (Some(sealed.mapping.clone()), sealed.mapping.ptr as *const T, plen,
                             None, std::ptr::null(), plen, std::ptr::null(), 0),
                    Some(b) => (Some(b.clone()), sealed.base_ptr, sealed.base_plen,
                                Some(sealed.mapping.clone()), (sealed.ptr as *const T).wrapping_add(LOCAL_CAP), plen, std::ptr::null(), 0),
                }
            };
        let base_pptr = base_ptr.wrapping_add(LOCAL_CAP);
        let local_ptr = ptr as *const T;
        let own_pptr = (ptr as *const T).wrapping_add(LOCAL_CAP);
        let fast_zygote_plen = if base_plen == 0 { zygote_flushed_plen } else { 0 };
        Self {
            base_mapping, base_ptr, base_pptr, base_plen,
            zygote_mapping, zygote_ptr,
            zygote_flushed_plen: Cell::new(zygote_flushed_plen),
            fast_zygote_plen: Cell::new(fast_zygote_plen),
            zygote_plen: plen,
            lane_start: plen,
            mapping, ptr, local_ptr, own_pptr,
            len: sealed.len, plen: Cell::new(plen), persistent_capacity: sealed.persistent_capacity,
            truncated: 0, base_local_len: sealed.base_local_len, base_local: Vec::new(), priv_local: None,
            pub_tail: Default::default(),
            pub_tail_active: false,
            lane_layered: true,
            lane_tail_ptr,
            lane_tail_len,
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
        if from < self.base_plen {
            return &self.raw_slice(self.base_pptr, from, 1)[0];
        }
        let flushed = self.zygote_flushed_plen.get();
        if from < flushed {
            return &self.raw_slice(self.zygote_ptr, from - self.base_plen, 1)[0];
        }
        if !self.lane_tail_ptr.is_null() && from >= flushed && from < self.zygote_plen {
            return &self.raw_slice(self.lane_tail_ptr, from - flushed, 1)[0];
        }
        if self.pub_tail_active {
            let t = self.pub_tail.borrow();
            let ptr = t.buf.as_ptr();
            let off = from - flushed;
            debug_assert!(off < t.buf.len());
            return &self.raw_slice(ptr, off, 1)[0];
        }
        &self.raw_slice(self.own_pptr, from - self.zygote_plen, 1)[0]
    }

    #[inline(always)]
    pub fn persisted_at(&self, from: usize) -> &T {
        debug_assert!(from < self.plen.get());
        if from < self.fast_zygote_plen.get() {
            return &self.raw_slice(self.zygote_ptr, from, 1)[0];
        }
        if from >= self.lane_start {
            return &self.raw_slice(self.own_pptr, from - self.lane_start, 1)[0];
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

    #[cold]
    #[inline(never)]
    fn persisted_from_slow(&self, from: usize, plen: usize) -> &[T] {
        let flushed = self.zygote_flushed_plen.get();
        if !self.lane_tail_ptr.is_null() && from >= flushed && from < self.zygote_plen {
            let avail = self.zygote_plen - from;
            debug_assert!(from - flushed + avail <= self.lane_tail_len);
            return self.raw_slice(self.lane_tail_ptr, from - flushed, avail);
        }
        if self.pub_tail_active {
            let t = self.pub_tail.borrow();
            let off = from - flushed;
            if off >= t.buf.len() {
                return &[];
            }
            let ptr = t.buf.as_ptr();
            let avail = (plen - from).min(t.buf.len() - off);
            return self.raw_slice(ptr, off, avail);
        }
        self.raw_slice(self.own_pptr, from - self.zygote_plen, plen - from)
    }

    /// A slice covering persisted entries starting at global persisted index `from`, lying wholly in
    /// one segment (`base`, `zygote`, `tail`, or `own`).
    #[inline(always)]
    pub fn persisted_from(&self, from: usize) -> &[T] {
        let plen = self.plen.get();
        if from >= plen {
            return &[];
        }
        if from < self.base_plen {
            return self.raw_slice(self.base_pptr, from, self.base_plen - from);
        }
        let flushed = self.zygote_flushed_plen.get();
        if from < flushed {
            return self.raw_slice(self.zygote_ptr, from - self.base_plen, flushed - from);
        }
        if from >= self.zygote_plen && !self.pub_tail_active {
            return self.raw_slice(self.own_pptr, from - self.zygote_plen, plen - from);
        }
        self.persisted_from_slow(from, plen)
    }

    pub fn persisted_prefix(&self) -> PersistedSlab<T, LOCAL_CAP> {
        assert_eq!(self.zygote_plen, 0, "persisted_prefix() called on lane-layered Slab");
        PersistedSlab { mapping: self.mapping.clone(), len: self.plen.get() }
    }

    pub fn persist(&mut self, x: T) {
        self.persist_shared(x);
    }

    #[cold]
    fn persist_pub(&self, x: T) {
        self.persist_pub_with_epoch(x, crate::allocator::publish_epoch());
    }

    fn persist_pub_with_epoch(&self, x: T, cur: u64) {
        let _shared = crate::allocator::zygote_routing().then(crate::allocator::enter_zygote_shared);
        let target = self.zygote_mapping.as_ref().expect("Slab zygote append mapping");
        let flushed_off = self.zygote_flushed_plen.get() - self.base_plen;
        let flushed = self.pub_tail.borrow_mut().append(cur, std::slice::from_ref(&x), target, flushed_off);
        if flushed > 0 {
            let next_flushed = self.zygote_flushed_plen.get() + flushed;
            self.zygote_flushed_plen.set(next_flushed);
            if self.base_plen == 0 {
                self.fast_zygote_plen.set(next_flushed);
            }
        }
    }

    /// Append `x` to the persistent segment through `&self`. Sound because the slab is a fixed
    /// mmap reservation and writes occur strictly past `LOCAL_CAP + (plen - zygote_plen)`.
    #[inline(always)]
    pub fn persist_shared(&self, x: T) {
        let plen = self.plen.get();
        debug_assert!(plen < self.persistent_capacity);
        if self.pub_tail_active && crate::allocator::zygote_routing() {
            self.persist_pub(x);
            self.plen.set(plen + 1);
            return;
        }
        self.write_one(LOCAL_CAP + (plen - self.zygote_plen), x);
        self.plen.set(plen + 1);
    }
}

/// Capacity for post-base `StrTable` string slice pointers (`8M` strings = `128 MiB` virtual, zero RAM until flushed).
const ZYGOTE_STRS_CAP: usize = 1 << 23;

/// An append-only UTF-8 string table backed by [`MapVec`] byte and end-offset arrays.
#[derive(Default)]
pub struct StrTable {
    bytes: MapVec<u8>,
    ends: MapVec<u32>,
    zygote_active: bool,
    zygote_base: usize,
    /// Contiguous page-sealed byte + `(start, len)` span arrays for post-base symbols (zero per-symbol `Box::leak`).
    post_bytes: Option<MapVec<u8>>,
    post_spans: Option<MapVec<(u32, u32), ZYGOTE_STRS_CAP>>,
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
fn utf8_unchecked(bytes: &[u8]) -> &str {
    // SAFETY: every entry in `StrTable` / `PublishedStrTable` is either pushed from `&str` or validated by
    // `validate_str_table` on load.
    unsafe { std::str::from_utf8_unchecked(bytes) }
}

#[inline(always)]
fn unchecked_entry<'a>(bytes: &'a [u8], ends: &[u32], id: u32) -> &'a str {
    let start = if id == 0 { 0 } else { ends[id as usize - 1] };
    let range = start as usize..ends[id as usize] as usize;
    utf8_unchecked(&bytes[range])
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
            post_bytes: None, post_spans: None,
        }
    }

    #[inline]
    pub fn len(&self) -> usize {
        if self.zygote_active {
            self.zygote_base + self.post_spans.as_ref().map_or(0, MapVec::len)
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
            self.post_bytes = Some(MapVec::new_zygote_only());
            self.post_spans = Some(MapVec::new_zygote_only());
            return;
        }
        if self.zygote_active {
            self.post_bytes.as_mut().expect("post_bytes").layer_for_lane();
            self.post_spans.as_mut().expect("post_spans").layer_for_lane();
            return;
        }
        self.bytes.layer_for_lane();
        self.ends.layer_for_lane();
    }

    /// A module thread's table over `sealed`'s strings as sealed, adding strings of its own.
    pub fn view(sealed: &'static Self) -> Self {
        Self {
            bytes: if sealed.zygote_active { MapVec::view_frozen_base(&sealed.bytes) } else { MapVec::view(&sealed.bytes) },
            ends: if sealed.zygote_active { MapVec::view_frozen_base(&sealed.ends) } else { MapVec::view(&sealed.ends) },
            zygote_active: sealed.zygote_active,
            zygote_base: sealed.zygote_base,
            post_bytes: sealed.post_bytes.as_ref().map(MapVec::view),
            post_spans: sealed.post_spans.as_ref().map(MapVec::view),
        }
    }

    #[inline(never)]
    fn get_unlayered(&self, id: u32) -> &str {
        let i = id as usize;
        let start = if id == 0 { 0 } else { self.ends[i - 1] } as usize;
        let end = self.ends[i] as usize;
        utf8_unchecked(self.bytes.slice_range(start, end))
    }

    #[inline(always)]
    pub fn get(&self, id: u32) -> &str {
        let i = id as usize;
        if self.zygote_active {
            if i < self.zygote_base {
                return unchecked_entry(self.bytes.as_slice(), self.ends.as_slice(), id);
            }
            let &(start, len) = self.post_spans.as_ref().expect("post_spans").get(i - self.zygote_base).expect("StrTable index");
            let slice = self.post_bytes.as_ref().expect("post_bytes").slice_range(start as usize, (start + len) as usize);
            return utf8_unchecked(slice);
        }
        self.get_unlayered(id)
    }

    /// Append `s` and return its new id.
    #[inline]
    pub fn push(&self, s: &str) -> u32 {
        if self.zygote_active {
            let pb = self.post_bytes.as_ref().expect("post_bytes");
            let ps = self.post_spans.as_ref().expect("post_spans");
            let id = (self.zygote_base + ps.len()) as u32;
            let bytes = s.as_bytes();
            pb.align_pub_chunk(bytes.len());
            let start = u32::try_from(pb.len()).expect("string table byte offset fits in u32");
            pb.extend_from_slice_shared(bytes);
            let len = u32::try_from(bytes.len()).expect("string length fits in u32");
            ps.push_shared((start, len));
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
    fn page_sealed_mapvec_and_slab_across_epochs_and_lane_handoff() {
        // Test MapVec page-sealed contiguous append mapping + PageTail across epochs, oversized
        // slices, and lane handoff.
        let mut mv = MapVec::<u32, { 1 << 16 }>::default();
        mv.extend_from_slice(&[10, 20, 30]);
        {
            let zm = MapAllocation::reserve_append(1 << 16);
            mv.base_ptr = mv.mapping.ptr;
            mv.base = Some(mv.mapping.clone());
            mv.base_len = 3;
            mv.zygote_ptr = zm.ptr;
            mv.zygote = Some(zm);
            mv.zygote_flushed_len.set(3);
            mv.zygote_len = 3;
            mv.lane_start = usize::MAX;
            *mv.pub_tail.borrow_mut() = PageTail::new(1);
            mv.pub_tail_active = true;
        }
        let s0 = mv.len();
        let prefix_small: Vec<u32> = (0..100u32).map(|i| 1000 + i).collect();
        mv.write_pub_with_epoch(&prefix_small, 1);
        mv.len.set(s0 + prefix_small.len());
        // 1953 elements: 100 + 1953 = 2053 (non-multiple of 1024; stays contiguous in tail).
        let big: Vec<u32> = (0..1953u32).map(|i| i * 3 + 7).collect();
        let s1 = mv.len();
        mv.write_pub_with_epoch(&big, 1);
        mv.len.set(s1 + big.len());
        // Advance epoch to 2 and append 2 more elements (still contiguous in COW'd tail).
        let s2 = mv.len();
        mv.write_pub_with_epoch(&[99, 100], 2);
        mv.len.set(s2 + 2);
        assert_eq!(mv.slice_range(0, 3), &[10, 20, 30]);
        assert_eq!(mv.slice_range(s0, s0 + prefix_small.len()), prefix_small.as_slice());
        assert_eq!(mv.slice_range(s1, s1 + big.len()), big.as_slice());
        assert_eq!(mv.slice_range(s1 + 500, s1 + 505), &big[500..505]);
        assert_eq!(*mv.get(s1 + 1952).unwrap(), big[1952]);
        assert_eq!(mv.slice_range(s2, s2 + 2), &[99, 100]);
        // Push remaining 1017 elements to hit 3072 = 3 * 1024 -> flushes all 3 pages into zygote_mapping!
        let fill: Vec<u32> = (0..1017u32).map(|i| 50_000 + i).collect();
        let s3 = mv.len();
        mv.write_pub_with_epoch(&fill, 3);
        mv.len.set(s3 + fill.len());
        assert_eq!(mv.zygote_flushed_len.get(), 3 + 3072);
        // Add a small unflushed tail of 5 elements in epoch 4.
        let s4 = mv.len();
        mv.write_pub_with_epoch(&[1, 2, 3, 4, 5], 4);
        mv.len.set(s4 + 5);
        // Lane handoff: flushed 3072 in zygote_mapping + 5 in lane_tail_ptr + new lane writes in mapping.
        mv.layer_for_lane();
        assert_eq!(mv.lane_tail_len, 5);
        mv.push_shared(777);
        assert_eq!(mv.slice_range(0, 3), &[10, 20, 30]);
        assert_eq!(mv.slice_range(s0, s0 + prefix_small.len()), prefix_small.as_slice());
        assert_eq!(mv.slice_range(s1, s1 + big.len()), big.as_slice());
        assert_eq!(mv.slice_range(s1 + 500, s1 + 505), &big[500..505]);
        assert_eq!(mv.slice_range(s2, s2 + 2), &[99, 100]);
        assert_eq!(mv.slice_range(s4, s4 + 5), &[1, 2, 3, 4, 5]);
        assert_eq!(*mv.get(s4 + 5).unwrap(), 777);

        // Test Slab page-sealed contiguous append mapping across multiple pages, epochs, and lane handoff.
        const LOCAL_CAP: usize = 64;
        let mut slab = Slab::<u64, LOCAL_CAP>::new(4096);
        slab.persist(42);
        {
            let zm = MapAllocation::reserve_append(4095);
            slab.base_ptr = slab.mapping.ptr;
            slab.base_pptr = (slab.mapping.ptr as *const u64).wrapping_add(LOCAL_CAP);
            slab.base_mapping = Some(slab.mapping.clone());
            slab.base_plen = 1;
            slab.zygote_ptr = zm.ptr;
            slab.zygote_mapping = Some(zm);
            slab.zygote_flushed_plen.set(1);
            slab.zygote_plen = 1;
            slab.lane_start = usize::MAX;
            *slab.pub_tail.borrow_mut() = PageTail::new(1);
            slab.pub_tail_active = true;
        }
        // Flush 2 full pages (2 * 512 = 1024 u64s) + 17 tail elements across 1500 epochs.
        for i in 0..1041u64 {
            let p = slab.plen.get();
            slab.persist_pub_with_epoch(100 + i, i + 1);
            slab.plen.set(p + 1);
        }
        assert_eq!(slab.zygote_flushed_plen.get(), 1 + 1024);
        assert_eq!(*slab.persisted_at(0), 42);
        assert_eq!(slab.persisted_from(0), &[42]);
        assert_eq!(slab.persisted_from(1).len(), 1024);
        assert_eq!(slab.persisted_from(1025).len(), 17);
        for i in 0..1041u64 {
            assert_eq!(*slab.persisted_at(1 + i as usize), 100 + i);
        }
        slab.layer_for_lane();
        slab.persist_shared(9999);
        assert_eq!(slab.lane_tail_len, 17);
        assert_eq!(*slab.persisted_at(0), 42);
        for i in 0..1041u64 {
            assert_eq!(*slab.persisted_at(1 + i as usize), 100 + i);
        }
        assert_eq!(*slab.persisted_at(1042), 9999);
        assert_eq!(slab.persisted_from(1042), &[9999]);
    }
}
