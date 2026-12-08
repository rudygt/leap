//! Lean's runtime object layout (`lean.h` of Lean 4.35), so that objects of compacted `.olean` and `.ir`
//! images are used in place next to objects the interpreter allocates.
//!
//! A value is a pointer-sized word: a pointer to an object, or a scalar `n` boxed as `2n + 1`. Objects
//! start with Lean's header; a reference count of 0 marks a persistent object (from an image, or a
//! cached constant), which reference counting never touches.
use num_bigint::BigInt;
use num_traits::ToPrimitive;
use std::alloc::{Layout, alloc, dealloc};
use std::ptr;
use std::sync::atomic::{AtomicI32, AtomicPtr, AtomicUsize, Ordering};
use crate::layout;

#[repr(C)]
pub struct Header {
    pub(crate) rc: i32,
    pub cs_sz: u16,
    pub other: u8,
    pub tag: u8,
}

/// A Lean value: an object pointer or a boxed scalar.
pub type O = *mut Header;

/// The atomic view of a live object's reference count. A plain write requires that its thread
/// owns the object or has released its last reference.
#[inline(always)]
unsafe fn atomic_count<'a>(o: O) -> &'a AtomicI32 {
    unsafe { AtomicI32::from_ptr(&raw mut (*o).rc) }
}

/// The signed reference count of a live heap object. A negative count belongs to a shared object.
#[inline(always)]
pub unsafe fn ref_count(o: O) -> i32 {
    unsafe { atomic_count(o).load(Ordering::Relaxed) }
}

pub const MAX_CTOR_TAG: u8 = 243;
pub const PROMISE: u8 = 244;
pub const CLOSURE: u8 = 245;
pub const ARRAY: u8 = 246;
pub const STRUCT_ARRAY: u8 = 247;
pub const SCALAR_ARRAY: u8 = 248;
pub const STRING: u8 = 249;
pub const MPZ: u8 = 250;
pub const THUNK: u8 = 251;
pub const TASK: u8 = 252;
pub const REF: u8 = 253;
pub const EXTERNAL: u8 = 254;

/// `m_other` of a big number allocated here (its payload is a `BigInt`), as opposed to one of an image
/// (GMP's layout).
const MPZ_OURS: u8 = 0xab;

#[inline(always)]
pub fn is_scalar(o: O) -> bool {
    (o as usize) & 1 == 1
}
#[inline(always)]
pub fn bx(n: usize) -> O {
    ((n << 1) | 1) as O
}
#[inline(always)]
pub fn unbx(o: O) -> usize {
    (o as usize) >> 1
}
#[inline(always)]
pub unsafe fn tag(o: O) -> u8 {
    check_live(o, "tag");
    unsafe { (*o).tag }
}

/// Under `rc-check`, the object `LEAN_RT_WATCH` names (an address in hexadecimal): its allocation, reference
/// counting, stores and releases are printed with the IR functions running (the addresses of a run are
/// deterministic there, since nothing is freed).
#[cfg(feature = "rc-check")]
pub static WATCH: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
#[inline(always)]
pub fn watch(o: O, what: &str) {
    #[cfg(feature = "rc-check")]
    {
        let w = WATCH.load(std::sync::atomic::Ordering::Relaxed);
        if w != 0 && o as usize == w {
            let rc = if is_scalar(o) { 0 } else { unsafe { ref_count(o) } };
            let fr = crate::segv::frames();
            eprintln!("[watch] {what} rc {rc} tag {} in {fr}", unsafe { (*o).tag });
        }
    }
    #[cfg(not(feature = "rc-check"))]
    let _ = (o, what);
}

/// The reference count of a freed object under `rc-check`.
#[cfg(feature = "rc-check")]
const POISON: i32 = -0x5eadbeef;

/// Under `rc-check`: whether `o` is a freed object.
#[cfg(feature = "rc-check")]
#[inline(always)]
pub fn is_freed(o: O) -> bool {
    !is_scalar(o) && !o.is_null() && unsafe { ref_count(o) == POISON }
}

/// Under `rc-check`: that `o` (an object) is live.
#[inline(always)]
pub fn check_live(o: O, what: &str) {
    #[cfg(feature = "rc-check")]
    unsafe {
        if is_freed(o) {
            eprintln!("rc-check: {what} of a freed object {o:?} (tag {}), in {}:\n{}", (*o).tag, crate::segv::frames(),
                std::backtrace::Backtrace::force_capture());
            libc::raise(libc::SIGSEGV);
        }
    }
    #[cfg(not(feature = "rc-check"))]
    let _ = (o, what);
}
#[inline(always)]
pub unsafe fn other(o: O) -> u8 {
    unsafe { (*o).other }
}
/// The top bit of `m_other` on an array, scalar array or string: the linearity mark `markLinear` sets. Every copy of
/// a marked value is marked; copying a shared marked value is an error under `LEAN_ABORT_ON_NONLINEAR`.
pub const LINEAR_MARK: u8 = 0x80;
#[inline(always)]
pub unsafe fn is_marked_linear(o: O) -> bool {
    unsafe { (*o).other & LINEAR_MARK != 0 }
}
/// Mark `o`, which must be exclusive, linear.
#[inline(always)]
pub unsafe fn set_linear_mark(o: O) {
    unsafe { (*o).other |= LINEAR_MARK }
}
/// Give `copy`, a fresh copy of `src`, `src`'s linearity mark.
#[inline(always)]
pub unsafe fn carry_linear_mark(src: O, copy: O) {
    unsafe {
        if is_marked_linear(src) {
            set_linear_mark(copy);
        }
    }
}
/// Check that `src`, about to be copied because it is shared, is not marked linear (`what` names its kind), when
/// `LEAN_ABORT_ON_NONLINEAR` asks for the check.
pub unsafe fn check_linear(src: O, what: &str) {
    if unsafe { is_marked_linear(src) } && std::env::var_os("LEAN_ABORT_ON_NONLINEAR").is_some() {
        // Written to the stream itself, as `lean_internal_panic` does: `eprintln!` goes to a test harness's capture,
        // which the exit discards.
        use std::io::Write;
        let _ = writeln!(std::io::stderr().lock(), "INTERNAL PANIC: {what} was used non-linearly");
        std::process::exit(1);
    }
}
/// The element size of a scalar array.
#[inline(always)]
pub unsafe fn sarray_elem(o: O) -> usize {
    unsafe { ((*o).other & !LINEAR_MARK) as usize }
}
/// `lean_obj_tag`: the constructor index of a boxed scalar or an object.
#[inline(always)]
pub fn obj_tag(o: O) -> usize {
    if is_scalar(o) { unbx(o) } else { unsafe { (*o).tag as usize } }
}
#[inline(always)]
pub unsafe fn is_persistent(o: O) -> bool {
    unsafe { ref_count(o) == 0 }
}

// Allocation.
//
// Cells up to `SMALL` bytes come from per-thread free lists by size class (multiples of 8 bytes), carved from
// chunks; larger ones come from the global allocator. Empty chunks can be returned at declaration boundaries.
// A cell is freed with the size it was allocated with, which `byte_size` recomputes from the object.

const SMALL: usize = 512;
const CHUNK: usize = 1 << 16;
// Bit zero locks the process-wide layout as soon as an allocator starts. All threads use the same
// alignment, including when a cell is released by a thread other than its allocator.
static CHUNK_LAYOUT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(CHUNK);

/// File builds reclaim declaration scratch between commands. Page-sized chunks keep a retained export
/// from pinning a large scratch chunk. Set the layout before ordinary Lean small-object allocation.
pub fn prepare_file_build_allocator() {
    CHUNK_LAYOUT.compare_exchange(CHUNK, 1 << 12, std::sync::atomic::Ordering::Relaxed,
        std::sync::atomic::Ordering::Relaxed).expect("file-build allocator initialized before Lean objects");
}

/// Cold-path metadata at the start of each aligned chunk. Only its owning thread mutates it.
struct Chunk {
    owner: usize,
    used: usize,
    free: usize,
}

const CHUNK_HEADER: usize = std::mem::size_of::<Chunk>();
static NEXT_OWNER: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(1);

/// Immutable cache objects use their own bump storage for the process lifetime.
struct Permanent {
    next: *mut u8,
    end: *mut u8,
    reserved: usize,
    live: usize,
}

impl Permanent {
    const fn new() -> Self { Self { next: ptr::null_mut(), end: ptr::null_mut(), reserved: 0, live: 0 } }
}

struct Free {
    /// The head of each size class's list; a free cell's first word is the next one.
    heads: [*mut u8; SMALL / 8 + 1],
    /// The unused rest of the current chunk.
    next: *mut u8,
    end: *mut u8,
    /// Lean's heartbeats: the objects counted by kind ([`count_object`]), and what the host adds.
    beats: u64,
    /// Bytes in the small-object arena and the unused tails of its completed chunks.
    reserved: usize,
    tails: usize,
    chunks: Vec<*mut Chunk>,
    chunk_size: usize,
    owner: usize,
    reclaim_at: usize,
    permanent: Permanent,
}

impl Free {
    const fn new() -> Self {
        Self { heads: [ptr::null_mut(); SMALL / 8 + 1], next: ptr::null_mut(), end: ptr::null_mut(), beats: 0, reserved: 0, tails: 0,
            chunks: Vec::new(), chunk_size: 0, owner: 0, reclaim_at: 64 << 20, permanent: Permanent::new() }
    }
}

thread_local! {
    static FREE: std::cell::UnsafeCell<Free> = const { std::cell::UnsafeCell::new(Free::new()) };
}

/// In a forked process: this thread's small objects come from chunks of its own. The inherited chunks, their free cells
/// and the current chunk's unused rest are left as they are, shared with the processes forked alike: allocating into
/// them, or counting their cells to release empty ones, would write their pages and so copy them.
pub fn after_fork() {
    FREE.with(|f| unsafe {
        let f = &mut *f.get();
        f.heads = [ptr::null_mut(); SMALL / 8 + 1];
        f.next = ptr::null_mut();
        f.end = ptr::null_mut();
        f.chunks = Vec::new();
        f.reserved = 0;
        f.tails = 0;
        f.reclaim_at = 64 << 20;
        // Inherited chunks belong to another owner: this thread neither counts nor releases them.
        f.owner = NEXT_OWNER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        f.permanent = Permanent::new();
    })
}

/// A small object's shape in the structure census: its tag; for a constructor, its object fields, its scalar bytes and
/// the kinds of its first two fields ([`field_kind`]).
pub type CensusShape = (u8, u16, u16, u16, u16);

/// The kind of a field in a [`CensusShape`]: 0 a boxed scalar, 1 null, else 2 plus the object's tag, plus 0x100 when
/// it is persistent (an image's or a region's).
fn field_kind(x: Ref<'_>) -> u16 {
    if x.is_scalar() { return 0; }
    if x.addr() == 0 { return 1; }
    (if x.is_persistent() { 0x100 } else { 0 }) | (x.obj_tag() as u16 + 2)
}

/// The structure census (`LEAP_STRUCTURE_CENSUS`, census builds only): this thread's live small objects in the chunks
/// it owns, by shape, each with its count and bytes; and the bytes of its free cells. Each cell of a chunk's used part
/// is on a free list or a live object, so the walk steps from cell to cell by [`Ref::cell_size`].
pub fn census_small_objects() -> (rustc_hash::FxHashMap<CensusShape, (usize, usize)>, usize) {
    // SAFETY: on the thread that owns them and between its allocations, the free lists, the chunks and their headers
    // are this allocator's own, as `small_object_memory` reads them; a cell of a chunk's used part not on a free list
    // is a live object, which `Ref::from_raw` borrows for the walk.
    FREE.with(|f| unsafe {
        let f = &*f.get();
        let mut free: rustc_hash::FxHashMap<usize, usize> = Default::default();
        for (class, &head) in f.heads.iter().enumerate() {
            let mut cell = head;
            while !cell.is_null() {
                free.insert(cell as usize, class * 8);
                cell = *(cell as *const *mut u8);
            }
        }
        let (mut shapes, mut free_bytes) = (rustc_hash::FxHashMap::default(), 0usize);
        for &chunk in &f.chunks {
            let start = chunk as usize + CHUNK_HEADER;
            let end = if chunk as usize + f.chunk_size == f.end as usize { f.next as usize } else { start + (*chunk).used };
            let mut p = start;
            while p < end {
                let size = match free.get(&p) {
                    Some(&size) => { free_bytes += size; size }
                    None => {
                        let r = Ref::from_raw(p as O);
                        let size = r.cell_size();
                        let shape = match r.object_kind() {
                            ObjKind::Ctor(t) => {
                                let n = r.num_objs();
                                let kind = |i: usize| if i < n { field_kind(r.field(i)) } else { 0 };
                                (t, n as u16, size.saturating_sub(8 + 8 * n) as u16, kind(0), kind(1))
                            }
                            _ => (r.obj_tag() as u8, 0, 0, 0, 0),
                        };
                        let e = shapes.entry(shape).or_insert((0usize, 0usize));
                        e.0 += 1;
                        e.1 += size;
                        size
                    }
                };
                if size == 0 { break; }
                p += size;
            }
        }
        (shapes, free_bytes)
    })
}

/// Bytes reserved by this thread's small-object allocator.
pub fn small_object_reserved() -> usize { FREE.with(|f| unsafe { let f = &*f.get(); f.reserved + f.permanent.reserved }) }

/// Reserved bytes and live bytes, excluding free-list cells and unused chunk tails. Scans the free lists.
pub fn small_object_memory() -> (usize, usize) {
    FREE.with(|f| unsafe {
        let f = &*f.get();
        let chunk_size = CHUNK_LAYOUT.load(Ordering::Relaxed) & !1;
        let mut unused = f.tails + (f.end as usize - f.next as usize) + f.chunks.len() * CHUNK_HEADER;
        for (class, &head) in f.heads.iter().enumerate() {
            let mut cell = head;
            while !cell.is_null() {
                let chunk = (cell as usize & !(chunk_size - 1)) as *const Chunk;
                if (*chunk).owner == f.owner { unused += class * 8; }
                cell = *(cell as *const *mut u8);
            }
        }
        (f.reserved + f.permanent.reserved, f.reserved - unused + f.permanent.live)
    })
}

/// Return completely empty small-object chunks at a declaration boundary. Geometric scan intervals bound
/// the free-list traversal when live objects occupy most chunks. Allocation and release keep their fast paths.
pub fn release_unused_small_objects() -> usize {
    FREE.with(|f| unsafe {
        let f = &mut *f.get();
        if f.reserved < f.reclaim_at { return 0; }
        let released = release_empty_chunks(f);
        f.reclaim_at = (f.reserved * 2).max(64 << 20);
        released
    })
}

fn release_empty_chunks(f: &mut Free) -> usize {
    if f.chunks.is_empty() { return 0; }
    unsafe {
        let chunk_size = f.chunk_size;
        let current = (f.end as usize).checked_sub(chunk_size);
        if let Some(base) = current { (*(base as *mut Chunk)).used = f.next as usize - base - CHUNK_HEADER; }
        for &chunk in &f.chunks { (*chunk).free = 0; }
        for (class, &head) in f.heads.iter().enumerate() {
            let mut cell = head;
            while !cell.is_null() {
                let chunk = (cell as usize & !(chunk_size - 1)) as *mut Chunk;
                // A cross-thread free can place another allocator's cells on this free list. Its immutable
                // owner is readable, but only this thread's chunk counters may be read or modified.
                if (*chunk).owner == f.owner { (*chunk).free += class * 8; }
                cell = *(cell as *const *mut u8);
            }
        }
        let empty = f.chunks.iter().filter(|&&chunk| {
            #[cfg(feature = "heap-check")]
            if (*chunk).free > (*chunk).used { heap_check::overfull(chunk as *mut u8, (*chunk).free, (*chunk).used); }
            debug_assert!((*chunk).free <= (*chunk).used);
            (*chunk).free == (*chunk).used
        }).count();
        if empty == 0 { return 0; }
        // Unlink every cell of an empty chunk before returning any chunk to the allocator.
        for (_class, head) in f.heads.iter_mut().enumerate() {
            let mut link = head as *mut *mut u8;
            let _list = link;
            let mut cell = *link;
            while !cell.is_null() {
                let next = *(cell as *const *mut u8);
                let chunk = (cell as usize & !(chunk_size - 1)) as *mut Chunk;
                if (*chunk).owner == f.owner && (*chunk).free == (*chunk).used {
                    *link = next;
                    #[cfg(feature = "heap-check")]
                    if link != _list { heap_check::relinked(link as *mut u8, _class); }
                } else {
                    link = cell as *mut *mut u8;
                }
                cell = next;
            }
        }
        f.chunks.retain(|&chunk| {
            if (*chunk).free != (*chunk).used { return true; }
            if Some(chunk as usize) == current {
                f.next = ptr::null_mut();
                f.end = ptr::null_mut();
            } else {
                f.tails -= chunk_size - CHUNK_HEADER - (*chunk).used;
            }
            dealloc(chunk as *mut u8, Layout::from_size_align_unchecked(chunk_size, chunk_size));
            false
        });
        let released = empty * chunk_size;
        f.reserved -= released;
        released
    }
}

/// The calling thread's small-object free lists and heartbeat count, for code that allocates inline (native code):
/// `heads[c]` lists the free cells of `8c` bytes, up to [`SMALL_BYTES`]. Inline allocation pops a cell and counts a
/// heartbeat, as `alloc_ctor` does (a constructor object is counted), and calls `alloc_ctor` when the list is empty.
pub fn small_lists() -> (*mut *mut u8, *mut u64) {
    FREE.with(|f| unsafe {
        let f = &mut *f.get();
        (f.heads.as_mut_ptr(), &mut f.beats as *mut u64)
    })
}

/// The largest cell size of the small-object free lists.
pub const SMALL_BYTES: usize = SMALL;

/// One heartbeat for an object of a kind Lean's runtime makes with `lean_alloc_small_object` (constructor objects,
/// thunks, tasks, promises, references, externals, big numbers), at any size. Closures, arrays, scalar arrays and
/// strings (`lean_alloc_object`) are not counted.
#[inline(always)]
pub fn count_object() {
    add_heartbeats(1)
}

/// This thread's heartbeat count (`IO.getNumHeartbeats`).
pub fn heartbeats() -> u64 {
    FREE.with(|f| unsafe { (*f.get()).beats })
}
/// Count `n` more heartbeats: the host's allocations Lean's would make.
#[inline(always)]
pub fn add_heartbeats(n: u64) {
    FREE.with(|f| unsafe { (*f.get()).beats += n })
}
/// `IO.setNumHeartbeats`.
pub fn set_heartbeats(n: u64) {
    FREE.with(|f| unsafe { (*f.get()).beats = n })
}

/// Under `heap-check`: the integrity of the small-object free lists. A free cell of `8 * class` bytes, `class` at least 2,
/// holds after its link a check word of its address and link, and [`heap_check::FILL`] in its other words.
#[cfg(feature = "heap-check")]
pub mod heap_check {
    const KEY: usize = 0x9e37_79b9_7f4a_7c15;
    pub const FILL: usize = 0xf7ee_f7ee_f7ee_f7ee;

    fn check_word(cell: usize, next: usize) -> usize {
        next ^ cell.rotate_left(17) ^ KEY
    }

    unsafe fn holds_free_marks(cell: *mut u8, class: usize) -> bool {
        let w = cell as *const usize;
        unsafe { *w.add(1) == check_word(cell as usize, *w) && (2..class).all(|i| *w.add(i) == FILL) }
    }

    #[cold]
    fn report(what: &str, cell: *mut u8, class: usize) -> ! {
        let w = cell as *const usize;
        let words: Vec<String> = (0..class.min(16)).map(|i| format!("{:#018x}", unsafe { *w.add(i) })).collect();
        eprintln!("heap-check: a free cell of {} bytes at {cell:?} {what}; its words: {}\nin {}:\n{}", 8 * class,
            words.join(" "), crate::segv::frames(), std::backtrace::Backtrace::force_capture());
        std::process::abort()
    }

    /// Before `cell` of `8 * class` bytes joins a free list: it is not free already.
    pub unsafe fn freeing(cell: *mut u8, class: usize) {
        if class >= 2 && unsafe { holds_free_marks(cell, class) } {
            report("is freed again", cell, class);
        }
    }

    /// `cell`, of `8 * class` bytes, is free with the link it now holds.
    pub unsafe fn mark(cell: *mut u8, class: usize) {
        if class < 2 { return; }
        let w = cell as *mut usize;
        unsafe {
            *w.add(1) = check_word(cell as usize, *w);
            for i in 2..class { *w.add(i) = FILL; }
        }
    }

    /// `cell`, of `8 * class` bytes, leaves its free list: it holds what freeing it left.
    pub unsafe fn taking(cell: *mut u8, class: usize) {
        if class >= 2 && !unsafe { holds_free_marks(cell, class) } {
            report("was written after it was freed", cell, class);
        }
    }

    /// Chunk reclamation found more free bytes on this thread's lists in the chunk at `chunk` than it ever handed out:
    /// a cell of it is on the lists twice.
    #[cold]
    pub fn overfull(chunk: *mut u8, free: usize, used: usize) -> ! {
        eprintln!("heap-check: the chunk at {chunk:?} has {free} bytes on the free lists of the {used} it handed out (a cell \
            listed twice)\nin {}:\n{}", crate::segv::frames(), std::backtrace::Backtrace::force_capture());
        std::process::abort()
    }

    /// `cell`, of `8 * class` bytes, links to another cell now: its check word follows.
    pub unsafe fn relinked(cell: *mut u8, class: usize) {
        if class < 2 { return; }
        let w = cell as *mut usize;
        unsafe { *w.add(1) = check_word(cell as usize, *w) }
    }
}

#[inline(always)]
pub(crate) unsafe fn raw_alloc(sz: usize) -> O {
    if sz > SMALL {
        return unsafe { big_alloc(sz) };
    }
    let c = (sz + 7) / 8;
    FREE.with(|f| unsafe {
        let f = &mut *f.get();
        let h = f.heads[c];
        if !h.is_null() {
            #[cfg(feature = "heap-check")]
            heap_check::taking(h, c);
            f.heads[c] = *(h as *mut *mut u8);
            return h as O;
        }
        carve(f, 8 * c)
    })
}

/// Allocate a cache object, counted as ordinary allocation of its kind is.
unsafe fn permanent_alloc(sz: usize) -> O {
    if sz > SMALL { return unsafe { big_alloc(sz) }; }
    FREE.with(|f| unsafe {
        let f = &mut *f.get();
        let p = &mut f.permanent;
        let bytes = align8(sz);
        if p.end as usize - (p.next as usize) < bytes {
            let chunk = alloc(Layout::from_size_align_unchecked(CHUNK, 8));
            if chunk.is_null() { panic!("out of memory"); }
            p.next = chunk;
            p.end = chunk.add(CHUNK);
            p.reserved += CHUNK;
        }
        let object = p.next;
        p.next = object.add(bytes);
        p.live += bytes;
        object as O
    })
}

#[cold]
unsafe fn carve(f: &mut Free, sz: usize) -> O {
    unsafe {
        if f.chunk_size == 0 {
            f.chunk_size = CHUNK_LAYOUT.fetch_or(1, std::sync::atomic::Ordering::Relaxed) & !1;
        }
        let chunk_size = f.chunk_size;
        if (f.end as usize) - (f.next as usize) < sz {
            if !f.next.is_null() {
                (**f.chunks.last().expect("current small-object chunk")).used =
                    f.next as usize - (f.end as usize - chunk_size) - CHUNK_HEADER;
            }
            f.tails += (f.end as usize) - (f.next as usize);
            f.reserved += chunk_size;
            f.next = alloc(Layout::from_size_align_unchecked(chunk_size, chunk_size));
            if f.next.is_null() { panic!("out of memory"); }
            f.end = f.next.add(chunk_size);
            if f.owner == 0 { f.owner = NEXT_OWNER.fetch_add(1, std::sync::atomic::Ordering::Relaxed); }
            let chunk = f.next as *mut Chunk;
            chunk.write(Chunk { owner: f.owner, used: 0, free: 0 });
            f.chunks.push(chunk);
            f.next = f.next.add(CHUNK_HEADER);
        }
        let p = f.next;
        f.next = p.add(sz);
        p as O
    }
}

#[cold]
unsafe fn big_alloc(sz: usize) -> O {
    unsafe {
        let p = alloc(Layout::from_size_align_unchecked(sz, 8)) as O;
        if p.is_null() {
            panic!("out of memory");
        }
        p
    }
}

#[inline(always)]
unsafe fn raw_free(o: O, sz: usize) {
    #[cfg(feature = "rc-check")]
    unsafe {
        let _ = sz;
        (*o).rc = POISON;
    }
    #[cfg(not(feature = "rc-check"))]
    unsafe {
        if sz > SMALL {
            dealloc(o as *mut u8, Layout::from_size_align_unchecked(sz, 8));
            return;
        }
        let c = (sz + 7) / 8;
        #[cfg(feature = "heap-check")]
        heap_check::freeing(o as *mut u8, c);
        FREE.with(|f| {
            let f = &mut *f.get();
            *(o as *mut *mut u8) = f.heads[c];
            #[cfg(feature = "heap-check")]
            heap_check::mark(o as *mut u8, c);
            f.heads[c] = o as *mut u8;
        });
    }
}
#[inline(always)]
fn align8(n: usize) -> usize {
    (n + 7) & !7
}
unsafe fn init(o: O, tag: u8, other: u8, cs_sz: u16) {
    unsafe {
        (*o).rc = 1;
        (*o).tag = tag;
        (*o).other = other;
        (*o).cs_sz = cs_sz;
    }
}

/// `lean_alloc_ctor`, with the scalar area zeroed (fields not set read as 0, `false`).
pub unsafe fn alloc_ctor(tag: u8, num_objs: usize, scalar_sz: usize) -> O {
    let sz = align8(8 + 8 * num_objs + scalar_sz);
    count_object();
    unsafe { let o = raw_alloc(sz); init_ctor(o, tag, num_objs, sz); o }
}

/// A persistent 2-field constructor with one `u64` scalar for process-lifetime, context-independent caches.
/// Not counted: whether a cache already holds an object depends on what the process did before, and the cache is the
/// runtime's own, not an allocation of the Lean code it serves.
pub fn cached_ctor_u64(tag: u8, a: Ref<'static>, b: Ref<'static>, scalar: u64) -> Ref<'static> {
    let sz = align8(8 + 16 + 8);
    let o = unsafe {
        let o = permanent_alloc(sz);
        init_ctor(o, tag, 2, sz);
        (*o).rc = 0;
        ctor_set(o, 0, a.0);
        ctor_set(o, 1, b.0);
        *(ctor_scalar(o, 2, 0) as *mut u64) = scalar;
        o
    };
    Ref(o, std::marker::PhantomData)
}

#[inline(always)]
unsafe fn init_ctor(o: O, tag: u8, num_objs: usize, sz: usize) {
    unsafe {
        init(o, tag, num_objs as u8, sz as u16);
        // The scalar area is whole words, usually few.
        let w = (o as *mut u64).add(1 + num_objs);
        match (sz - 8 - 8 * num_objs) / 8 {
            0 => {}
            1 => *w = 0,
            2 => {
                *w = 0;
                *w.add(1) = 0;
            }
            n => ptr::write_bytes(w, 0, n),
        }
        watch(o, "alloc_ctor");
    }
}

#[inline(always)]
pub unsafe fn ctor_num_objs(o: O) -> usize {
    unsafe { (*o).other as usize }
}
#[inline(always)]
pub unsafe fn ctor_objs(o: O) -> *mut O {
    unsafe { (o as *mut u8).add(layout::HEADER as usize) as *mut O }
}
#[inline(always)]
pub unsafe fn ctor_get(o: O, i: usize) -> O {
    check_live(o, "field read");
    unsafe { *ctor_objs(o).add(i) }
}
#[inline(always)]
pub unsafe fn ctor_set(o: O, i: usize, v: O) {
    watch(o, "ctor_set");
    watch(v, "stored by ctor_set");
    unsafe { *ctor_objs(o).add(i) = v }
}
/// The address of byte `off` of the scalar area past the first `n` pointer-sized fields
/// (the IR's `sproj[n, off]`).
#[inline(always)]
pub unsafe fn ctor_scalar(o: O, n: usize, off: usize) -> *mut u8 {
    unsafe { (o as *mut u8).add(8 + 8 * n + off) }
}

/// [`empty_array_literal`], borrowed for good.
#[inline(always)]
pub fn empty_array() -> Ref<'static> {
    Ref(empty_array_literal(), std::marker::PhantomData)
}

/// The closed Lean literal `#[]`. Like an array in a compacted image, it is shared and updates copy it.
#[inline(always)]
pub fn empty_array_literal() -> O {
    #[repr(C)]
    struct EmptyArray { header: std::cell::UnsafeCell<Header>, size: usize, capacity: usize }
    // SAFETY: the persistent array never changes. Its count must be addressable as atomic storage.
    unsafe impl Sync for EmptyArray {}
    static EMPTY: EmptyArray = EmptyArray {
        header: std::cell::UnsafeCell::new(Header { rc: 0, cs_sz: 0, other: 0, tag: ARRAY }),
        size: 0, capacity: 0,
    };
    EMPTY.header.get()
}

pub unsafe fn alloc_array(size: usize, cap: usize) -> O {
    unsafe {
        let o = raw_alloc(24 + 8 * cap);
        init(o, ARRAY, 0, 0);
        *((o as *mut u8).add(layout::ARRAY_SIZE as usize) as *mut usize) = size;
        *((o as *mut u8).add(layout::ARRAY_CAPACITY as usize) as *mut usize) = cap;
        o
    }
}
#[inline(always)]
pub unsafe fn array_size(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::ARRAY_SIZE as usize) as *const usize) }
}
#[inline(always)]
pub unsafe fn set_array_size(o: O, n: usize) {
    unsafe { *((o as *mut u8).add(layout::ARRAY_SIZE as usize) as *mut usize) = n }
}
#[inline(always)]
pub unsafe fn array_cap(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::ARRAY_CAPACITY as usize) as *const usize) }
}
#[inline(always)]
pub unsafe fn array_data(o: O) -> *mut O {
    unsafe { (o as *mut u8).add(layout::ARRAY_DATA as usize) as *mut O }
}
#[inline(always)]
pub unsafe fn array_get(o: O, i: usize) -> O {
    unsafe { *array_data(o).add(i) }
}

/// A scalar array of `elem` bytes per element (`ByteArray`, `FloatArray`).
pub unsafe fn alloc_sarray(elem: usize, size: usize, cap: usize) -> O {
    unsafe {
        let o = raw_alloc(24 + elem * cap);
        init(o, SCALAR_ARRAY, elem as u8, 0);
        *((o as *mut u8).add(layout::ARRAY_SIZE as usize) as *mut usize) = size;
        *((o as *mut u8).add(layout::ARRAY_CAPACITY as usize) as *mut usize) = cap;
        o
    }
}
#[inline(always)]
pub unsafe fn sarray_data(o: O) -> *mut u8 {
    unsafe { (o as *mut u8).add(layout::ARRAY_DATA as usize) }
}

/// A string object for `s`, with capacity `cap` bytes (at least `s.len() + 1`).
pub unsafe fn alloc_string_cap(s: &[u8], cap: usize, len_chars: usize) -> O {
    unsafe { let o = raw_alloc(32 + cap); init_string(o, s, cap, len_chars); o }
}

#[inline(always)]
unsafe fn init_string(o: O, s: &[u8], cap: usize, len_chars: usize) {
    unsafe {
        init(o, STRING, 0, 0);
        let p = o as *mut u8;
        *(p.add(layout::STRING_SIZE as usize) as *mut usize) = s.len() + 1;
        *(p.add(layout::STRING_CAPACITY as usize) as *mut usize) = cap;
        *(p.add(layout::STRING_LENGTH as usize) as *mut usize) = len_chars;
        ptr::copy_nonoverlapping(s.as_ptr(), p.add(layout::STRING_DATA as usize), s.len());
        *p.add(32 + s.len()) = 0;
    }
}

pub fn mk_string(s: &str) -> O {
    unsafe { alloc_string_cap(s.as_bytes(), s.len() + 1, s.chars().count()) }
}

/// A persistent string in immutable-cache storage.
pub fn mk_cached_string(s: &str) -> O {
    unsafe {
        let cap = s.len() + 1;
        let o = permanent_alloc(32 + cap);
        init_string(o, s.as_bytes(), cap, s.chars().count());
        (*o).rc = 0;
        o
    }
}

/// A persistent string in immutable-cache storage, borrowed for the rest of the process.
pub fn cached_string(s: &str) -> Ref<'static> {
    Ref(mk_cached_string(s), std::marker::PhantomData)
}

/// The bytes of a string object, without the terminator.
#[inline(always)]
pub unsafe fn str_bytes<'a>(o: O) -> &'a [u8] {
    unsafe {
        let p = o as *mut u8;
        std::slice::from_raw_parts(p.add(layout::STRING_DATA as usize), *(p.add(layout::STRING_SIZE as usize) as *const usize) - 1)
    }
}
#[inline(always)]
pub unsafe fn str_ref<'a>(o: O) -> &'a str {
    unsafe { std::str::from_utf8_unchecked(str_bytes(o)) }
}
#[inline(always)]
pub unsafe fn str_size(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::STRING_SIZE as usize) as *const usize) }
}
#[inline(always)]
pub unsafe fn str_cap(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::STRING_CAPACITY as usize) as *const usize) }
}
#[inline(always)]
pub unsafe fn str_len(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::STRING_LENGTH as usize) as *const usize) }
}

/// A closure of `arity` arguments of which `fixed` are given; `fun` is the interpreter's function id.
pub unsafe fn alloc_closure(fun: usize, arity: u16, fixed: u16) -> O {
    unsafe {
        let o = raw_alloc(24 + 8 * fixed as usize);
        init(o, CLOSURE, 0, 0);
        let p = o as *mut u8;
        *(p.add(layout::CLOSURE_FUN as usize) as *mut usize) = fun;
        *(p.add(layout::CLOSURE_ARITY as usize) as *mut u16) = arity;
        *(p.add(layout::CLOSURE_FIXED as usize) as *mut u16) = fixed;
        o
    }
}
#[inline(always)]
pub unsafe fn closure_fun(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::CLOSURE_FUN as usize) as *const usize) }
}
#[inline(always)]
pub unsafe fn closure_arity(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::CLOSURE_ARITY as usize) as *const u16) as usize }
}
#[inline(always)]
pub unsafe fn closure_fixed(o: O) -> usize {
    unsafe { *((o as *mut u8).add(layout::CLOSURE_FIXED as usize) as *const u16) as usize }
}
#[inline(always)]
pub unsafe fn closure_args(o: O) -> *mut O {
    unsafe { (o as *mut u8).add(layout::CLOSURE_ARGS as usize) as *mut O }
}

/// The `other` byte of a cell with a context word (`cell_context`).
pub const CELL_CONTEXT_MARK: u8 = 0xc7;
/// A cell whose contents may be read outside the native context that created it.
pub const ESCAPED_CONTEXT: usize = usize::MAX;

/// A one-field cell: `ST.Ref`, or a thunk or task (value, and for a thunk the closure computing it).
/// The runtime's allocation appends a native context identity to Lean's cell layout.
unsafe fn alloc_cell(tag: u8, v: O, f: O) -> O {
    count_object();
    unsafe {
        let o = raw_alloc(32);
        init(o, tag, CELL_CONTEXT_MARK, 32);
        *((o as *mut u8).add(layout::CELL_VALUE as usize) as *mut O) = v;
        *((o as *mut u8).add(layout::CELL_FUN as usize) as *mut O) = f;
        *((o as *mut u8).add(layout::CELL_CONTEXT as usize) as *mut usize) = 0;
        o
    }
}
#[inline(always)]
unsafe fn cell_context(o: O) -> usize {
    unsafe {
        if (*o).other == CELL_CONTEXT_MARK { *((o as *mut u8).add(layout::CELL_CONTEXT as usize) as *const usize) }
        else { ESCAPED_CONTEXT }
    }
}
#[inline(always)]
unsafe fn set_cell_context(o: O, context: usize) {
    unsafe {
        if (*o).other == CELL_CONTEXT_MARK { *((o as *mut u8).add(layout::CELL_CONTEXT as usize) as *mut usize) = context; }
    }
}
#[inline(always)]
pub unsafe fn cell_val(o: O) -> *mut O {
    unsafe { (o as *mut u8).add(layout::CELL_VALUE as usize) as *mut O }
}

/// Persistent references also communicate between threads, even though their count does not change.
#[inline(always)]
pub unsafe fn shared_ref(o: O) -> bool {
    unsafe { ref_count(o) <= 0 }
}

/// The atomic payload of a cell that has been published.
unsafe fn published_cell_value<'a>(o: O) -> &'a AtomicPtr<Header> {
    unsafe { AtomicPtr::from_ptr(cell_val(o)) }
}

/// Read a reference, taking its ownership token if requested.
#[inline(always)]
pub unsafe fn read_ref(o: O, take: bool) -> O {
    unsafe {
        if shared_ref(o) { return read_shared_ref(o, take); }
        let slot = cell_val(o);
        let value = *slot;
        assert!(!value.is_null(), "an empty reference");
        if take { *slot = ptr::null_mut(); } else { inc(value); }
        value
    }
}

#[cold]
unsafe fn read_shared_ref(o: O, take: bool) -> O {
    unsafe {
        let payload = published_cell_value(o);
        loop {
            // Taking the cell's reference keeps the object alive until we can duplicate it.
            let value = payload.swap(ptr::null_mut(), Ordering::Acquire);
            if !value.is_null() {
                if !take {
                    inc(value);
                    let empty = payload.swap(value, Ordering::Release);
                    assert!(empty.is_null(), "the shared reference is empty until its reader restores it");
                }
                return value;
            }
            std::hint::spin_loop();
        }
    }
}

/// Give an empty shared cell its new value. The caller holds the token moved out by `take`.
pub(crate) unsafe fn put_shared_ref(o: O, value: O) {
    mark_mt(value);
    let slot = unsafe { published_cell_value(o) };
    assert!(slot.compare_exchange(ptr::null_mut(), value, Ordering::Release, Ordering::Relaxed).is_ok(),
        "put on a shared reference requires taking its old value");
}

#[inline(always)]
unsafe fn cell_fun(o: O) -> *mut O {
    unsafe { (o as *mut u8).add(layout::CELL_FUN as usize) as *mut O }
}

/// A task's result and action are published between schedulers. Pending tasks have shared counts from creation.
// Heap values are eight-byte aligned and boxed scalars are odd, so this word cannot be a Lean value.
const OBSERVED_PENDING_TASK: O = 2 as O;
const CONVERTED_TASK_RESULT: usize = 1;
const STABLE_TASK_RESULT: usize = 2;

unsafe fn task_context<'a>(o: O) -> Option<&'a AtomicUsize> {
    if unsafe { (*o).other } != CELL_CONTEXT_MARK { return None; }
    Some(unsafe { AtomicUsize::from_ptr((o as *mut u8).add(layout::CELL_CONTEXT as usize) as *mut usize) })
}

pub unsafe fn task_result(o: O) -> O {
    let result = unsafe { AtomicPtr::from_ptr(cell_val(o)).load(Ordering::Acquire) };
    if result == OBSERVED_PENDING_TASK { ptr::null_mut() } else { result }
}

/// Read a thunk's published value. Once a thunk has a value, it owns it for the remainder of its lifetime.
pub unsafe fn thunk_value(o: O) -> O {
    unsafe {
        if ref_count(o) <= 0 { published_cell_value(o).load(Ordering::Acquire) } else { *cell_val(o) }
    }
}

/// Result of attempting to publish a local task result before another runtime observes the task.
pub enum TaskLocalPublish {
    Published,
    Observed(Obj),
    AlreadyResolved,
}

/// An external object: a kind and a payload, both chosen by the host (store handles).
pub unsafe fn alloc_external(kind: usize, data: usize) -> O {
    count_object();
    unsafe {
        let o = raw_alloc(24);
        init(o, EXTERNAL, 0, 24);
        *((o as *mut u8).add(layout::EXTERNAL_KIND as usize) as *mut usize) = kind;
        *((o as *mut u8).add(layout::EXTERNAL_DATA as usize) as *mut usize) = data;
        o
    }
}

const EXTERNAL_OWNED: u8 = 1;
static EXTERNAL_FINALIZERS: [std::sync::atomic::AtomicUsize; 256] =
    [const { std::sync::atomic::AtomicUsize::new(0) }; 256];
use crate::native::{EXTERNAL_FIELDS, EXTERNAL_FIELD_COUNT};

/// An `EXTERNAL_FIELDS` external (`native::EXTERNAL_FIELDS`) of constructor tag `tag`, with no fields known yet.
pub unsafe fn alloc_external_fields(kind: usize, data: usize, tag: usize) -> O {
    let size = layout::EXTERNAL_FIELDS as usize + 8 * EXTERNAL_FIELD_COUNT;
    count_object();
    unsafe {
        let o = raw_alloc(size);
        init(o, EXTERNAL, EXTERNAL_FIELDS, size as u16);
        *((o as *mut u8).add(8) as *mut usize) = kind;
        *((o as *mut u8).add(16) as *mut usize) = data;
        *((o as *mut u8).add(layout::EXTERNAL_TAG as usize) as *mut usize) = tag + 1;
        for i in 0..EXTERNAL_FIELD_COUNT { *((o as *mut u8).add(layout::EXTERNAL_FIELDS as usize + 8 * i) as *mut usize) = 0; }
        o
    }
}

/// Record field `i` of an `EXTERNAL_FIELDS` object `o` (no-op for other externals, and for one shared between threads,
/// which carries no fields): `v`, borrowed from its keeper.
#[inline(always)]
pub unsafe fn set_external_field(o: O, i: usize, v: O) {
    unsafe {
        if (*o).other == EXTERNAL_FIELDS && i < EXTERNAL_FIELD_COUNT && !is_mt(o) {
            *((o as *mut u8).add(layout::EXTERNAL_FIELDS as usize + 8 * i) as *mut usize) = v as usize;
        }
    }
}

/// Forget the fields an `EXTERNAL_FIELDS` object `o` carries (no-op for other externals), when its keeper releases them.
#[inline(always)]
pub unsafe fn clear_external_fields(o: O) {
    unsafe {
        if (*o).other == EXTERNAL_FIELDS {
            for i in 0..EXTERNAL_FIELD_COUNT { *((o as *mut u8).add(layout::EXTERNAL_FIELDS as usize + 8 * i) as *mut usize) = 0; }
        }
    }
}

/// Forget everything an `EXTERNAL_FIELDS` object `o` carries, its tag too (no-op for other externals): native code
/// asks the host about it from now on.
#[inline(always)]
pub unsafe fn retire_external_fields(o: O) {
    unsafe {
        if (*o).other == EXTERNAL_FIELDS {
            *((o as *mut u8).add(layout::EXTERNAL_TAG as usize) as *mut usize) = 0;
            clear_external_fields(o);
        }
    }
}

/// An external payload owned by its object. A kind has one finalizer, which may release Lean objects owned by the payload.
pub unsafe fn alloc_external_owned(kind: usize, data: usize, finalize: unsafe fn(usize)) -> O {
    use std::sync::atomic::Ordering::Relaxed;
    let slot = &EXTERNAL_FINALIZERS[kind];
    let old = slot.compare_exchange(0, finalize as usize, Relaxed, Relaxed).unwrap_or_else(|old| old);
    assert!(old == 0 || old == finalize as usize, "external kind finalizer");
    let o = unsafe { alloc_external(kind, data) };
    unsafe { (*o).other = EXTERNAL_OWNED; }
    o
}
/// An external object's kind word. A host may rewrite it while other threads hold the object ([`ExternalEntry`]):
/// the load acquires what the rewrite released.
#[inline(always)]
pub unsafe fn external_kind(o: O) -> usize {
    unsafe { external_word_at(o, layout::EXTERNAL_KIND).load(Ordering::Acquire) }
}
/// An external object's data word, which a host may rewrite after its kind ([`external_kind`]).
#[inline(always)]
pub unsafe fn external_data(o: O) -> usize {
    unsafe { external_word_at(o, layout::EXTERNAL_DATA).load(Ordering::Relaxed) }
}
#[inline(always)]
unsafe fn external_word_at<'a>(o: O, offset: u64) -> &'a std::sync::atomic::AtomicUsize {
    unsafe { std::sync::atomic::AtomicUsize::from_ptr((o as *mut u8).add(offset as usize) as *mut usize) }
}

/// A big number (`Nat` beyond `2^63 - 1`, `Int` beyond 32 bits).
pub fn alloc_mpz(v: BigInt) -> O {
    count_object();
    unsafe {
        let o = raw_alloc(8 + std::mem::size_of::<BigInt>());
        init(o, MPZ, MPZ_OURS, 0);
        ptr::write((o as *mut u8).add(8) as *mut BigInt, v);
        o
    }
}
/// Read the whole value of a nonnegative, one-word big number without allocating.
#[cold]
pub(crate) unsafe fn mpz_to_u64(o: O) -> Option<u64> {
    unsafe {
        let p = o.cast::<u8>();
        if (*o).other == MPZ_OURS {
            return (*p.add(8).cast::<BigInt>()).to_u64();
        }
        // GMP stores the signed limb count at byte 12 and the limbs start at byte 24.
        match *p.add(12).cast::<i32>() {
            0 => Some(0),
            1 => Some(*p.add(24).cast::<u64>()),
            _ => None,
        }
    }
}

/// The low 64 bits of a nonnegative big number's value.
#[cold]
pub(crate) unsafe fn mpz_low_u64(o: O) -> u64 {
    unsafe {
        let p = o.cast::<u8>();
        if (*o).other == MPZ_OURS {
            return (*p.add(8).cast::<BigInt>()).iter_u64_digits().next().unwrap_or(0);
        }
        if *p.add(12).cast::<i32>() == 0 { 0 } else { *p.add(24).cast::<u64>() }
    }
}

/// The value of a big number, from either layout.
pub unsafe fn mpz_value(o: O) -> BigInt {
    unsafe {
        if (*o).other == MPZ_OURS {
            return (*((o as *mut u8).add(8) as *const BigInt)).clone();
        }
        // GMP's `__mpz_struct` { int alloc; int size; limb* d } with the limbs following the object.
        let p = o as *mut u8;
        let size = *(p.add(12) as *const i32);
        let n = size.unsigned_abs() as usize;
        let limbs = std::slice::from_raw_parts(p.add(24) as *const u64, n);
        let mut digits = Vec::with_capacity(n * 2);
        for &l in limbs {
            digits.push(l as u32);
            digits.push((l >> 32) as u32);
        }
        let mag = num_bigint::BigUint::from_slice(&digits);
        BigInt::from_biguint(if size < 0 { num_bigint::Sign::Minus } else { num_bigint::Sign::Plus }, mag)
    }
}


// Owned and borrowed values.

/// The type of a handle whose Lean type is not known to the host: a type parameter's value, or code that has not
/// moved to typed handles yet. Typed handles name the Lean type with a marker from [`crate::view`] and
/// [`crate::views`].
pub enum Any {}

/// An owned reference to a Lean value of type `T`: released when dropped, another one taken only by [`Obj::clone`].
#[repr(transparent)]
pub struct Obj<T = Any>(O, std::marker::PhantomData<fn() -> T>);

/// An owned Lean value in transit between runtimes.
pub struct PublishedObj<T = Any>(Obj<T>);

// SAFETY: construction marks the reachable heap objects for shared reference
// counting and requires host-specific payloads to be valid on the receiver.
unsafe impl<T> Send for PublishedObj<T> {}

impl<T> PublishedObj<T> {
    /// Prepare an object to cross a thread boundary.
    ///
    /// # Safety
    /// The caller owns every positive-count object that marking visits. All reachable
    /// host payloads and closures must be meaningful on the receiver and safe to drop
    /// there. A pending task's result can be awaited by another runtime.
    pub unsafe fn new(object: Obj<T>) -> Self {
        mark_mt(object.borrow().raw());
        Self(object)
    }

    /// Prepare a pure value (no externals, closures, cells, thunks, promises, or tasks) to cross a thread boundary.
    pub fn pure(object: Obj<T>) -> Result<Self, String> {
        let mut stack = vec![object.borrow().erase()];
        let mut seen = rustc_hash::FxHashSet::default();
        while let Some(o) = stack.pop() {
            if o.is_scalar() || o.is_persistent() || !seen.insert(o.addr()) { continue; }
            match o.object_kind() {
                ObjKind::Ctor(_) | ObjKind::Array => stack.extend(o.children()),
                ObjKind::String | ObjKind::ScalarArray | ObjKind::BigNum => {}
                k => return Err(format!("cannot publish {k:?} across runtimes")),
            }
        }
        mark_mt(object.0);
        Ok(Self(object))
    }

    pub fn into_obj(self) -> Obj<T> { self.0 }
}

impl Obj {
    /// Take over the reference `o` its caller owns.
    #[inline(always)]
    pub unsafe fn from_raw(o: O) -> Obj {
        Obj(o, std::marker::PhantomData)
    }
    /// Take over an owned reference encoded as a machine word.
    #[inline(always)]
    pub unsafe fn from_word(w: u64) -> Obj {
        Obj(std::ptr::with_exposed_provenance_mut(w as usize), std::marker::PhantomData)
    }
    /// The scalar `n`, boxed.
    #[inline(always)]
    pub fn scalar(n: usize) -> Obj {
        Obj(bx(n), std::marker::PhantomData)
    }
    /// A constructor of tag `tag` with the object fields `fields`, which it takes over, and `scalar_sz` bytes of
    /// scalars, zeroed.
    #[inline(always)]
    pub fn ctor<const N: usize>(tag: u8, fields: [Obj; N], scalar_sz: usize) -> Obj {
        Obj::ctor_of(tag, fields.into_iter(), scalar_sz)
    }
    /// [`Obj::ctor`] with as many object fields as `fields` yields.
    pub fn ctor_of(tag: u8, fields: impl ExactSizeIterator<Item = Obj>, scalar_sz: usize) -> Obj {
        unsafe {
            let o = alloc_ctor(tag, fields.len(), scalar_sz);
            for (i, v) in fields.enumerate() {
                ctor_set(o, i, v.into_raw());
            }
            Obj(o, std::marker::PhantomData)
        }
    }
    /// A string object for `s`.
    #[inline(always)]
    pub fn string(s: &str) -> Obj {
        Obj(mk_string(s), std::marker::PhantomData)
    }
    /// An array of `items`, which it takes over.
    pub fn array(items: impl ExactSizeIterator<Item = Obj>) -> Obj {
        unsafe {
            let n = items.len();
            let o = alloc_array(n, n);
            for (i, v) in items.enumerate() {
                *array_data(o).add(i) = v.into_raw();
            }
            Obj(o, std::marker::PhantomData)
        }
    }
    /// The `List` of `items` in order (`nil` the scalar 0, `cons` constructor 1), which it takes over.
    pub fn list(items: impl DoubleEndedIterator<Item = Obj>) -> Obj {
        items.rev().fold(Obj::scalar(0), |tail, head| Obj::ctor(1, [head, tail], 0))
    }
    /// An external object of the host's kind `kind` holding the word `data`, which it does not own: a marker whose
    /// kind and word the host reads back ([`Ref::external_word`]).
    pub fn external_word(kind: usize, data: usize) -> Obj {
        // SAFETY: an external object owning nothing, so nothing to finalize.
        Obj(unsafe { alloc_external(kind, data) }, std::marker::PhantomData)
    }
    /// An `EXTERNAL_FIELDS` external object of the host's kind `kind` and word `data`, standing for a constructor of tag
    /// `tag` whose fields it records ([`Ref::record_external_field`]).
    pub fn external_fields(kind: usize, data: usize, tag: usize) -> Obj {
        // SAFETY: an external object with no fields recorded yet.
        Obj(unsafe { alloc_external_fields(kind, data, tag) }, std::marker::PhantomData)
    }
    /// A completed task of `value`, owned by the runtime `owner`.
    pub fn completed_task(value: Obj, owner: usize) -> Obj {
        assert!(owner > 0 && owner < usize::MAX / 4, "a completed task has a runtime owner");
        let v = value.into_raw();
        // SAFETY: the task takes over the value's reference.
        let task = unsafe {
            let task = alloc_cell(TASK, v, bx(0));
            set_cell_context(task, owner << 2);
            if is_scalar(v) || (!v.is_null() && is_persistent(v)) {
                task_context(task).expect("a local task has a context").fetch_or(CONVERTED_TASK_RESULT, Ordering::Release);
            }
            task
        };
        Obj(task, std::marker::PhantomData)
    }
    /// A pending task holding `action`, owned by `owner` and marked shared from creation.
    pub fn pending_task(action: Obj, owner: usize) -> Obj {
        mark_mt_task_action(action.0);
        // SAFETY: a fresh shared task cell taking over `action`.
        let task = unsafe {
            let task = alloc_cell(TASK, ptr::null_mut(), action.into_raw());
            (*task).rc = -1;
            set_cell_context(task, owner << 2);
            task
        };
        Obj(task, std::marker::PhantomData)
    }
    /// A new cell (`REF`, `THUNK`, `PROMISE`) in native `context`.
    pub fn new_cell_in(tag: u8, value: Obj, fun: Obj, context: usize) -> Obj {
        assert!(matches!(tag, REF | THUNK | PROMISE), "a cell tag");
        let cell = unsafe {
            let cell = alloc_cell(tag, value.into_raw(), fun.into_raw());
            set_cell_context(cell, context);
            cell
        };
        Obj(cell, std::marker::PhantomData)
    }
    /// An unevaluated thunk holding closure `fun` in native `context`.
    pub fn new_thunk_in(fun: Obj, context: usize) -> Obj {
        let cell = unsafe {
            let cell = alloc_cell(THUNK, ptr::null_mut(), fun.into_raw());
            set_cell_context(cell, context);
            cell
        };
        Obj(cell, std::marker::PhantomData)
    }
    /// A closure of function `fun` of `arity` parameters, none of them applied.
    pub fn closure(fun: u32, arity: u16) -> Obj {
        Obj::closure_of(fun, arity as usize, Vec::new())
    }
    /// The closure of function `f` of `arity` parameters applied to `fixed`, fewer than `arity`, which it takes over.
    pub fn closure_of(f: u32, arity: usize, fixed: Vec<Obj>) -> Obj {
        assert!(fixed.len() < arity && arity <= u16::MAX as usize, "a closure holds fewer arguments than its function takes");
        // SAFETY: a fresh closure of `f` with room for its fixed arguments, which it takes.
        unsafe {
            let c = alloc_closure(f as usize, arity as u16, fixed.len() as u16);
            for (i, a) in fixed.into_iter().enumerate() {
                *closure_args(c).add(i) = a.into_raw();
            }
            Obj(c, std::marker::PhantomData)
        }
    }
    /// The constructor itself when exclusive, else a copy sharing its fields.
    #[inline]
    #[track_caller]
    pub fn unshared(self) -> Obj {
        if !self.borrow().is_ctor() { misuse("making a constructor exclusive", self.0); }
        if self.is_exclusive() {
            return self;
        }
        let copy = unsafe { copy_ctor(self.0) };
        drop(self);
        Obj(copy, std::marker::PhantomData)
    }
    /// Replace field `i` of an exclusive constructor by `v`, releasing the old value.
    #[inline(always)]
    #[track_caller]
    pub fn set<F>(&mut self, i: usize, v: Obj<F>) {
        drop(self.replace(i, v));
    }
    /// Replace field `i` of an exclusive constructor by `v`, giving back the old value.
    #[inline(always)]
    #[track_caller]
    pub fn replace<F>(&mut self, i: usize, v: Obj<F>) -> Obj {
        if self.borrow().ctor_layout().is_none_or(|(objs, _)| i >= objs) || !self.is_exclusive() { misuse("replacing a field", self.0); }
        // SAFETY: field `i` of an exclusive constructor.
        unsafe {
            let old = ctor_get(self.0, i);
            ctor_set(self.0, i, v.into_raw());
            Obj(old, std::marker::PhantomData)
        }
    }
    /// Replace element `i` of an exclusive array by `v`, giving back the old value.
    #[inline(always)]
    #[track_caller]
    pub fn array_replace<F>(&mut self, i: usize, v: Obj<F>) -> Obj {
        if self.borrow().array_len().is_none_or(|n| i >= n) || !self.is_exclusive() { misuse("replacing an element", self.0); }
        // SAFETY: element `i` of an exclusive array.
        Obj(unsafe { std::mem::replace(&mut *array_data(self.0).add(i), v.into_raw()) }, std::marker::PhantomData)
    }
    /// Replace element `i` of an exclusive array by `v`, releasing the old value.
    #[inline(always)]
    #[track_caller]
    pub fn array_set<F>(&mut self, i: usize, v: Obj<F>) {
        drop(self.array_replace(i, v));
    }
    /// Write word `i` (counting the object fields) of an exclusive constructor: a `USize` field.
    #[inline(always)]
    #[track_caller]
    pub fn set_usize_field(&mut self, i: usize, v: usize) {
        self.set_scalar_field(i, 0, v);
    }
    /// Write the scalar at byte `off` past the first `n` words of an exclusive constructor.
    #[inline(always)]
    #[track_caller]
    pub fn set_scalar_field<S: Copy>(&mut self, n: usize, off: usize, v: S) {
        if !self.borrow().scalar_in_bounds(n, off, std::mem::size_of::<S>()) || !self.is_exclusive() { misuse("setting a scalar field", self.0); }
        // SAFETY: the bytes are the scalars of an exclusive constructor.
        unsafe { (ctor_scalar(self.0, n, off) as *mut S).write_unaligned(v) }
    }
    /// Run `f` on field `i` of an exclusive constructor and store what it gives.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn update(&mut self, i: usize, f: impl FnOnce(Obj) -> Obj) {
        let old = self.replace(i, Obj::scalar(0));
        // The field holds no value of its type while `f` runs: unwinding out of it would leave the hole behind.
        let guard = AbortOnUnwind;
        let new = f(old);
        std::mem::forget(guard);
        self.set(i, new);
    }
    /// Run `f` on field `i` of an exclusive constructor and store the value it gives. On its error the field holds a
    /// boxed 0, which only a caller that drops the whole value may allow.
    #[inline(always)]
    #[track_caller]
    pub(crate) fn try_update<E>(&mut self, i: usize, f: impl FnOnce(Obj) -> Result<Obj, E>) -> Result<(), E> {
        let new = f(self.replace(i, Obj::scalar(0)))?;
        self.set(i, new);
        Ok(())
    }
}

/// Aborts the process when dropped: alive across code that must not unwind, forgotten after it.
pub(crate) struct AbortOnUnwind;

impl Drop for AbortOnUnwind {
    fn drop(&mut self) {
        eprintln!("a panic while a field held no value of its type");
        std::process::abort();
    }
}

/// Single-dispatch classification of a heap object for graph walks, returning compound children directly.
#[derive(Clone, Copy)]
pub enum GraphNode<'a> {
    Compound(&'a [Ref<'a>]),
    Promise,
    Ref,
    Thunk,
    Task,
    External,
    Leaf,
}

/// What an erased value is, read from its header: the kind of object, or a boxed scalar.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum ObjKind {
    Scalar,
    /// A constructor of this tag.
    Ctor(u8),
    Promise,
    Closure,
    Array,
    StructArray,
    ScalarArray,
    String,
    /// A natural number or integer too large for a scalar.
    BigNum,
    Thunk,
    Task,
    Ref,
    External,
}

/// An erased value read as what it is not: its access stops the process, which would otherwise read or write outside
/// the object or a published value.
#[cold]
#[inline(never)]
fn unknown_tag(t: u8) -> ! {
    unreachable!("an object of tag {t}")
}
#[cold]
#[inline(never)]
#[track_caller]
pub(crate) fn misuse(what: &str, o: O) -> ! {
    let r = Ref(o, std::marker::PhantomData::<(&Obj, fn() -> Any)>);
    let found = match (r.object_kind(), r.ctor_layout(), r.array_len()) {
        (ObjKind::Scalar, _, _) => format!("the scalar {}", r.unbox()),
        (ObjKind::Ctor(t), Some((objs, bytes)), _) => format!("constructor {t} with {objs} object fields of {bytes} bytes"),
        (ObjKind::Array, _, Some(n)) => format!("an array of {n} elements"),
        (k, _, _) => format!("{k:?}"),
    };
    panic!("{what} of {found}{}", if !r.is_scalar() && r.is_shared() { ", shared" } else { "" });
}

impl<T> Obj<T> {
    /// Hand the reference over to a caller that owns it from now on.
    #[inline(always)]
    pub fn into_raw(self) -> O {
        let o = self.0;
        std::mem::forget(self);
        o
    }
    #[inline(always)]
    pub fn borrow(&self) -> Ref<'_, T> {
        Ref(self.0, std::marker::PhantomData)
    }
    #[inline(always)]
    pub fn is_exclusive(&self) -> bool {
        self.borrow().ref_count() == 1
    }
    /// The same reference, its Lean type forgotten.
    #[inline(always)]
    pub fn erase(self) -> Obj {
        Obj(self.into_raw(), std::marker::PhantomData)
    }
    /// The same reference as a value of type `U`, which it is.
    #[inline(always)]
    pub unsafe fn cast<U>(self) -> Obj<U> {
        Obj(self.into_raw(), std::marker::PhantomData)
    }
    /// [`mark_persistent`] this value and everything it reaches.
    pub fn mark_persistent(&self) {
        mark_persistent(self.0)
    }
    /// Make the counts of the object and of every object it reaches atomic, for references on other threads.
    pub fn mark_mt(&self) {
        mark_mt(self.0)
    }
}

impl<T> Drop for Obj<T> {
    #[inline(always)]
    fn drop(&mut self) {
        dec(self.0)
    }
}

impl<T> Clone for Obj<T> {
    #[inline(always)]
    fn clone(&self) -> Obj<T> {
        inc(self.0);
        Obj(self.0, std::marker::PhantomData)
    }
}

/// An object identity that owns its reference, so its address cannot be reused while it is a key.
pub struct Identity<T>(Obj<T>);

impl<T> Identity<T> {
    #[inline(always)]
    pub fn new(value: Obj<T>) -> Self { Self(value) }
    #[inline(always)]
    pub fn borrow(&self) -> Ref<'_, T> { self.0.borrow() }
}

impl<T> PartialEq for Identity<T> {
    #[inline(always)]
    fn eq(&self, other: &Self) -> bool { self.borrow().same(other.borrow()) }
}

impl<T> Eq for Identity<T> {}

impl<T> std::hash::Hash for Identity<T> {
    #[inline(always)]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_usize(self.borrow().addr()) }
}

/// An owned object held as its raw word, for host code that has not moved to [`Obj`]: the word is the reference its
/// holder owns, released on drop. New code uses [`Obj`].
/// The non-null address identity of a Lean object (`Root` / `Ref`), usable as a `HashSet<Root>` lookup key.
#[repr(transparent)]
#[derive(Clone, Copy, PartialEq, Eq, Hash)]
pub struct ObjId(std::ptr::NonNull<Header>);

impl ObjId {
    /// Wrap a non-zero object address (without dereferencing it) for set/map lookup.
    #[inline(always)]
    pub fn from_addr(addr: usize) -> Option<Self> {
        std::ptr::NonNull::new(std::ptr::without_provenance_mut(addr)).map(Self)
    }
    #[inline(always)]
    pub fn addr(self) -> usize {
        self.0.as_ptr() as usize
    }
}

#[repr(transparent)]
#[derive(PartialEq, Eq, Hash)]
pub struct Root(ObjId);

const _: () = assert!(std::mem::size_of::<Option<Root>>() == 8);

impl std::borrow::Borrow<ObjId> for Root {
    #[inline(always)]
    fn borrow(&self) -> &ObjId {
        &self.0
    }
}

impl Root {
    /// Wrap an already-owned non-null Lean object pointer.
    #[inline(always)]
    pub fn adopt(o: O) -> Self {
        Self(ObjId(std::ptr::NonNull::new(o).expect("a non-null Lean value")))
    }
    /// The raw pointer of this root.
    #[inline(always)]
    pub fn raw(&self) -> O {
        self.0.0.as_ptr()
    }
    /// The address of this root's object.
    #[inline(always)]
    pub fn addr(&self) -> usize {
        self.0.addr()
    }
    /// The object's non-null address identity.
    #[inline(always)]
    pub fn id(&self) -> ObjId {
        self.0
    }
    /// The object, borrowed while the root holds it.
    #[inline(always)]
    pub fn ref_handle(&self) -> Ref<'_> {
        Ref(self.0.0.as_ptr(), std::marker::PhantomData)
    }
    /// A root of another reference to `o`.
    #[inline(always)]
    pub fn of(o: Ref<'_>) -> Self { Self::adopt(o.to_owned().into_raw()) }
    /// The root's reference, handed over.
    #[inline(always)]
    pub fn into_object(self) -> O { let o = self.0.0.as_ptr(); std::mem::forget(self); o }
    /// The root's reference as an [`Obj`].
    #[inline(always)]
    pub fn into_obj(self) -> Obj {
        Obj(self.into_object(), std::marker::PhantomData)
    }
}

impl std::fmt::Debug for Root {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { write!(f, "Root({:p})", self.0.0) }
}

impl<T> From<Obj<T>> for Root {
    #[inline(always)]
    fn from(o: Obj<T>) -> Self { Self::adopt(o.into_raw()) }
}

impl Clone for Root {
    #[inline(always)]
    fn clone(&self) -> Self { inc(self.0.0.as_ptr()); Self(self.0) }
}

impl Drop for Root {
    #[inline(always)]
    fn drop(&mut self) { dec(self.0.0.as_ptr()); }
}

/// A persistent object that lives for the rest of the process: a mapped image's, or a static literal. Its count is
/// never read or changed, so holding one leaves its page untouched.
#[derive(Clone, Copy)]
pub struct Persistent(Ref<'static>);

// SAFETY: a `Persistent` points into permanent immutable storage (a mapped image or static literal)
// whose reference count is never mutated.
unsafe impl Send for Persistent {}
unsafe impl Sync for Persistent {}

impl Persistent {
    /// `o` when it is persistent, which reads its header.
    pub fn of(o: Ref<'static>) -> Option<Self> { o.is_persistent().then_some(Self(o)) }
    /// [`empty_array`].
    #[inline(always)]
    pub fn empty_array() -> Self { Self(empty_array()) }
    /// Object `o` of a mapped image, which is never unmapped.
    ///
    /// # Safety
    /// `o` is an object of a mapped image, whose objects are persistent.
    #[inline(always)]
    pub(crate) unsafe fn image_ref(o: Ref<'static>) -> Self {
        Self(o)
    }
    /// The object.
    #[inline(always)]
    pub fn get(self) -> Ref<'static> { self.0 }
}

/// A field of a [`LastingArray`].
#[derive(Clone, Copy)]
pub enum LastingField<'a> {
    /// Taken without reading its header.
    Persistent(Persistent),
    /// Counted by the array unless it is a scalar or persistent.
    Lasting(Ref<'a>),
}

impl<'a> LastingField<'a> {
    /// The object.
    pub fn get(self) -> Ref<'a> {
        match self { Self::Persistent(p) => p.get(), Self::Lasting(o) => o }
    }
}

/// An array of objects that live for the rest of the process. It holds a reference to each of its fields that is not
/// persistent, so that Lean can release it as any array; released here as the last holder, it releases those fields
/// without reading its persistent fields' headers.
#[derive(Clone)]
pub struct LastingArray {
    array: Root,
    counted: Vec<O>,
}

impl LastingArray {
    #[inline]
    pub fn repeated(field: Persistent, len: usize) -> Self {
        let o = field.0.0;
        let array = Obj::<crate::view::Array<Any>>::array_of((0..len).map(|_| Obj(o, std::marker::PhantomData))).erase();
        Self { array: Root::from(array), counted: Vec::new() }
    }
    #[inline]
    pub fn new<'a>(fields: impl ExactSizeIterator<Item = LastingField<'a>>) -> Self {
        let mut counted = Vec::new();
        let items = fields.map(|field| {
            let o = match field {
                LastingField::Persistent(p) => p.0,
                LastingField::Lasting(o) => {
                    if !o.is_scalar() && !o.is_persistent() {
                        inc(o.0);
                        counted.push(o.0);
                    }
                    o
                }
            };
            Obj(o.0, std::marker::PhantomData)
        });
        let array = Obj::<crate::view::Array<Any>>::array_of(items).erase();
        Self { array: Root::from(array), counted }
    }
    /// The array.
    pub fn array(&self) -> Ref<'_> { self.array.ref_handle() }
    /// Another reference to the array.
    pub fn to_obj(&self) -> Obj { self.array.ref_handle().to_owned() }
    pub fn len(&self) -> usize { self.array.ref_handle().array_size() }
}

impl Drop for LastingArray {
    fn drop(&mut self) {
        let o = self.array.raw();
        // SAFETY: the root's array, emptied as its only reference before the root releases it.
        if unsafe { is_exclusive(o) && { set_array_size(o, 0); true } } {
            for &field in &self.counted { dec(field); }
        }
    }
}

/// A Lean value of type `T` borrowed for `'a`: neither released nor kept past it.
#[repr(transparent)]
pub struct Ref<'a, T = Any>(O, std::marker::PhantomData<(&'a Obj, fn() -> T)>);

impl<T> Clone for Ref<'_, T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for Ref<'_, T> {}

impl<'a> Ref<'a> {
    /// The kind and word of an external object, `None` for another value.
    #[inline(always)]
    pub fn external_word(self) -> Option<(usize, usize)> {
        // SAFETY: an external object's kind and data words.
        self.is_external().then(|| unsafe { (external_kind(self.0), external_data(self.0)) })
    }
    /// What the value is in a single tag dispatch, returning a compound's child slice directly.
    #[inline(always)]
    pub fn graph_node(self) -> GraphNode<'a> {
        if is_scalar(self.0) { return GraphNode::Leaf; }
        // SAFETY: `self.0` is a live Lean object for `'a`; `Ref<'a>` is `#[repr(transparent)]` over `O`,
        // and each compound stores its object children contiguously at its payload pointer.
        unsafe {
            let t = tag(self.0);
            let (ptr, len) = if t <= MAX_CTOR_TAG {
                (ctor_objs(self.0) as *const Ref<'a>, ctor_num_objs(self.0))
            } else if t == ARRAY {
                (array_data(self.0) as *const Ref<'a>, array_size(self.0))
            } else if t == CLOSURE {
                (closure_args(self.0) as *const Ref<'a>, closure_fixed(self.0))
            } else {
                return match t {
                    PROMISE => GraphNode::Promise,
                    REF => GraphNode::Ref,
                    THUNK => GraphNode::Thunk,
                    TASK => GraphNode::Task,
                    EXTERNAL => GraphNode::External,
                    _ => GraphNode::Leaf,
                };
            };
            GraphNode::Compound(if len == 0 { &[] } else { std::slice::from_raw_parts(ptr, len) })
        }
    }
    /// The values an immutable compound holds, in order: a constructor's object fields, an array's elements and a
    /// closure's held arguments; empty for another value.
    #[inline(always)]
    pub fn children_slice(self) -> &'a [Ref<'a>] {
        match self.graph_node() {
            GraphNode::Compound(fields) => fields,
            _ => &[],
        }
    }
    /// The values an immutable compound holds, in order: a constructor's object fields, an array's elements and a
    /// closure's held arguments; none for another value.
    #[inline(always)]
    pub fn children(self) -> std::iter::Copied<std::slice::Iter<'a, Ref<'a>>> {
        self.children_slice().iter().copied()
    }
    /// Borrow `o` for `'a`, during which its owner keeps it.
    #[inline(always)]
    pub unsafe fn from_raw(o: O) -> Ref<'a> {
        Ref(o, std::marker::PhantomData)
    }
    /// Borrow a reference encoded as a machine word for `'a`, during which its owner keeps it.
    #[inline(always)]
    pub unsafe fn from_word(w: u64) -> Ref<'a> {
        Ref(std::ptr::with_exposed_provenance_mut(w as usize), std::marker::PhantomData)
    }
    /// The boxed scalar `n`, which no owner keeps.
    #[inline(always)]
    pub fn scalar(n: usize) -> Ref<'static> {
        Ref(bx(n), std::marker::PhantomData)
    }
    /// The boxed scalar's value.
    #[inline(always)]
    pub fn unbox(self) -> usize {
        unbx(self.0)
    }
    /// A natural number's value when it is a boxed scalar, else `usize::MAX` (a big number is no valid index).
    #[inline(always)]
    pub fn index(self) -> usize {
        if is_scalar(self.0) { unbx(self.0) } else { usize::MAX }
    }
    /// Field `i` an `EXTERNAL_FIELDS` external object records (`set_external_field`): `None` for another object or a
    /// field it has not recorded.
    #[inline(always)]
    pub fn external_field(self, i: usize) -> Option<Ref<'a>> {
        if !self.is_external() || i >= crate::native::EXTERNAL_FIELD_COUNT { return None; }
        // SAFETY: an external's header, and an `EXTERNAL_FIELDS` one's recorded field slots, which hold objects it keeps.
        unsafe {
            if (*self.0).other != crate::native::EXTERNAL_FIELDS { return None; }
            let v = *((self.0 as *const u8).add(layout::EXTERNAL_FIELDS as usize + 8 * i) as *const O);
            (!v.is_null()).then_some(Ref(v, std::marker::PhantomData))
        }
    }
    /// Record `v`, a persistent object, as field `i` of the `EXTERNAL_FIELDS` external object `self` (no-op for
    /// another object).
    pub fn record_external_field(self, i: usize, v: Ref<'static>) {
        // SAFETY: `set_external_field` checks the object's kind; `v` is never freed.
        unsafe { set_external_field(self.0, i, v.0) }
    }
    /// The result of a task, `None` while it is pending: a completed task keeps its result as long as it lives.
    #[inline(always)]
    #[track_caller]
    pub fn task_result(self) -> Option<Ref<'a>> {
        // SAFETY: a task's header and result slot, which once set stays.
        let r = unsafe {
            if is_scalar(self.0) || tag(self.0) != TASK { misuse("reading a task", self.0); }
            task_result(self.0)
        };
        (!r.is_null()).then_some(Ref(r, std::marker::PhantomData))
    }
    /// Field `i` of a constructor.
    #[inline(always)]
    #[track_caller]
    pub fn field(self, i: usize) -> Ref<'a> {
        // SAFETY: the header of an object, and field `i` of a constructor of more object fields.
        unsafe {
            if is_scalar(self.0) || tag(self.0) > MAX_CTOR_TAG || i >= ctor_num_objs(self.0) { misuse("reading a field", self.0); }
            Ref(ctor_get(self.0, i), std::marker::PhantomData)
        }
    }
    /// Element `i` of an array.
    #[inline(always)]
    #[track_caller]
    pub fn array_get(self, i: usize) -> Ref<'a> {
        // SAFETY: the header of an object, and element `i` of an array of more elements.
        unsafe {
            if is_scalar(self.0) || tag(self.0) != ARRAY || i >= array_size(self.0) { misuse("reading an element", self.0); }
            Ref(array_get(self.0, i), std::marker::PhantomData)
        }
    }
    /// The size of an array.
    #[inline(always)]
    #[track_caller]
    pub fn array_size(self) -> usize {
        // A scalar array keeps its size where an array does.
        match self.heap_tag() {
            Some(ARRAY | SCALAR_ARRAY) => unsafe { array_size(self.0) },
            _ => misuse("reading an array's size", self.0),
        }
    }
    #[inline(always)]
    #[track_caller]
    pub fn str(self) -> &'a str {
        if self.heap_tag() != Some(STRING) { misuse("reading a string", self.0); }
        unsafe { str_ref(self.0) }
    }
    /// The bytes of a string, without the terminator.
    #[inline(always)]
    #[track_caller]
    pub fn bytes(self) -> &'a [u8] {
        if self.heap_tag() != Some(STRING) { misuse("reading a string", self.0); }
        unsafe { str_bytes(self.0) }
    }
    /// The object fields of a constructor.
    #[inline(always)]
    #[track_caller]
    pub fn num_objs(self) -> usize {
        self.ctor_layout().unwrap_or_else(|| misuse("counting the fields", self.0)).0
    }
    /// The scalar at byte `off` past the first `n` words of a constructor (the IR's `sproj[n, off]`).
    #[inline(always)]
    #[track_caller]
    pub fn scalar_field<S: Copy>(self, n: usize, off: usize) -> S {
        if !self.scalar_in_bounds(n, off, std::mem::size_of::<S>()) { misuse("reading a scalar field", self.0); }
        unsafe { (ctor_scalar(self.0, n, off) as *const S).read_unaligned() }
    }
    /// Whether bytes `[off, off + len)` past the first `n` words of a constructor are its scalars: past its object
    /// fields and within its size.
    #[inline(always)]
    pub(crate) fn scalar_in_bounds(self, n: usize, off: usize, len: usize) -> bool {
        self.ctor_layout().is_some_and(|(objs, bytes)| n >= objs && 8 + 8 * n + off + len <= bytes)
    }
    /// The scalar bytes of a constructor: those past its object fields, within its size.
    #[track_caller]
    pub fn scalars(self) -> &'a [u8] {
        let Some((objs, bytes)) = self.ctor_layout() else { misuse("reading a constructor's scalars", self.0) };
        // SAFETY: the constructor's bytes past its header and object fields.
        unsafe { std::slice::from_raw_parts(ctor_scalar(self.0, objs, 0) as *const u8, bytes - 8 - 8 * objs) }
    }
    /// A scalar array's element size and its elements' bytes.
    #[track_caller]
    pub fn scalar_array(self) -> (usize, &'a [u8]) {
        if self.heap_tag() != Some(SCALAR_ARRAY) { misuse("reading a scalar array", self.0); }
        // SAFETY: a scalar array's elements, its size of them, each of its element size.
        unsafe {
            let elem = sarray_elem(self.0);
            (elem, std::slice::from_raw_parts(sarray_data(self.0) as *const u8, array_size(self.0) * elem))
        }
    }
    /// The object fields and byte size of a constructor; none for another value.
    #[inline(always)]
    pub(crate) fn ctor_layout(self) -> Option<(usize, usize)> {
        // SAFETY: the header of an object, and a constructor's field count and size.
        unsafe { (!is_scalar(self.0) && tag(self.0) <= MAX_CTOR_TAG).then(|| (ctor_num_objs(self.0), (*self.0).cs_sz as usize)) }
    }
    /// Whether the value is a constructor object.
    #[inline(always)]
    fn is_ctor(self) -> bool {
        self.heap_tag().is_some_and(|t| t <= MAX_CTOR_TAG)
    }
    /// The size of an array; none for another value.
    #[inline(always)]
    pub(crate) fn array_len(self) -> Option<usize> {
        (self.heap_tag() == Some(ARRAY)).then(|| self.array_size())
    }
    /// Borrow the value of a cell that the runtime can keep unchanged.
    #[inline(always)]
    #[track_caller]
    pub fn cell<'r, H: crate::interp::Host>(self, _rt: &'r crate::interp::Rt<H>) -> Ref<'r> where 'a: 'r {
        if !matches!(self.heap_tag(), Some(THUNK | TASK | REF | PROMISE)) { misuse("reading a cell", self.0); }
        unsafe {
            let value = match tag(self.0) {
                THUNK => thunk_value(self.0),
                TASK => task_result(self.0),
                REF => {
                    assert!(!shared_ref(self.0), "a shared reference requires an owning read");
                    *cell_val(self.0)
                }
                _ => *cell_val(self.0),
            };
            Ref(value, std::marker::PhantomData)
        }
    }
}

impl<'a, T> Ref<'a, T> {
    /// The borrowed value, for code that has not moved to these types yet.
    #[inline(always)]
    pub fn raw(self) -> O {
        self.0
    }
    /// A reference of its own to the value.
    #[inline(always)]
    pub fn to_owned(self) -> Obj<T> {
        inc(self.0);
        Obj(self.0, std::marker::PhantomData)
    }
    /// A fresh exclusive copy of a borrowed constructor, sharing its fields.
    #[inline(always)]
    pub fn copy_ctor(self) -> Obj<T> {
        assert!(self.erase().is_ctor(), "copying a borrowed constructor of another object kind");
        Obj(unsafe { copy_ctor(self.0) }, std::marker::PhantomData)
    }
    /// The same value, its Lean type forgotten.
    #[inline(always)]
    pub fn erase(self) -> Ref<'a> {
        Ref(self.0, std::marker::PhantomData)
    }
    /// The same value as one of type `U`, which it is.
    #[inline(always)]
    pub unsafe fn cast<U>(self) -> Ref<'a, U> {
        Ref(self.0, std::marker::PhantomData)
    }
    /// Whether `self` and `other` are the same object (or the same scalar).
    #[inline(always)]
    pub fn same<U>(self, other: Ref<'_, U>) -> bool {
        self.0 == other.0
    }
    #[inline(always)]
    pub fn is_scalar(self) -> bool {
        is_scalar(self.0)
    }
    /// Make the counts of the object and of every object it reaches atomic, for references on other threads.
    pub fn mark_mt(self) {
        mark_mt(self.0)
    }
    /// [`mark_persistent`] this value and everything it reaches.
    pub fn mark_persistent(self) {
        mark_persistent(self.0)
    }
    /// The header tag of an object.
    #[inline(always)]
    #[track_caller]
    pub fn tag(self) -> u8 {
        if is_scalar(self.0) { misuse("reading a tag", self.0); }
        unsafe { tag(self.0) }
    }
    /// The value as the `U` that `typed` is, when it is the same object: typed by identity, with no check of its own.
    #[inline(always)]
    pub fn as_same<U>(self, typed: Ref<'_, U>) -> Option<Ref<'a, U>> {
        (self.0 == typed.0).then_some(Ref(self.0, std::marker::PhantomData))
    }
    /// The value as a `U`, checked to be one in its outermost object: what it holds keeps its types unchecked.
    #[inline(always)]
    pub fn downcast<U: crate::verified::Shape>(self) -> Result<Ref<'a, U>, String> {
        crate::verified::Shapes::outermost::<U>(self.0)?;
        Ok(Ref(self.0, std::marker::PhantomData))
    }
    /// The value as a `U`, checked to be one with all it holds, as far as their types are known: for values leap did
    /// not make (images it did not write).
    pub fn check_shape<U: crate::verified::Shape>(self) -> Result<Ref<'a, U>, String> {
        crate::verified::Shapes::check::<U>(self.0)?;
        Ok(Ref(self.0, std::marker::PhantomData))
    }
    /// The raw header tag of a heap object, `None` for a scalar.
    #[inline(always)]
    fn heap_tag(self) -> Option<u8> {
        if is_scalar(self.0) { None } else { Some(unsafe { tag(self.0) }) }
    }
    /// What the value is: a boxed scalar or the kind of object, read from its header.
    #[inline(always)]
    pub fn object_kind(self) -> ObjKind {
        let Some(t) = self.heap_tag() else { return ObjKind::Scalar };
        match t {
            t if t <= MAX_CTOR_TAG => ObjKind::Ctor(t),
            PROMISE => ObjKind::Promise,
            CLOSURE => ObjKind::Closure,
            ARRAY => ObjKind::Array,
            STRUCT_ARRAY => ObjKind::StructArray,
            SCALAR_ARRAY => ObjKind::ScalarArray,
            STRING => ObjKind::String,
            MPZ => ObjKind::BigNum,
            THUNK => ObjKind::Thunk,
            TASK => ObjKind::Task,
            REF => ObjKind::Ref,
            EXTERNAL => ObjKind::External,
            t => unknown_tag(t),
        }
    }
    /// The bytes the allocator gave the object (its cell): the allocation size from its header, so an array's or a
    /// string's capacity, not its length, rounded to the allocator's 8-byte classes; 0 for a boxed scalar.
    #[inline]
    pub fn cell_size(self) -> usize {
        if is_scalar(self.0) { return 0; }
        // SAFETY: a non-scalar `Ref` is a live object, whose header and capacity fields its allocation wrote.
        align8(unsafe { byte_size(self.0) })
    }
    /// The constructor index of a boxed scalar or an object (`lean_obj_tag`).
    #[inline(always)]
    pub fn obj_tag(self) -> usize {
        obj_tag(self.0)
    }
    /// Whether the value is an external object.
    #[inline(always)]
    pub fn is_external(self) -> bool {
        self.heap_tag() == Some(EXTERNAL)
    }
    /// The object's reference count: 0 for a persistent object, negative for a multi-threaded one's references.
    #[inline(always)]
    pub fn ref_count(self) -> i32 {
        if self.is_scalar() { return 0; }
        // SAFETY: the header of a live object, read atomically.
        unsafe { ref_count(self.0) }
    }
    /// Whether this object is shared between threads (atomic negative reference count).
    #[inline(always)]
    pub fn is_mt(self) -> bool {
        self.ref_count() < 0
    }
    /// More than one reference (persistent objects count as shared).
    #[inline(always)]
    pub fn is_shared(self) -> bool {
        self.ref_count() != 1
    }
    /// Whether this heap object lives for the process lifetime.
    #[inline(always)]
    pub fn is_persistent(self) -> bool {
        !self.is_scalar() && self.ref_count() == 0
    }
    /// The object's address, which identifies it while it lives.
    #[inline(always)]
    pub fn addr(self) -> usize {
        self.0 as usize
    }
    /// The object's non-null address identity, usable as a lookup key in `HashSet<Root>`.
    #[inline(always)]
    pub fn id(self) -> ObjId {
        ObjId(std::ptr::NonNull::new(self.0).expect("a non-null Lean value"))
    }
}

// Reference counting.

#[inline(always)]
pub fn inc(o: O) {
    if !is_scalar(o) {
        check_live(o, "inc");
        watch(o, "inc");
        unsafe { increase_count(o, 1); }
    }
}
#[inline(always)]
pub fn inc_n(o: O, n: u32) {
    if !is_scalar(o) {
        check_live(o, "inc");
        watch(o, "inc_n");
        unsafe { increase_count(o, n); }
    }
}

#[inline(always)]
unsafe fn increase_count(o: O, n: u32) {
    unsafe {
        let count = ref_count(o);
        if count > 0 {
            // A positive count is owned by this thread.
            (*o).rc = count + n as i32;
        } else if count < 0 {
            mt_inc(o, n);
        }
    }
}

#[inline(always)]
pub fn dec(o: O) {
    if !is_scalar(o) {
        check_live(o, "dec");
        watch(o, "dec");
        unsafe {
            if release_ref(o) {
                destroy(o);
            }
        }
    }
}

/// Release one edge to a heap object and report whether its final owner released it.
#[inline(always)]
unsafe fn release_ref(o: O) -> bool {
    unsafe {
        let count = ref_count(o);
        if count <= 0 { return count < 0 && mt_release(o); }
        // A positive count is owned by this thread.
        (*o).rc = count - 1;
        count == 1
    }
}

/// Take `n` references to an object shared between threads: one atomic instruction, inline, so that the paths around
/// it keep their registers.
#[inline(always)]
fn mt_inc(o: O, n: u32) {
    unsafe { atomic_count(o).fetch_sub(n as i32, Ordering::Relaxed); }
}

/// Release one edge to an object shared between threads: the last one frees it, on whichever thread releases it.
#[inline(always)]
fn mt_release(o: O) -> bool {
    unsafe { atomic_count(o).fetch_add(1, Ordering::AcqRel) == -1 }
}

/// Whether `o` (an object) is shared between threads.
#[inline(always)]
pub unsafe fn is_mt(o: O) -> bool {
    unsafe { ref_count(o) < 0 }
}

/// Whether one reference keeps `o` (an object), the caller's: a cache that holds one may release `o` as unused. The
/// count is read atomically, since another thread may be changing a shared object's.
#[inline(always)]
pub unsafe fn sole_reference(o: O) -> bool {
    let rc = unsafe { atomic_count(o).load(Ordering::Acquire) };
    rc == 1 || rc == -1
}

/// Share `o` and everything it reaches between threads (`lean_mark_mt`): their counts become atomic. The traversal
/// stops at persistent objects and at objects already shared. The calling thread owns every object it marks, and
/// publishes `o` to another thread only after marking it, through a release/acquire handoff. Reference cells
/// synchronize access to their payloads and thunks publish their evaluation once. Pending tasks already have shared
/// counts; a promise's result task is shared from creation.
/// An `EXTERNAL_FIELDS` object's carried tag and
/// fields are a cache its host fills, borrowed from the host's tables, so a shared one carries none: native code asks
/// the host of the thread it runs on.
pub fn mark_mt(o: O) { mark_mt_inner(o, true); }

/// A task's action may run on another thread, but its references are not published as results.
pub fn mark_mt_task_action(o: O) { mark_mt_inner(o, false); }

/// Address ranges `[begin, end)` of mapped compacted regions (`.olean`/`.ir`/`Section::Entries`/`Section::Ir`).
/// Every object inside a compacted region has `rc == 0` and is never a `Task` or `Promise`, so `mark_persistent`
/// and `mark_mt` can skip them without dereferencing their headers (avoiding major page faults on unfaulted pages).
static IMMUTABLE_RANGES: std::sync::RwLock<Vec<(usize, usize)>> = std::sync::RwLock::new(Vec::new());
static IMMUTABLE_MIN: AtomicUsize = AtomicUsize::new(usize::MAX);
static IMMUTABLE_MAX: AtomicUsize = AtomicUsize::new(0);

/// Register a mapped compacted region `[begin, begin + size)` as persistent/immutable.
pub fn register_immutable_range(begin: usize, size: usize) {
    if size == 0 { return; }
    let end = begin.saturating_add(size);
    let mut ranges = IMMUTABLE_RANGES.write().expect("immutable ranges lock");
    let pos = ranges.partition_point(|r| r.0 < begin);
    ranges.insert(pos, (begin, end));
    let _ = IMMUTABLE_MIN.fetch_min(begin, Ordering::Release);
    let _ = IMMUTABLE_MAX.fetch_max(end, Ordering::Release);
}

/// Remove a previously registered compacted region range (used by tests that explicitly `munmap` regions).
pub fn unregister_immutable_range(begin: usize, size: usize) {
    if size == 0 { return; }
    let end = begin.saturating_add(size);
    let mut ranges = IMMUTABLE_RANGES.write().expect("immutable ranges lock");
    if let Some(pos) = ranges.iter().position(|&r| r == (begin, end)) {
        ranges.remove(pos);
    }
    if ranges.is_empty() {
        IMMUTABLE_MIN.store(usize::MAX, Ordering::Release);
        IMMUTABLE_MAX.store(0, Ordering::Release);
    }
}

#[inline(always)]
fn range_contains(ranges: &[(usize, usize)], min: usize, max: usize, addr: usize) -> bool {
    if addr < min || addr >= max {
        return false;
    }
    let idx = ranges.partition_point(|r| r.0 <= addr);
    idx > 0 && addr < ranges[idx - 1].1
}

#[inline]
fn is_in_immutable_range(addr: usize) -> bool {
    let max = IMMUTABLE_MAX.load(Ordering::Acquire);
    if max == 0 || addr >= max || addr < IMMUTABLE_MIN.load(Ordering::Acquire) {
        return false;
    }
    let ranges = IMMUTABLE_RANGES.read().expect("immutable ranges lock");
    let idx = ranges.partition_point(|r| r.0 <= addr);
    idx > 0 && addr < ranges[idx - 1].1
}

fn mark_mt_inner(o: O, observe_tasks: bool) {
    if is_scalar(o) || o.is_null() || is_in_immutable_range(o as usize) { return; }
    if unsafe { ref_count(o) <= 0 && !matches!(tag(o), TASK | PROMISE) } { return; }
    let max = IMMUTABLE_MAX.load(Ordering::Acquire);
    let min = IMMUTABLE_MIN.load(Ordering::Acquire);
    let ranges = (max != 0).then(|| IMMUTABLE_RANGES.read().expect("immutable ranges lock"));
    let mut todo = vec![o];
    let mut seen_tasks = rustc_hash::FxHashSet::default();
    while let Some(o) = todo.pop() {
        if is_scalar(o) || o.is_null() {
            continue;
        }
        if let Some(ranges) = ranges.as_deref() && range_contains(ranges, min, max, o as usize) {
            continue;
        }
        unsafe {
            let count = ref_count(o);
            if count <= 0 {
                if observe_tasks {
                    match tag(o) {
                        TASK => mark_task_result(o, &mut todo, &mut seen_tasks),
                        PROMISE => todo.push(*cell_val(o)),
                        _ => {}
                    }
                }
                continue;
            }
            match (*o).tag {
                REF | THUNK => set_cell_context(o, ESCAPED_CONTEXT),
                TASK => {
                    if observe_tasks { mark_task_result(o, &mut todo, &mut seen_tasks); }
                    else { todo.push(task_result(o)); }
                    todo.push(AtomicPtr::from_ptr(cell_fun(o)).load(Ordering::Acquire));
                }
                EXTERNAL => retire_external_fields(o),
                _ => {}
            }
            if tag(o) != TASK { children(o, &mut todo); }
            (*o).rc = -count;
        }
    }
}

unsafe fn mark_task_result(o: O, todo: &mut Vec<O>, seen: &mut rustc_hash::FxHashSet<usize>) {
    if !seen.insert(o as usize) { return; }
    let r = Ref(o, std::marker::PhantomData);
    let result = unsafe { task_result(o) };
    if result.is_null() {
        r.task_observe();
    } else {
        assert!(r.task_state().converted, "a completed task is converted before sharing");
        todo.push(result);
    }
}
/// `lean_is_exclusive`: the only reference, so that it may be updated in place.
#[inline(always)]
pub unsafe fn is_exclusive(o: O) -> bool {
    unsafe { ref_count(o) == 1 }
}
/// `isShared`: more than one reference (persistent objects count as shared).
#[inline(always)]
pub unsafe fn is_shared(o: O) -> bool {
    unsafe { ref_count(o) != 1 }
}
/// Make `o` and everything it reaches persistent (cached constants). An object shared between threads keeps its
/// atomic count, which other threads may be changing, and stays alive instead through one reference never released.
pub fn mark_persistent(o: O) {
    if is_scalar(o) || o.is_null() || is_in_immutable_range(o as usize) || unsafe { ref_count(o) == 0 } { return; }
    let max = IMMUTABLE_MAX.load(Ordering::Acquire);
    let min = IMMUTABLE_MIN.load(Ordering::Acquire);
    let ranges = (max != 0).then(|| IMMUTABLE_RANGES.read().expect("immutable ranges lock"));
    let mut todo = vec![o];
    let mut seen_tasks = rustc_hash::FxHashSet::default();
    let mut seen_promises = rustc_hash::FxHashSet::default();
    while let Some(o) = todo.pop() {
        // A thunk not forced yet holds a null value.
        if is_scalar(o) || o.is_null() {
            continue;
        }
        if let Some(ranges) = ranges.as_deref() && range_contains(ranges, min, max, o as usize) {
            continue;
        }
        unsafe {
            let count = ref_count(o);
            if count == 0 {
                continue;
            }
            if count < 0 {
                let t = tag(o);
                if t == TASK && seen_tasks.contains(&(o as usize)) { continue; }
                if t == PROMISE && !seen_promises.insert(o as usize) { continue; }
                mt_inc(o, 1);
                match t {
                    TASK => mark_task_result(o, &mut todo, &mut seen_tasks),
                    PROMISE => todo.push(*cell_val(o)),
                    _ => {}
                }
                continue;
            }
            if tag(o) == TASK {
                mark_task_result(o, &mut todo, &mut seen_tasks);
                todo.push(AtomicPtr::from_ptr(cell_fun(o)).load(Ordering::Acquire));
            } else {
                children(o, &mut todo);
            }
            (*o).rc = 0;
        }
    }
}

/// The objects `o` keeps alive through borrowable edges. A published reference can replace its value
/// at any time. Take an owning snapshot with `read_ref` to traverse its payload.
pub unsafe fn children(o: O, out: &mut Vec<O>) {
    unsafe {
        let t = (*o).tag;
        if t <= MAX_CTOR_TAG {
            for i in 0..ctor_num_objs(o) {
                out.push(ctor_get(o, i));
            }
        } else {
            match t {
                ARRAY => {
                    for i in 0..array_size(o) {
                        out.push(array_get(o, i));
                    }
                }
                CLOSURE => {
                    for i in 0..closure_fixed(o) {
                        out.push(*closure_args(o).add(i));
                    }
                }
                REF if shared_ref(o) => {}
                THUNK if ref_count(o) <= 0 => out.push(thunk_value(o)),
                TASK => {
                    out.push(task_result(o));
                    out.push(AtomicPtr::from_ptr(cell_fun(o)).load(Ordering::Acquire));
                }
                PROMISE | REF | THUNK => {
                    out.push(*cell_val(o));
                    out.push(*cell_fun(o));
                }
                _ => {}
            }
        }
    }
}

/// The byte size of an object allocated here.
unsafe fn byte_size(o: O) -> usize {
    unsafe {
        let t = (*o).tag;
        if t <= MAX_CTOR_TAG {
            return (*o).cs_sz as usize;
        }
        match t {
            ARRAY => 24 + 8 * array_cap(o),
            SCALAR_ARRAY => 24 + sarray_elem(o) * array_cap(o),
            STRING => 32 + str_cap(o),
            CLOSURE => 24 + 8 * closure_fixed(o),
            PROMISE | REF | THUNK | TASK => if (*o).other == CELL_CONTEXT_MARK { 32 } else { 24 },
            EXTERNAL => (*o).cs_sz as usize,
            MPZ => 8 + std::mem::size_of::<BigInt>(),
            _ => unreachable!("byte size of an object with tag {t}"),
        }
    }
}

/// Drain objects whose final reference has been released, including work added by finalizers.
#[inline(never)]
unsafe fn destroy(mut o: O) {
    struct Releases {
        pending: Vec<O>,
        draining: bool,
    }
    thread_local! {
        static RELEASES: std::cell::UnsafeCell<Releases> = const {
            std::cell::UnsafeCell::new(Releases { pending: Vec::new(), draining: false })
        };
    }
    RELEASES.with(|cell| unsafe {
        let releases = cell.get();
        if (*releases).draining {
            (*releases).pending.push(o);
            return;
        }
        // A small constructor has no finalizer. Release its fields directly; if they all
        // stay alive, there is no worklist to drain. An aliased field reaches zero once.
        let size = (*o).cs_sz as usize;
        if (*o).tag <= MAX_CTOR_TAG && size <= SMALL {
            release_children(o, &mut (*releases).pending);
            raw_free(o, size);
            let Some(next) = (*releases).pending.pop() else { return; };
            o = next;
        }
        (*releases).draining = true;
        loop {
            release_children(o, &mut (*releases).pending);
            // External finalizers may call dec. No borrow of the work list spans this call.
            free_cell(o);
            let Some(next) = (*releases).pending.pop() else { break; };
            o = next;
        }
        (*releases).draining = false;
    })
}

/// Release the references `o` holds: those dropping to zero are pushed on `todo` to be freed.
#[inline(always)]
unsafe fn release_children(o: O, todo: &mut Vec<O>) {
    #[inline(always)]
    fn rel(c: O, todo: &mut Vec<O>) {
        check_live(c, "release of a field");
        watch(c, "release as a field");
        if !is_scalar(c) && !c.is_null() && unsafe { release_ref(c) } {
            todo.push(c);
        }
    }
    unsafe {
        let t = (*o).tag;
        if t <= MAX_CTOR_TAG {
            for i in 0..ctor_num_objs(o) {
                rel(ctor_get(o, i), todo);
            }
        } else {
            match t {
                ARRAY => {
                    for i in 0..array_size(o) {
                        rel(array_get(o, i), todo);
                    }
                }
                CLOSURE => {
                    for i in 0..closure_fixed(o) {
                        rel(*closure_args(o).add(i), todo);
                    }
                }
                PROMISE | REF | THUNK | TASK => {
                    if t == PROMISE {
                        let task = *cell_val(o);
                        if let Some(observed) = Ref(task, std::marker::PhantomData).task_try_publish(Obj::scalar(0)) {
                            DROPPED_PROMISES.with(|d| d.borrow_mut().push(task as usize));
                            if observed { crate::tasks::notify_shared_completion(); }
                        }
                    }
                    rel(if t == TASK { task_result(o) } else { *cell_val(o) }, todo);
                    rel(if t == TASK { AtomicPtr::from_ptr(cell_fun(o)).load(Ordering::Acquire) } else { *cell_fun(o) }, todo);
                }
                _ => {}
            }
        }
    }
}

thread_local! {
    /// The tasks of promises dropped unresolved (resolved to `none`) since [`take_dropped_promises`], whose dependents
    /// can run. An address is a key only: the task may be gone.
    static DROPPED_PROMISES: std::cell::RefCell<Vec<usize>> = const { std::cell::RefCell::new(Vec::new()) };
}
/// The tasks of promises dropped since the last call.
pub fn take_dropped_promises() -> Vec<usize> {
    DROPPED_PROMISES.with(|d| std::mem::take(&mut *d.borrow_mut()))
}

/// Free the memory of `o` alone (the IR's `del`, and after `destroy` released its children).
pub unsafe fn free_cell(o: O) {
    unsafe {
        if (*o).tag == MPZ {
            ptr::drop_in_place((o as *mut u8).add(8) as *mut BigInt);
        } else if (*o).tag == EXTERNAL && let Some(class) = crate::capi::c_class(o) {
            (class.finalize)(external_data(o) as *mut std::ffi::c_void);
        } else if (*o).tag == EXTERNAL && (*o).other == EXTERNAL_OWNED {
            let finalize = EXTERNAL_FINALIZERS[external_kind(o)].load(std::sync::atomic::Ordering::Relaxed);
            assert_ne!(finalize, 0, "owned external finalizer");
            let finalize: unsafe fn(usize) = std::mem::transmute(finalize);
            finalize(external_data(o));
        }
        let sz = byte_size(o);
        raw_free(o, sz);
    }
}

/// `lean_dec_ref` of `o`'s fields and free its cell, for `reset` when the object is unique: the fields
/// are released and the cell is kept for `reuse`.
pub unsafe fn release_fields(o: O) {
    unsafe {
        for i in 0..ctor_num_objs(o) {
            dec(ctor_get(o, i));
            ctor_set(o, i, bx(0));
        }
    }
}

/// A copy of a constructor object (fields shared, reference counts incremented).
pub unsafe fn copy_ctor(o: O) -> O {
    count_object();
    unsafe {
        let size = (*o).cs_sz;
        let r = raw_alloc(size as usize);
        init(r, (*o).tag, (*o).other, size);
        let header = layout::HEADER as usize;
        ptr::copy_nonoverlapping(o.cast::<u8>().add(header), r.cast::<u8>().add(header), size as usize - header);
        for i in 0..ctor_num_objs(r) {
            inc(ctor_get(r, i));
        }
        r
    }
}

/// A copy of an array with capacity `cap` (elements shared).
pub unsafe fn copy_array(o: O, cap: usize) -> O {
    unsafe {
        let n = array_size(o);
        let r = alloc_array(n, cap.max(n));
        carry_linear_mark(o, r);
        for i in 0..n {
            let x = array_get(o, i);
            inc(x);
            *array_data(r).add(i) = x;
        }
        r
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// `Ref::cell_size` is the bytes the allocator took for the object: for each kind, what this thread's live
    /// small-object bytes grew by when it was allocated.
    #[test]
    fn cell_size_is_what_the_allocator_took() {
        fn check(kind: &str, make: impl FnOnce() -> Obj) {
            let before = small_object_memory().1;
            let o = make();
            let took = small_object_memory().1 - before;
            assert_eq!(o.borrow().cell_size(), took, "{kind}");
        }
        check("constructor", || Obj::ctor_of(1, [Obj::scalar(1), Obj::scalar(2)].into_iter(), 5));
        check("array", || Obj::array([Obj::scalar(1), Obj::scalar(2), Obj::scalar(3)].into_iter()));
        check("string", || Obj::string("cell size"));
        check("closure", || Obj::closure(0, 3));
        // SAFETY: each allocation is a fresh object with scalar fields, which the `Obj` owns.
        unsafe {
            check("scalar array", || Obj::from_raw(alloc_sarray(1, 0, 10)));
            check("ref", || Obj::from_raw(alloc_cell(REF, bx(0), bx(0))));
            check("thunk", || Obj::from_raw(alloc_cell(THUNK, bx(0), bx(0))));
            check("big number", || Obj::from_raw(alloc_mpz(BigInt::from(1u128 << 100))));
        }
    }

    #[test]
    fn unshared_releases_the_consumed_reference_and_owns_the_copied_fields() {
        let child = Obj::ctor(0, [], 0);
        let parent = Obj::ctor(0, [child.clone()], 0);
        let original = parent.clone();
        let original_raw = original.borrow().raw();
        let child_raw = child.borrow().raw();
        let copy = parent.unshared();
        unsafe {
            assert_eq!((*original_raw).rc, 1);
            assert_eq!((*child_raw).rc, 3);
        }
        assert_ne!(copy.borrow().raw(), original_raw);
        assert!(copy.is_exclusive());
        drop(copy);
        unsafe { assert_eq!((*child_raw).rc, 2) };
        drop(original);
        unsafe { assert_eq!((*child_raw).rc, 1) };
    }

    #[test]
    fn borrowed_constructor_copy_keeps_the_source_count_and_owns_its_fields() {
        let child = Obj::ctor(0, [], 0);
        let parent = Obj::ctor(0, [child.clone()], 0);
        let original_raw = parent.borrow().raw();
        let child_raw = child.borrow().raw();
        let copy = parent.borrow().copy_ctor();
        unsafe {
            assert_eq!((*original_raw).rc, 1);
            assert_eq!((*child_raw).rc, 3);
        }
        assert_ne!(copy.borrow().raw(), original_raw);
        assert!(copy.is_exclusive());
        drop(copy);
        unsafe { assert_eq!((*child_raw).rc, 2) };
        drop(parent);
        unsafe { assert_eq!((*child_raw).rc, 1) };
    }

    unsafe fn recycle(f: &mut Free, cell: O, bytes: usize) {
        unsafe {
            *(cell as *mut *mut u8) = f.heads[bytes / 8];
            f.heads[bytes / 8] = cell as *mut u8;
        }
    }

    #[cfg(not(feature = "rc-check"))]
    #[test]
    fn a_constructor_releases_fields_and_recycles_its_cell() {
        unsafe {
            let shared = alloc_ctor(0, 0, 8);
            inc(shared);
            let leaf = alloc_ctor(1, 0, 0);
            // A constructor whose fields outlive it: the shared one loses a reference, the scalar is untouched.
            let direct = alloc_ctor(0, 2, 0);
            ctor_set(direct, 0, shared);
            ctor_set(direct, 1, bx(3));
            dec(direct);
            assert_eq!(ref_count(shared), 1);
            // One whose fields die with it: all three cells go back to their free lists.
            let parent = alloc_ctor(0, 2, 0);
            ctor_set(parent, 0, shared);
            ctor_set(parent, 1, leaf);
            let (shared_cell, leaf_cell, parent_cell) = (shared as *mut u8, leaf as *mut u8, parent as *mut u8);
            dec(parent);
            let heads = small_lists().0;
            assert_eq!(*heads.add(2), shared_cell);
            assert_eq!(*heads.add(1), leaf_cell);
            assert_eq!(*heads.add(3), parent_cell);
        }
    }

    #[test]
    fn aliased_fields_release_each_reference_to_the_child() {
        unsafe {
            for n in [2, 7] {
                for keep_child in [false, true] {
                    for parent_tag in [0, CLOSURE, ARRAY] {
                        let witness = alloc_ctor(0, 0, 0);
                        inc(witness);
                        let child = alloc_closure(0, 2, 1);
                        *closure_args(child) = witness;
                        inc_n(child, (n - 1) as u32 + u32::from(keep_child));

                        let parent = match parent_tag {
                            CLOSURE => {
                                let p = alloc_closure(0, n as u16 + 1, n as u16);
                                for i in 0..n { *closure_args(p).add(i) = child; }
                                p
                            }
                            ARRAY => {
                                let p = alloc_array(n, n);
                                for i in 0..n { *array_data(p).add(i) = child; }
                                p
                            }
                            _ => {
                                let p = alloc_ctor(0, n, 0);
                                for i in 0..n { ctor_set(p, i, child); }
                                p
                            }
                        };
                        dec(parent);
                        if keep_child {
                            assert_eq!(ref_count(child), 1);
                            assert_eq!(ref_count(witness), 2);
                            dec(child);
                        }
                        assert_eq!(ref_count(witness), 1);
                        dec(witness);
                    }
                }
            }
        }
    }

    #[cfg(not(feature = "rc-check"))]
    #[test]
    fn external_finalizers_release_owned_roots_while_other_children_are_pending() {
        type Payload = (O, std::rc::Rc<std::cell::Cell<usize>>);
        unsafe fn finalize(data: usize) {
            let (root, count) = *unsafe { Box::from_raw(data as *mut Payload) };
            count.set(count.get() + 1);
            dec(root);
        }
        let count = std::rc::Rc::new(std::cell::Cell::new(0));
        let mut root = bx(0);
        unsafe {
            for _ in 0..32 {
                let pair = alloc_ctor(0, 2, 0);
                for (index, child) in [bx(0), root].into_iter().enumerate() {
                    let payload: Box<Payload> = Box::new((child, count.clone()));
                    ctor_set(pair, index, alloc_external_owned(241, Box::into_raw(payload) as usize, finalize));
                }
                root = pair;
            }
        }
        dec(root);
        assert_eq!(count.get(), 64);
    }

    #[cfg(not(feature = "rc-check"))]
    #[test]
    fn cached_names_preserve_layout_uncounted_while_scratch_chunks_are_reclaimed() {
        std::thread::spawn(|| {
            use crate::name::{anonymous, cached_name_num, cached_name_str, eq, hash, mk_num, mk_str};
            assert_eq!(small_object_reserved(), 0);
            let mut saved = Vec::new();
            for i in 0..8192 {
                let text = match i % 3 {
                    0 => format!("cached_{i}"),
                    1 => format!("α_日本語_{i}"),
                    _ => "long".repeat(160),
                };
                let start = heartbeats();
                let cached = cached_name_str(anonymous(), &text);
                // The runtime's own cache is not counted.
                assert_eq!(heartbeats() - start, 0);
                let ordinary = mk_str(Obj::<crate::views::Name>::anonymous_impl(), &text);
                assert!(eq(cached, ordinary.borrow()));
                assert_eq!(hash(cached), hash(ordinary.borrow()));
                assert_eq!(cached.ref_count(), 0);
                let field = cached.erase().field(1);
                assert_eq!(field.ref_count(), 0);
                assert_eq!(field.str().as_bytes(), text.as_bytes());
                assert_eq!(field.tag(), STRING);
                drop(ordinary);
                let start = heartbeats();
                let cached_num = cached_name_num(cached, i);
                assert_eq!(heartbeats() - start, 0);
                let ordinary_num = mk_num(cached.to_owned(), i as u64);
                assert!(eq(cached_num, ordinary_num.borrow()));
                drop(ordinary_num);
                saved.push(cached_num);
            }
            let released = FREE.with(|f| unsafe { release_empty_chunks(&mut *f.get()) });
            assert!(released > 0);
            assert_eq!(FREE.with(|f| unsafe { (*f.get()).reserved }), 0);
            let (reserved, live) = small_object_memory();
            assert!(reserved >= live && live > 8192 * 32);
            for (i, cached) in saved.into_iter().enumerate() {
                assert_eq!(cached.ref_count(), 0);
                assert_eq!(cached.erase().field(1).unbox(), i);
                assert_eq!(cached.erase().field(0).ref_count(), 0);
            }
        }).join().unwrap();
    }

    #[test]
    fn empty_chunks_release_without_moving_live_objects_or_leaving_free_list_links() {
        for chunk_size in [1 << 12, CHUNK] {
            let mut f = Free { chunk_size, ..Free::new() };
            unsafe {
                let live = carve(&mut f, 24);
                *(live as *mut u64) = 0x12345678;
                let base = live as usize & !(chunk_size - 1);
                for _ in 0..(3 * chunk_size / 40 + 30) {
                    let cell = carve(&mut f, 40);
                    recycle(&mut f, cell, 40);
                }
                assert!(f.chunks.len() >= 3);
                let reserved = f.reserved;
                assert_eq!(release_empty_chunks(&mut f), reserved - chunk_size);
                assert_eq!(f.reserved, chunk_size);
                assert_eq!(*(live as *const u64), 0x12345678);
                assert!(f.next.is_null() && f.end.is_null());
                let mut cell = f.heads[5];
                while !cell.is_null() {
                    assert_eq!(cell as usize & !(chunk_size - 1), base);
                    cell = *(cell as *const *mut u8);
                }
                let next = carve(&mut f, 64);
                recycle(&mut f, next, 64);
                recycle(&mut f, live, 24);
                assert_eq!(release_empty_chunks(&mut f), 2 * chunk_size);
                assert_eq!((f.reserved, f.tails), (0, 0));
                assert!(f.chunks.is_empty() && f.heads.iter().all(|h| h.is_null()));
            }
        }
    }

    #[cfg(feature = "heap-check")]
    #[test]
    fn freed_cells_keep_their_marks_through_reuse_and_chunk_release() {
        unsafe {
            let make = |i: usize| {
                let o = alloc_ctor(0, i % 6, 8 * (i % 3));
                for j in 0..i % 6 { ctor_set(o, j, bx(j)); }
                o
            };
            let mut kept = Vec::new();
            for round in 0..3 {
                for i in 0..20_000 {
                    let o = make(i);
                    if i % 7 == 0 { kept.push(o) } else { dec(o) }
                }
                if round == 1 { FREE.with(|f| release_empty_chunks(&mut *f.get())); }
            }
            for o in kept { dec(o); }
            FREE.with(|f| release_empty_chunks(&mut *f.get()));
            for i in 0..20_000 { dec(make(i)); }
        }
    }

    #[test]
    fn a_live_current_chunk_preserves_its_unused_tail_and_free_cells() {
        for chunk_size in [1 << 12, CHUNK] {
            let mut f = Free { chunk_size, ..Free::new() };
            unsafe {
                let live = carve(&mut f, 24);
                let cell = carve(&mut f, 16);
                recycle(&mut f, cell, 16);
                let next = f.next;
                assert_eq!(release_empty_chunks(&mut f), 0);
                assert_eq!(f.next, next);
                assert_eq!(f.heads[2], cell as *mut u8);
                recycle(&mut f, live, 24);
                assert_eq!(release_empty_chunks(&mut f), chunk_size);
                assert_eq!((f.reserved, f.tails), (0, 0));
            }
        }
    }

    #[test]
    fn foreign_free_cells_prevent_their_owner_chunk_from_being_reclaimed() {
        for chunk_size in [1 << 12, CHUNK] {
            let (mut owner, mut receiver) = (Free { chunk_size, ..Free::new() }, Free { chunk_size, ..Free::new() });
            unsafe {
                let foreign = carve(&mut owner, 24);
                let local = carve(&mut owner, 24);
                recycle(&mut owner, local, 24);
                recycle(&mut receiver, foreign, 24);
                let other = carve(&mut receiver, 24);
                recycle(&mut receiver, other, 24);
                assert_eq!(release_empty_chunks(&mut owner), 0);
                assert_eq!(release_empty_chunks(&mut receiver), chunk_size);
                assert_eq!(receiver.heads[3], foreign as *mut u8);
                receiver.heads[3] = *(foreign as *const *mut u8);
                recycle(&mut owner, foreign, 24);
                assert_eq!(release_empty_chunks(&mut owner), chunk_size);
                assert!(owner.heads.iter().chain(receiver.heads.iter()).all(|h| h.is_null()));
            }
        }
    }

    #[test]
    fn mixed_size_reuse_and_reclamation_preserve_live_cells() {
        for chunk_size in [1 << 12, CHUNK] {
            let mut f = Free { chunk_size, ..Free::new() };
            let mut live = Vec::new();
            let mut random = 37u64;
            unsafe {
                for step in 0..40_000u64 {
                    random ^= random << 13;
                    random ^= random >> 7;
                    random ^= random << 17;
                    if !live.is_empty() && random & 3 == 0 {
                        let (cell, bytes, stamp) = live.swap_remove(random as usize % live.len());
                        assert_eq!(*(cell as *const u64), stamp);
                        recycle(&mut f, cell, bytes);
                    } else {
                        let bytes = (random as usize % (SMALL / 8) + 1) * 8;
                        let head = &mut f.heads[bytes / 8];
                        let cell = if head.is_null() { carve(&mut f, bytes) }
                            else {
                                let cell = *head;
                                *head = *(cell as *const *mut u8);
                                cell as O
                            };
                        *(cell as *mut u64) = step;
                        live.push((cell, bytes, step));
                    }
                    if step % 257 == 0 { release_empty_chunks(&mut f); }
                }
                for (cell, bytes, stamp) in live {
                    assert_eq!(*(cell as *const u64), stamp);
                    recycle(&mut f, cell, bytes);
                }
                let reserved = f.reserved;
                assert_eq!(release_empty_chunks(&mut f), reserved);
                assert_eq!((f.reserved, f.tails), (0, 0));
                assert!(f.chunks.is_empty() && f.heads.iter().all(|h| h.is_null()));
            }
        }
    }

    #[test]
    fn marking_shares_a_graph_and_stops_at_persistent_and_shared_objects() {
        unsafe {
            let persistent = alloc_ctor(0, 0, 8);
            mark_persistent(persistent);
            // An object already shared, over a child left unshared so that a traversal past it would show.
            let below = alloc_ctor(0, 0, 8);
            let shared = alloc_ctor(0, 1, 0);
            ctor_set(shared, 0, below);
            (*shared).rc = -1;
            let plain = alloc_ctor(0, 0, 8);
            inc(plain);
            let root = alloc_ctor(0, 3, 0);
            ctor_set(root, 0, persistent);
            ctor_set(root, 1, shared);
            ctor_set(root, 2, plain);
            mark_mt(root);
            assert_eq!((ref_count(root), ref_count(plain), ref_count(persistent), ref_count(shared), ref_count(below)), (-1, -2, 0, -1, 1));
            assert!(is_mt(root) && is_shared(root) && !is_exclusive(root));
            inc(root);
            assert_eq!(ref_count(root), -2);
            dec(root);
            assert_eq!(ref_count(root), -1);
            dec(plain);
            assert_eq!(ref_count(plain), -1);
            // The last release frees the graph; `below` goes with `shared`.
            dec(root);
        }
    }

    #[test]
    fn marking_a_promise_keeps_its_pending_task_shared() {
        unsafe {
            let task = alloc_cell(TASK, std::ptr::null_mut(), bx(0));
            (*task).rc = -1;
            let promise = alloc_cell(PROMISE, task, bx(0));
            mark_mt(promise);
            assert_eq!((ref_count(promise), ref_count(task)), (-1, -1));
            dec(promise);
        }
    }

    #[test]
    fn reference_payloads_are_retained_through_parallel_updates() {
        use std::sync::Barrier;
        for persistent in [false, true] {
            let reference = unsafe { alloc_cell(REF, mk_string("first"), bx(0)) };
            if persistent { mark_persistent(reference); } else { mark_mt(reference); }
            let address = reference as usize;
            let start = Barrier::new(2);
            std::thread::scope(|threads| {
                threads.spawn(|| unsafe {
                    start.wait();
                    for _ in 0..200 {
                        let value = Obj::from_raw(read_ref(address as O, false));
                        assert!(matches!(str_ref(value.borrow().raw()), "first" | "second" | "third"));
                    }
                });
                start.wait();
                for _ in 0..200 {
                    unsafe {
                        let previous = Obj::from_raw(read_ref(reference, true));
                        assert!(matches!(str_ref(previous.borrow().raw()), "first" | "third"));
                        put_shared_ref(reference, mk_string("second"));
                        let previous = Ref::from_raw(reference).swap_shared_ref(Obj::string("third"));
                        assert_eq!(previous.borrow().str(), "second");
                    }
                }
            });
            if persistent {
                // This fixture owns the cell, and its other reader has left.
                unsafe { (*reference).rc = 1; }
            }
            dec(reference);
        }
    }

    #[test]
    fn a_foreign_free_cell_is_not_subtracted_from_the_receivers_reservation() {
        let value = mk_string("freed on another thread");
        mark_mt(value);
        let address = value as usize;
        std::thread::spawn(move || {
            dec(address as O);
            assert_eq!(small_object_memory(), (0, 0));
        }).join().unwrap();
    }

    #[test]
    fn marking_a_shared_object_persistent_keeps_its_atomic_count() {
        unsafe {
            let shared = alloc_ctor(0, 0, 8);
            mark_mt(shared);
            mark_persistent(shared);
            assert_eq!(ref_count(shared), -2);
        }
    }

    #[test]
    fn an_external_entry_carries_only_the_fields_it_owns() {
        use crate::layout::{EXTERNAL_FIELDS as FIELDS, EXTERNAL_TAG as TAG};
        let carried = |o: Ref<'_>| [TAG, FIELDS, FIELDS + 8].map(|off| unsafe { *((o.0 as *mut u8).add(off as usize) as *const usize) });
        let child = Obj::ctor(0, [], 8);
        let mut entry = ExternalEntry::new(7, 1, 2);
        entry.set_field(1, child.clone());
        let held = entry.object().to_owned();
        assert_eq!(carried(held.borrow()), [3, 0, child.borrow().addr()]);
        assert!(entry.field_of(held.borrow(), 1).is_some_and(|field| field.same(child.borrow())));
        // A moved object carries its new entry's fields, none yet; the new entry keeps the old one's.
        let mut moved = entry.move_to(8, 2);
        assert_eq!(held.borrow().external_word(), Some((8, 2)));
        assert_eq!(carried(held.borrow()), [3, 0, 0]);
        assert!(moved.field_of(held.borrow(), 1).is_none());
        moved.set_field(0, child.clone());
        assert_eq!(carried(held.borrow()), [3, child.borrow().addr(), 0]);
        assert_eq!(child.borrow().ref_count(), 3);
        // A retired entry keeps its fields while others hold the object, and releases them once it holds it alone.
        moved.retire(99);
        assert_eq!(held.borrow().external_word().map(|(kind, _)| kind), Some(99));
        assert_eq!(carried(held.borrow()), [0, 0, 0]);
        assert_eq!(child.borrow().ref_count(), 3);
        assert!(!moved.is_unused());
        drop(held);
        assert!(moved.is_unused());
        drop(moved);
        assert_eq!(child.borrow().ref_count(), 1);
        // An entry dropped while others hold its object leaves its fields, which borrows may still read.
        let mut kept = ExternalEntry::new(7, 0, 0);
        kept.set_field(0, child.clone());
        let object = kept.object().to_owned();
        drop(kept);
        assert_eq!(child.borrow().ref_count(), 2);
        assert_eq!(carried(object.borrow()), [1, 0, 0]);
    }

    #[test]
    fn a_shared_external_carries_no_fields() {
        use crate::layout::{EXTERNAL_FIELDS as FIELDS, EXTERNAL_TAG as TAG};
        unsafe {
            let child = alloc_ctor(0, 0, 8);
            let o = alloc_external_fields(7, 0, 2);
            set_external_field(o, 1, child);
            let carried = |o: O| [TAG, FIELDS + 8].map(|off| *((o as *mut u8).add(off as usize) as *const usize));
            assert_eq!(carried(o), [3, child as usize]);
            mark_mt(o);
            assert_eq!(carried(o), [0, 0]);
            set_external_field(o, 1, child);
            assert_eq!(carried(o), [0, 0]);
            dec(o);
            dec(child);
        }
    }

    #[test]
    fn a_sole_reference_is_one_reference_shared_or_not() {
        unsafe {
            let o = alloc_ctor(0, 0, 8);
            assert!(sole_reference(o));
            inc(o);
            assert!(!sole_reference(o));
            mark_mt(o);
            assert!(!sole_reference(o));
            dec(o);
            assert!(sole_reference(o));
            dec(o);
        }
    }

    static FINALIZED: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);

    unsafe fn count_finalized(_: usize) {
        FINALIZED.fetch_add(1, std::sync::atomic::Ordering::SeqCst);
    }

    #[test]
    fn shared_counts_change_atomically_and_any_thread_frees_on_the_last_release() {
        const THREADS: usize = 8;
        const ROUNDS: usize = 100_000;
        struct Shared(O);
        unsafe impl Send for Shared {}
        unsafe {
            let payload = alloc_external_owned(201, 0, count_finalized);
            let root = alloc_ctor(0, 1, 0);
            ctor_set(root, 0, payload);
            mark_mt(root);
            let workers: Vec<_> = (0..THREADS).map(|_| {
                inc(root);
                let o = Shared(root);
                std::thread::spawn(move || {
                    let o = o;
                    let copy = copy_ctor(o.0);
                    assert_eq!(ctor_get(copy, 0), ctor_get(o.0, 0));
                    dec(copy);
                    for _ in 0..ROUNDS {
                        inc_n(o.0, 2);
                        dec(o.0);
                        dec(o.0);
                    }
                    dec(o.0);
                })
            }).collect();
            for w in workers { w.join().unwrap(); }
            assert_eq!(ref_count(root), -1);
            assert_eq!(FINALIZED.load(std::sync::atomic::Ordering::SeqCst), 0);
            let last = Shared(root);
            std::thread::spawn(move || { let last = last; dec(last.0) }).join().unwrap();
            assert_eq!(FINALIZED.load(std::sync::atomic::Ordering::SeqCst), 1);
        }
    }

    /// An erased value read or written as what it is not stops with a message naming the access, instead of reading
    /// or writing outside the object.
    #[test]
    fn erased_access_checks_kind_and_bounds() {
        let panics = |f: &dyn Fn()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err();
        let pair = Obj::ctor(1, [Obj::scalar(7), Obj::string("x")], 8);
        let r = pair.borrow();
        assert_eq!(r.object_kind(), ObjKind::Ctor(1));
        assert_eq!(r.field(0).unbox(), 7);
        assert_eq!(r.field(1).str(), "x");
        assert_eq!(r.scalar_field::<u64>(2, 0), 0);
        assert!(panics(&|| { r.field(2); }));
        assert!(panics(&|| { r.field(0).field(0); }));
        assert!(panics(&|| { r.field(0).tag(); }));
        assert!(panics(&|| { r.field(1).field(0); }));
        assert!(panics(&|| { r.str(); }));
        assert!(panics(&|| { r.array_get(0); }));
        assert!(panics(&|| { r.scalar_field::<u64>(2, 1); }));
        assert!(panics(&|| { r.scalar_field::<u64>(1, 0); }));
        let array = Obj::array([Obj::scalar(1)].into_iter());
        assert_eq!(array.borrow().object_kind(), ObjKind::Array);
        assert_eq!(array.borrow().array_get(0).unbox(), 1);
        assert!(panics(&|| { array.borrow().array_get(1); }));
        assert!(panics(&|| { array.borrow().field(0); }));
    }

    /// Writes check exclusivity and bounds, and a replaced field holds a value of its type throughout.
    #[test]
    fn writes_check_exclusivity_and_leave_no_hole() {
        let panics = |f: &mut dyn FnMut()| std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).is_err();
        let mut pair = Obj::ctor(0, [Obj::string("a"), Obj::scalar(2)], 0);
        let old = pair.replace(0, Obj::string("b"));
        assert_eq!(old.borrow().str(), "a");
        assert_eq!(pair.borrow().field(0).str(), "b");
        pair.update(1, |v| Obj::scalar(v.borrow().unbox() + 1));
        assert_eq!(pair.borrow().field(1).unbox(), 3);
        assert!(panics(&mut || { pair.set(2, Obj::scalar(0)); }));
        assert!(panics(&mut || { pair.set_scalar_field::<u8>(2, 0, 1); }));
        let shared = pair.clone();
        assert!(panics(&mut || { pair.set(0, Obj::scalar(0)); }));
        drop(shared);
        let mut array = Obj::array([Obj::scalar(1), Obj::scalar(2)].into_iter());
        assert_eq!(array.array_replace(1, Obj::scalar(5)).borrow().unbox(), 2);
        assert_eq!(array.borrow().array_get(1).unbox(), 5);
        assert!(panics(&mut || { array.array_set(2, Obj::scalar(0)); }));
    }

    #[test]
    fn mark_persistent_and_mt_skip_registered_immutable_ranges_without_deref() {
        let base = 0x5f5f_0000_0000usize;
        register_immutable_range(base, 4096);
        let unmapped: O = std::ptr::without_provenance_mut(base + 0x100);
        // Must short-circuit via range table without dereferencing `unmapped`.
        mark_persistent(unmapped);
        mark_mt(unmapped);
        unregister_immutable_range(base, 4096);
        assert!(!is_in_immutable_range(base + 0x100));
    }
}

impl<'a> Ref<'a> {
    /// Whether the value is a scalar array of `elem`-byte elements.
    #[inline(always)]
    pub fn is_scalar_array_of(self, elem: usize) -> bool {
        // SAFETY: a heap object's header gives its kind, and a scalar array's its element size.
        !is_scalar(self.0) && unsafe { tag(self.0) == SCALAR_ARRAY && sarray_elem(self.0) == elem }
    }
}

impl<'a> Ref<'a> {
    /// The value as an array of erased elements, when it is an array.
    #[inline(always)]
    pub fn as_array(self) -> Option<Ref<'a, crate::view::Array<Any>>> {
        (self.object_kind() == ObjKind::Array).then_some(Ref(self.0, std::marker::PhantomData))
    }

    /// The value as an `ST.Ref σ Any`, when it is a mutable cell.
    #[inline(always)]
    pub fn as_any_ref(self) -> Option<Ref<'a, crate::view::StRef<Any>>> {
        (self.object_kind() == ObjKind::Ref).then_some(Ref(self.0, std::marker::PhantomData))
    }

    /// The value as an `ST.Ref σ T`, checking that it is a cell whose current value has shape `T`.
    pub fn as_st_ref<T: crate::verified::Shape>(self) -> Result<Ref<'a, crate::view::StRef<T>>, String> {
        let cell = self.as_any_ref().ok_or_else(|| format!("an ST.Ref: {:?}", self.object_kind()))?;
        cell.get_owned().borrow().downcast::<T>()?;
        Ok(Ref(self.0, std::marker::PhantomData))
    }
}

impl Obj<crate::view::Array<Any>> {
    /// The array as one of `T`s, each element checked to be one in its outermost object ([`Ref::downcast`]): the whole
    /// check when `T`'s shape queues nothing (its contents are scalars: `ByteArray`, `Float`).
    pub fn downcast_elements<T: crate::verified::Shape>(self) -> Result<Obj<crate::view::Array<T>>, String> {
        for e in self.borrow().iter() {
            e.downcast::<T>()?;
        }
        let o = std::mem::ManuallyDrop::new(self);
        Ok(Obj(o.0, std::marker::PhantomData))
    }
}

impl<'a> Ref<'a> {
    /// The value of a big number object (a `Nat` or `Int` too large for a scalar), `None` for another value.
    pub fn big_number(self) -> Option<BigInt> {
        if is_scalar(self.0) { return None; }
        // SAFETY: a heap object's header gives its kind; a big number object holds its value in either layout.
        unsafe { (tag(self.0) == MPZ).then(|| mpz_value(self.0)) }
    }
}

// Lean's sharing (`ShareCommon`): an object's value as its salient bytes, which sharing compares and hashes.

/// The part of an object's storage that contributes to its value, excluding unused capacity.
unsafe fn salient_size(o: O) -> usize {
    unsafe {
        match tag(o) {
            t if t <= MAX_CTOR_TAG => (*o).cs_sz as usize,
            ARRAY => 24 + 8 * array_size(o),
            SCALAR_ARRAY => 24 + sarray_elem(o) * array_size(o),
            STRING => 32 + str_size(o),
            CLOSURE => 24 + 8 * closure_fixed(o),
            REF | PROMISE => 16,
            THUNK | TASK | EXTERNAL => 24,
            _ => (*o).cs_sz as usize,
        }
    }
}

unsafe fn salient_body<'a>(o: O) -> &'a [u8] {
    unsafe { std::slice::from_raw_parts(o.cast::<u8>().add(8), salient_size(o) - 8) }
}

/// Equality of the salient bytes of a non-scalar object. Child objects compare by pointer.
fn share_equal(a: O, b: O) -> bool {
    if a == b {
        return true;
    }
    if is_scalar(a) || is_scalar(b) {
        return false;
    }
    unsafe {
        let t = tag(a);
        if t != tag(b) {
            return false;
        }
        if t == MPZ {
            return mpz_value(a) == mpz_value(b);
        }
        if t == CLOSURE {
            let n = closure_fixed(a);
            return other(a) == other(b)
                && closure_fun(a) == closure_fun(b)
                && closure_arity(a) == closure_arity(b)
                && n == closure_fixed(b)
                && (0..n).all(|i| *closure_args(a).add(i) == *closure_args(b).add(i));
        }
        other(a) == other(b)
            && salient_size(a) == salient_size(b)
            && salient_body(a) == salient_body(b)
    }
}

fn combine_hash(mut h: u64, mut k: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    k = k.wrapping_mul(M);
    k ^= k >> 47;
    k ^= M;
    h ^= k;
    h.wrapping_mul(M)
}

fn hash_bytes(bytes: &[u8], seed: u64) -> u64 {
    const M: u64 = 0xc6a4_a793_5bd1_e995;
    let mut h = seed ^ (bytes.len() as u64).wrapping_mul(M);
    let mut chunks = bytes.chunks_exact(8);
    for chunk in &mut chunks {
        let mut k = u64::from_le_bytes(chunk.try_into().expect("eight bytes"));
        k = k.wrapping_mul(M);
        k ^= k >> 47;
        k = k.wrapping_mul(M);
        h ^= k;
        h = h.wrapping_mul(M);
    }
    let rest = chunks.remainder();
    if !rest.is_empty() {
        for (i, &byte) in rest.iter().enumerate() {
            h ^= (byte as u64) << (8 * i);
        }
        h = h.wrapping_mul(M);
    }
    h ^= h >> 47;
    h = h.wrapping_mul(M);
    h ^ (h >> 47)
}

/// Lean's object hash over the salient body; big integers use their numeric low word.
fn share_hash(o: O) -> u64 {
    if is_scalar(o) {
        return o as u64;
    }
    unsafe {
        let t = tag(o);
        if t == MPZ {
            let (sign, digits) = mpz_value(o).to_u32_digits();
            let low = digits.first().copied().unwrap_or(0);
            let low = if sign == num_bigint::Sign::Minus {
                low.wrapping_neg()
            } else {
                low
            };
            return combine_hash(t as u64, low as u64);
        }
        let seed = combine_hash(t as u64, other(o) as u64) as u32 as u64;
        if t == CLOSURE {
            let mut bytes = Vec::with_capacity(16 + 8 * closure_fixed(o));
            bytes.extend_from_slice(&closure_fun(o).to_le_bytes());
            bytes.extend_from_slice(&(closure_arity(o) as u16).to_le_bytes());
            bytes.extend_from_slice(&(closure_fixed(o) as u16).to_le_bytes());
            bytes.extend_from_slice(&[0; 4]);
            for i in 0..closure_fixed(o) {
                bytes.extend_from_slice(&(*closure_args(o).add(i) as usize).to_le_bytes());
            }
            return hash_bytes(&bytes, seed);
        }
        hash_bytes(salient_body(o), seed)
    }
}

impl<'a> Ref<'a> {
    /// Whether the value equals `other` as Lean's sharing compares objects (`lean_sharecommon_eq`): the same scalar or
    /// object, or objects of the same kind and salient bytes (object fields by pointer), big numbers by value.
    pub fn share_eq(self, other: Ref<'_>) -> bool {
        share_equal(self.0, other.0)
    }
    /// The value's hash as Lean's sharing computes it (`lean_sharecommon_hash`), over its salient bytes.
    pub fn share_hash(self) -> u64 {
        share_hash(self.0)
    }
    /// An exclusive copy of a string, scalar array or big number, with the same salient bytes; a panic for another
    /// value.
    pub fn fresh_copy(self) -> Obj {
        let o = self.0;
        // SAFETY: a heap object of the kind checked, copied into a fresh object of its size and contents.
        let copy = unsafe {
            match (!is_scalar(o)).then(|| tag(o)) {
                Some(SCALAR_ARRAY) => {
                    let (n, elem) = (array_size(o), sarray_elem(o));
                    let copy = alloc_sarray(elem, n, n);
                    std::ptr::copy_nonoverlapping(sarray_data(o), sarray_data(copy), elem * n);
                    copy
                }
                Some(STRING) => alloc_string_cap(str_bytes(o), str_size(o), str_len(o)),
                Some(MPZ) => alloc_mpz(mpz_value(o)),
                _ => misuse("copying a value that is not a string, scalar array or big number", o),
            }
        };
        Obj(copy, std::marker::PhantomData)
    }
}

impl Obj {
    /// The value as a `U`, checked as [`Ref::downcast`] checks it.
    #[inline(always)]
    pub fn downcast<U: crate::verified::Shape>(self) -> Result<Obj<U>, String> {
        self.borrow().downcast::<U>()?;
        Ok(Obj(self.into_raw(), std::marker::PhantomData))
    }
}

impl Ref<'_> {
    /// Whether one reference keeps the value, an object (`sole_reference`): its holder's. False for a scalar.
    #[inline(always)]
    pub fn is_sole_reference(self) -> bool {
        // SAFETY: an object's count, read atomically.
        !is_scalar(self.0) && unsafe { sole_reference(self.0) }
    }
}

/// A host table's entry for an `EXTERNAL_FIELDS` object ([`alloc_external_fields`]): a reference to the object and the
/// fields it carries for native code, which the entry owns. The object carries no field but its entry's, and stops
/// carrying them before the entry lets them go, so native code never reads a freed field. A field is borrowed as long as
/// the object ([`ExternalEntry::field_of`]): the entry lets its fields go only once it holds the object's last reference
/// (a host keeps the entries of objects it retired ([`ExternalEntry::retire`]) until then); dropping an entry whose object
/// others hold leaks them. The host rewrites the object's kind and data words while other threads may hold it, with release stores that
/// [`external_kind`] acquires. Six words (handle tables hold one entry per term): the object, its low bit set once it is
/// retired ([`ExternalEntry::retire`]); the fields, 0 for one not set; and the fields of the entry the object had before
/// [`ExternalEntry::move_to`], kept as long as the object's own.
pub struct ExternalEntry {
    object: std::ptr::NonNull<Header>,
    fields: [O; EXTERNAL_FIELD_COUNT],
    prior: Option<Box<[O; EXTERNAL_FIELD_COUNT]>>,
}

const MOVED: usize = 1;
const _: () = assert!(std::mem::size_of::<Option<ExternalEntry>>() == 8 * (2 + EXTERNAL_FIELD_COUNT));

impl ExternalEntry {
    /// A new object of kind word `kind` and data word `data`, standing for a constructor of tag `tag`, with no fields.
    pub fn new(kind: usize, data: usize, tag: usize) -> Self {
        // SAFETY: a fresh object, carrying no fields.
        let object = unsafe { alloc_external_fields(kind, data, tag) };
        Self { object: std::ptr::NonNull::new(object).expect("an allocated object"), fields: [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT], prior: None }
    }
    #[inline(always)]
    fn ptr(&self) -> O {
        self.object.as_ptr().map_addr(|a| a & !MOVED)
    }
    #[inline(always)]
    fn carries(&self) -> bool {
        self.object.as_ptr() as usize & MOVED == 0
    }
    fn set_moved(&mut self) {
        let moved = self.object.as_ptr().map_addr(|a| a | MOVED);
        self.object = std::ptr::NonNull::new(moved).expect("a tagged object");
    }
    #[inline(always)]
    pub fn object(&self) -> Ref<'_> {
        Ref(self.ptr(), std::marker::PhantomData)
    }
    /// Whether the entry holds the object's only reference.
    #[inline(always)]
    pub fn is_unused(&self) -> bool {
        self.object().is_sole_reference()
    }
    /// Whether the entry owns any projected fields (current or prior) that borrows might still read.
    #[inline(always)]
    pub fn has_fields(&self) -> bool {
        self.prior.is_some() || self.fields.iter().any(|f| !f.is_null())
    }
    /// Field `i` of `object`, the entry's, once set: borrowed as long as the object.
    #[inline(always)]
    pub fn field_of<'a>(&self, object: Ref<'a>, i: usize) -> Option<Ref<'a>> {
        assert!(object.0 == self.ptr(), "a field of another entry's object");
        let v = *self.fields.get(i)?;
        // The entry keeps `v` while `object` lives (see the type).
        (!v.is_null()).then(|| Ref(v, std::marker::PhantomData))
    }
    /// Own `v` as field `i` (below `EXTERNAL_FIELD_COUNT`, not set yet), which the object carries from now on (unless
    /// it is shared between threads: `set_external_field`).
    pub fn set_field(&mut self, i: usize, v: Obj) {
        assert!(self.fields[i].is_null(), "setting a field twice");
        let v = v.into_raw();
        if self.carries() {
            // SAFETY: the entry's object, which carries a field the entry owns.
            unsafe { set_external_field(self.ptr(), i, v) };
        }
        self.fields[i] = v;
    }
    /// The entry's fields and its prior entry's, which it no longer owns.
    fn release_fields(&mut self) -> [Option<Obj>; 2 * EXTERNAL_FIELD_COUNT] {
        let fields = std::mem::replace(&mut self.fields, [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT]);
        let prior = self.prior.take().map_or([std::ptr::null_mut(); EXTERNAL_FIELD_COUNT], |p| *p);
        let mut all = [std::ptr::null_mut(); 2 * EXTERNAL_FIELD_COUNT];
        all[..EXTERNAL_FIELD_COUNT].copy_from_slice(&fields);
        all[EXTERNAL_FIELD_COUNT..].copy_from_slice(&prior);
        all.map(|f| (!f.is_null()).then(|| Obj(f, std::marker::PhantomData)))
    }
    /// The fields of an unused entry ([`ExternalEntry::is_unused`]), its prior entry's too, which the object stops
    /// carrying.
    pub fn take_fields(&mut self) -> [Option<Obj>; 2 * EXTERNAL_FIELD_COUNT] {
        assert!(self.is_unused(), "taking the fields of an object others hold");
        self.uncarry();
        self.release_fields()
    }
    /// The entry of the object from now on, without fields, its kind and data words `kind` and `data`: it keeps this
    /// entry's fields, which the object no longer carries, as long as its own.
    pub fn move_to(mut self, kind: usize, data: usize) -> ExternalEntry {
        assert!(self.carries() && self.prior.is_none(), "moving a retired or moved object");
        self.uncarry();
        let o = self.ptr();
        // SAFETY: an external object's words, which every reader loads atomically.
        unsafe {
            external_word_at(o, layout::EXTERNAL_DATA).store(data, Ordering::Relaxed);
            external_word_at(o, layout::EXTERNAL_KIND).store(kind, Ordering::Release);
        }
        let fields = std::mem::replace(&mut self.fields, [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT]);
        let object = self.object;
        // The new entry takes this one's reference over.
        std::mem::forget(self);
        ExternalEntry { object, fields: [std::ptr::null_mut(); EXTERNAL_FIELD_COUNT], prior: Some(Box::new(fields)) }
    }
    /// Retire the object, when it is still this entry's: it carries nothing from now on, its tag neither, and its kind
    /// word becomes `kind`. The entry keeps its fields, which borrows may still read, until it holds the object's last
    /// reference.
    pub fn retire(&mut self, kind: usize) {
        if self.carries() {
            let o = self.ptr();
            // SAFETY: the entry's object, whose words every reader loads atomically; one shared between threads
            // carries nothing (`mark_mt`).
            unsafe {
                if !is_mt(o) { retire_external_fields(o); }
                external_word_at(o, layout::EXTERNAL_KIND).store(kind, Ordering::Release);
            }
            self.set_moved();
        }
    }
    /// Retire the object when others still hold it; otherwise release its fields and object in one check.
    /// Returns `Some(self)` only when the entry still has holders AND owns projected fields that must be retained.
    #[inline]
    pub fn retire_if_used(mut self, kind: usize) -> Option<Self> {
        if self.is_unused() {
            for f in self.fields {
                if !f.is_null() { dec(f); }
            }
            if let Some(prior) = self.prior.take() {
                for f in *prior {
                    if !f.is_null() { dec(f); }
                }
            }
            let o = self.ptr();
            std::mem::forget(self);
            dec(o);
            return None;
        }
        self.retire(kind);
        if !self.is_unused() && self.has_fields() {
            Some(self)
        } else {
            None
        }
    }
    fn uncarry(&mut self) {
        let o = self.ptr();
        // SAFETY: the entry's object; one shared between threads carries nothing (`mark_mt`).
        if self.carries() {
            unsafe { if !is_mt(o) { clear_external_fields(o); } }
        }
    }
}

impl Drop for ExternalEntry {
    #[inline]
    fn drop(&mut self) {
        if self.is_unused() {
            // Sole reference: no other thread or Lean code holds `self.ptr()`, and freeing it does not read fields.
            for f in self.fields {
                if !f.is_null() { dec(f); }
            }
            if let Some(prior) = self.prior.take() {
                for f in *prior {
                    if !f.is_null() { dec(f); }
                }
            }
        } else {
            self.uncarry();
        }
        // Otherwise the fields stay: borrows of them may last as long as the object, which others hold.
        dec(self.ptr());
    }
}

/// The state of a task: whether it completed, and whether its result was converted ([`Ref::convert_task_result`]) and
/// is stable.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct TaskState {
    pub completed: bool,
    pub converted: bool,
    pub stable: bool,
    pub owner: usize,
}

impl<'a> Ref<'a> {
    /// A mutable cell's value and function (an `ST.Ref`'s or an unevaluated thunk's; either can be empty), owned, when
    /// no other thread shares the cell; `None` for another value.
    pub fn cell_contents(self) -> Option<(Option<Obj>, Option<Obj>)> {
        if !matches!(self.object_kind(), ObjKind::Ref | ObjKind::Thunk) || self.ref_count() <= 0 { return None; }
        // SAFETY: an unshared cell's two slots, read on its thread.
        let parts = unsafe { [*cell_val(self.0), *cell_fun(self.0)] };
        let [v, f] = parts.map(|p| (!p.is_null()).then(|| { inc(p); Obj(p, std::marker::PhantomData) }));
        Some((v, f))
    }
    /// Let the unshared cell escape its context ([`ESCAPED_CONTEXT`]), its value and function `value` and `fun` from
    /// now on (an empty one stays empty).
    pub fn escape_cell(self, value: Option<Obj>, fun: Option<Obj>) {
        assert!(matches!(self.object_kind(), ObjKind::Ref | ObjKind::Thunk) && self.ref_count() > 0, "an unshared cell");
        // SAFETY: an unshared cell, written on its thread; what it held was lent only as owned copies
        // ([`Ref::cell_contents`]).
        unsafe {
            set_cell_context(self.0, ESCAPED_CONTEXT);
            for (slot, new) in [cell_val(self.0), cell_fun(self.0)].into_iter().zip([value, fun]) {
                let old = std::mem::replace(&mut *slot, new.map_or(std::ptr::null_mut(), Obj::into_raw));
                if !old.is_null() { dec(old); }
            }
        }
    }
    /// Whether this cell is shared across threads or persistent.
    #[inline(always)]
    pub fn is_shared_cell(self) -> bool {
        self.ref_count() <= 0
    }
    /// Read a `REF` cell's value (`ST.Ref.get` or `ST.Ref.take`), handling both local and shared cells.
    #[inline(always)]
    pub fn read_ref_cell(self, take: bool) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a reference cell");
        Obj(unsafe { read_ref(self.0, take) }, std::marker::PhantomData)
    }
    /// Store `value` into an empty shared `REF` cell after `take`.
    pub fn put_shared_ref(self, value: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a reference cell");
        unsafe { put_shared_ref(self.0, value.into_raw()); }
    }
    /// Atomically replace a full shared `REF` cell's value, transferring the previous reference to the caller.
    pub fn swap_shared_ref(self, value: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a reference cell");
        let v = value.into_raw();
        mark_mt(v);
        let prev = unsafe {
            let slot = published_cell_value(self.0);
            let mut previous = slot.load(Ordering::Relaxed);
            loop {
                if !previous.is_null() {
                    match slot.compare_exchange_weak(previous, v, Ordering::AcqRel, Ordering::Relaxed) {
                        Ok(old) => break old,
                        Err(current) => previous = current,
                    }
                } else {
                    std::hint::spin_loop();
                    previous = slot.load(Ordering::Relaxed);
                }
            }
        };
        Obj(prev, std::marker::PhantomData)
    }
    /// Replace a local `REF` cell's value, releasing the previous one if present.
    #[inline(always)]
    pub fn set_local_ref(self, value: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        unsafe {
            let p = cell_val(self.0);
            let old = *p;
            *p = value.into_raw();
            if !old.is_null() { dec(old); }
        }
    }
    /// Replace a full local `REF` cell's value, returning the previous reference.
    #[inline(always)]
    pub fn swap_local_ref(self, value: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        let previous = unsafe { std::mem::replace(&mut *cell_val(self.0), value.into_raw()) };
        assert!(!previous.is_null(), "an empty reference");
        Obj(previous, std::marker::PhantomData)
    }
    /// Move the value out of a local `REF` cell, leaving it empty until [`Ref::restore_local_ref`].
    #[inline(always)]
    pub fn take_local_ref(self) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        let previous = unsafe { std::mem::replace(&mut *cell_val(self.0), ptr::null_mut()) };
        assert!(!previous.is_null(), "an empty reference");
        Obj(previous, std::marker::PhantomData)
    }
    /// Put `value` back into a local `REF` cell emptied by [`Ref::take_local_ref`].
    #[inline(always)]
    pub fn restore_local_ref(self, value: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a local reference cell");
        unsafe { *cell_val(self.0) = value.into_raw(); }
    }
    /// Borrow a local `REF` cell's value while its runtime is borrowed.
    #[inline(always)]
    pub fn local_ref_borrow(self) -> Ref<'a> {
        assert!(matches!(self.object_kind(), ObjKind::Ref) && !self.is_shared_cell(), "a shared reference requires an owning read");
        Ref(unsafe { *cell_val(self.0) }, std::marker::PhantomData)
    }
    /// The address currently stored in a local `REF` or `THUNK` cell's value slot (`0` when empty).
    #[inline(always)]
    pub fn cell_value_addr(self) -> usize {
        assert!(matches!(self.object_kind(), ObjKind::Ref | ObjKind::Thunk), "a cell");
        unsafe { *cell_val(self.0) as usize }
    }
    /// Read a boxed scalar word stored in a cooperative sync `REF` cell (mutex/condvar state).
    #[inline(always)]
    pub fn read_scalar_cell(self) -> usize {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a sync cell");
        unbx(unsafe { *cell_val(self.0) })
    }
    /// Write a boxed scalar word into a cooperative sync `REF` cell (mutex/condvar state).
    #[inline(always)]
    pub fn write_scalar_cell(self, value: usize) {
        assert!(matches!(self.object_kind(), ObjKind::Ref), "a sync cell");
        unsafe { *cell_val(self.0) = bx(value); }
    }
    /// Read a thunk's evaluated value, owned, if it has already been forced.
    #[inline(always)]
    pub fn thunk_value_owned(self) -> Option<Obj> {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        let v = unsafe { thunk_value(self.0) };
        (!v.is_null()).then(|| { inc(v); Obj(v, std::marker::PhantomData) })
    }
    /// Take the closure out of an unforced local thunk, leaving its closure slot as `Unit`.
    #[inline(always)]
    pub fn thunk_take_local_closure(self) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Thunk) && !self.is_shared_cell(), "a local thunk");
        let f = unsafe { std::mem::replace(&mut *cell_fun(self.0), bx(0)) };
        Obj(f, std::marker::PhantomData)
    }
    /// Store an evaluated local thunk's value and return an owned reference to it.
    #[inline(always)]
    pub fn thunk_set_local_value(self, value: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Thunk) && !self.is_shared_cell(), "a local thunk");
        let copy = value.clone();
        unsafe { *cell_val(self.0) = value.into_raw(); }
        copy
    }
    /// Atomically claim a shared thunk's closure for evaluation; `None` while another thread is evaluating it.
    pub fn thunk_take_shared_closure(self) -> Option<Obj> {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        let f = unsafe { AtomicPtr::from_ptr(cell_fun(self.0)).swap(ptr::null_mut(), Ordering::Acquire) };
        (!f.is_null()).then(|| Obj(f, std::marker::PhantomData))
    }
    /// Restore a shared thunk's closure after an evaluation trap.
    pub fn thunk_restore_shared_closure(self, fun: Obj) {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        unsafe { AtomicPtr::from_ptr(cell_fun(self.0)).store(fun.into_raw(), Ordering::Release); }
    }
    /// Publish a shared thunk's evaluated value and return an owned reference to it.
    pub fn thunk_publish_shared_value(self, value: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Thunk), "a thunk");
        let v = value.into_raw();
        mark_mt(v);
        inc(v);
        unsafe { published_cell_value(self.0).store(v, Ordering::Release); }
        Obj(v, std::marker::PhantomData)
    }
    /// The task a promise resolves, owned, when it has one.
    pub fn promise_task(self) -> Option<Obj> {
        assert!(matches!(self.object_kind(), ObjKind::Promise), "a promise");
        // SAFETY: a promise's task slot.
        let t = unsafe { *cell_val(self.0) };
        (!t.is_null()).then(|| { inc(t); Obj(t, std::marker::PhantomData) })
    }
    /// The task a promise resolves, borrowed for as long as the promise lives.
    #[inline(always)]
    pub fn promise_task_ref(self) -> Ref<'a> {
        assert!(matches!(self.object_kind(), ObjKind::Promise), "a promise");
        Ref(unsafe { *cell_val(self.0) }, std::marker::PhantomData)
    }
    /// A task's owning runtime id (`ESCAPED_CONTEXT` if persistent/escaped).
    #[inline(always)]
    pub fn task_owner(self) -> usize {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        unsafe { task_context(self.0).map_or(ESCAPED_CONTEXT, |c| c.load(Ordering::Relaxed) >> 2) }
    }
    /// A task's state.
    pub fn task_state(self) -> TaskState {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        // SAFETY: a task's result slot and flags, read atomically.
        unsafe {
            let result = task_result(self.0);
            let completed = !result.is_null();
            let converted = completed && (is_scalar(result) || task_context(self.0).is_none_or(|c| c.load(Ordering::Acquire) & CONVERTED_TASK_RESULT != 0));
            let stable = completed && (is_scalar(result) || task_context(self.0).is_some_and(|c| c.load(Ordering::Acquire) & STABLE_TASK_RESULT != 0));
            let owner = task_context(self.0).map_or(ESCAPED_CONTEXT, |c| c.load(Ordering::Relaxed) >> 2);
            TaskState { completed, converted, stable, owner }
        }
    }
    /// A completed task's result, owned.
    pub fn task_result_owned(self) -> Option<Obj> {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        // SAFETY: a task's result slot, read atomically; a completed task keeps its result until it is converted.
        let r = unsafe { task_result(self.0) };
        (!r.is_null()).then(|| { inc(r); Obj(r, std::marker::PhantomData) })
    }
    /// Whether this task's action slot holds a scalar (including `Unit` or a failure marker).
    #[inline(always)]
    pub fn task_action_scalar(self) -> Option<usize> {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let a = unsafe { AtomicPtr::from_ptr(cell_fun(self.0)).load(Ordering::Acquire) };
        is_scalar(a).then(|| unbx(a))
    }
    /// An owned handle to this task's current action object.
    pub fn task_action_owned(self) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let a = unsafe { AtomicPtr::from_ptr(cell_fun(self.0)).load(Ordering::Acquire) };
        inc(a);
        Obj(a, std::marker::PhantomData)
    }
    /// Atomically replace this task's action with `action`, returning the previous one.
    pub fn task_replace_action(self, action: Obj) -> Obj {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let prev = unsafe { AtomicPtr::from_ptr(cell_fun(self.0)).swap(action.into_raw(), Ordering::AcqRel) };
        Obj(prev, std::marker::PhantomData)
    }
    /// Publish a scheduled task's result; return whether a foreign scheduler must be woken.
    pub fn task_publish(self, value: Obj) -> bool {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let previous = unsafe { AtomicPtr::from_ptr(cell_val(self.0)).swap(value.into_raw(), Ordering::AcqRel) };
        assert!(previous.is_null() || previous == OBSERVED_PENDING_TASK, "a task resolves once");
        previous == OBSERVED_PENDING_TASK
    }
    /// Publish a local result only if nobody has observed the pending task.
    pub fn task_try_publish_local(self, value: Obj) -> TaskLocalPublish {
        assert!(matches!(self.object_kind(), ObjKind::Task), "a task");
        let v = value.into_raw();
        let res = unsafe { AtomicPtr::from_ptr(cell_val(self.0)).compare_exchange(ptr::null_mut(), v, Ordering::Release, Ordering::Acquire) };
        match res {
            Ok(_) => TaskLocalPublish::Published,
            Err(current) if current == OBSERVED_PENDING_TASK => TaskLocalPublish::Observed(Obj(v, std::marker::PhantomData)),
            Err(_) => { dec(v); TaskLocalPublish::AlreadyResolved }
        }
    }
    /// Resolve a promise's result once; return whether a foreign scheduler must be woken, or `None` if resolved.
    pub fn task_try_publish(self, value: Obj) -> Option<bool> {
        assert!(self.heap_tag() == Some(TASK), "a task");
        let v = value.into_raw();
        let published = unsafe {
            let slot = AtomicPtr::from_ptr(cell_val(self.0));
            loop {
                let previous = slot.load(Ordering::Acquire);
                if !previous.is_null() && previous != OBSERVED_PENDING_TASK { break None; }
                if slot.compare_exchange(previous, v, Ordering::AcqRel, Ordering::Acquire).is_ok() {
                    break Some(previous == OBSERVED_PENDING_TASK);
                }
            }
        };
        if published.is_none() { dec(v); }
        published
    }
    /// Mark a local task's result as converted to a lasting host value.
    pub fn task_mark_result_converted(self) {
        assert!(self.heap_tag() == Some(TASK), "a task");
        unsafe { task_context(self.0).expect("a local task has a context").fetch_or(CONVERTED_TASK_RESULT, Ordering::Release); }
    }
    /// Mark a pending task as observed by a foreign runtime.
    pub fn task_observe(self) {
        assert!(self.heap_tag() == Some(TASK), "a task");
        unsafe {
            let _ = AtomicPtr::from_ptr(cell_val(self.0)).compare_exchange(ptr::null_mut(), OBSERVED_PENDING_TASK, Ordering::AcqRel, Ordering::Acquire);
        }
    }
    /// Whether this pending task has been observed by a foreign runtime.
    pub fn task_has_foreign_observer(self) -> bool {
        assert!(self.heap_tag() == Some(TASK), "a task");
        unsafe { AtomicPtr::from_ptr(cell_val(self.0)).load(Ordering::Acquire) == OBSERVED_PENDING_TASK }
    }
    /// Replace the result of the completed, unconverted task of runtime `owner` (its only writer) with its conversion
    /// `value`, stable or not: the result is lent only as owned copies ([`Ref::task_result_owned`]).
    pub fn convert_task_result(self, owner: usize, value: Obj, stable: bool) {
        assert!(self.heap_tag() == Some(TASK), "a task");
        assert_eq!(self.task_owner(), owner, "a task result is converted on its owning runtime");
        assert!(!self.task_state().converted, "a task result is converted once");
        let v = value.into_raw();
        unsafe {
            let slot = AtomicPtr::from_ptr(cell_val(self.0));
            let old = slot.load(Ordering::Acquire);
            assert!(!old.is_null() && old != OBSERVED_PENDING_TASK, "a completed task has a result");
            assert!(slot.compare_exchange(old, v, Ordering::AcqRel, Ordering::Acquire).is_ok(), "an unpublished task has one writer");
            let flags = CONVERTED_TASK_RESULT | if stable { STABLE_TASK_RESULT } else { 0 };
            task_context(self.0).unwrap().fetch_or(flags, Ordering::Release);
            dec(old);
        }
    }
}

/// A new compound object of another's shape (a constructor's tag, size and scalars, an array's size, a closure's
/// function and arity) whose object fields are set one by one ([`Shell::set`]), each a scalar until then: the shell can
/// be shared while it is filled (a cycle through a mutable cell refers to it), and setting a field never releases an
/// object another holder may be reading.
pub struct Shell(Obj);

impl Shell {
    /// A shell of `r`'s shape, a constructor with object fields, an array or a closure.
    #[inline]
    pub fn of(r: Ref<'_>) -> Shell {
        let o = r.0;
        // SAFETY: a fresh object of `o`'s kind and size, its object fields scalars.
        let copy = unsafe {
            match r.heap_tag() {
                Some(t) if t <= MAX_CTOR_TAG => {
                    let size = (*o).cs_sz as usize;
                    let n = ctor_num_objs(o);
                    let scalar_off = layout::HEADER as usize + n * 8;
                    let scalar_sz = size - scalar_off;
                    let copy = alloc_ctor(t, n, scalar_sz);
                    for i in 0..n { ctor_set(copy, i, bx(0)); }
                    if scalar_sz > 0 {
                        ptr::copy_nonoverlapping(o.cast::<u8>().add(scalar_off), copy.cast::<u8>().add(scalar_off), scalar_sz);
                    }
                    copy
                }
                Some(ARRAY) => {
                    let n = array_size(o);
                    let copy = alloc_array(n, n);
                    for i in 0..n { *array_data(copy).add(i) = bx(0); }
                    copy
                }
                Some(CLOSURE) => {
                    let copy = alloc_closure(closure_fun(o), closure_arity(o) as u16, closure_fixed(o) as u16);
                    for i in 0..closure_fixed(o) { *closure_args(copy).add(i) = bx(0); }
                    copy
                }
                _ => misuse(&format!("a shell of {:?}", r.object_kind()), o),
            }
        };
        Shell(Obj(copy, std::marker::PhantomData))
    }
    /// A reference to the shell, for holders that refer to it while it is filled.
    #[inline(always)]
    pub fn object(&self) -> Obj {
        self.0.clone()
    }
    /// Set object field `i` (a constructor's, an array element, a closure's argument), a scalar until now, to `v`.
    #[inline(always)]
    pub fn set(&mut self, i: usize, v: Obj) {
        let o = self.0.0;
        // SAFETY: field `i` of the shell, within its size, a scalar so far: no object is released.
        unsafe {
            let t = tag(o);
            let slot = if t <= MAX_CTOR_TAG {
                assert!(i < ctor_num_objs(o));
                ctor_objs(o).add(i)
            } else if t == ARRAY {
                assert!(i < array_size(o));
                array_data(o).add(i)
            } else {
                assert!(i < closure_fixed(o));
                closure_args(o).add(i)
            };
            assert!(is_scalar(*slot), "a shell's field is set once");
            *slot = v.into_raw();
        }
    }
    /// The filled object.
    #[inline(always)]
    pub fn finish(self) -> Obj {
        self.0
    }
}

/// References kept until the holder is dropped: what it holds stays alive as long as it, and so does what that holds
/// through immutable edges (a held object has an owner besides the holder, so no code updates it in place), so both
/// are borrowed for the holder's lifetime. Each object is held once ([`Holder::hold`]).
#[derive(Default)]
pub struct Holder {
    held: std::cell::RefCell<rustc_hash::FxHashMap<usize, Obj>>,
}

impl Holder {
    /// `o`, held from now on (once, however often it is given).
    pub fn hold<'s>(&'s self, o: Ref<'_>) -> Ref<'s> {
        if !o.is_scalar() {
            self.held.borrow_mut().entry(o.0 as usize).or_insert_with(|| o.to_owned());
        }
        Ref(o.0, std::marker::PhantomData)
    }
    /// `o`, which the holder takes over (or drops, when it holds the object already).
    pub fn keep<'s>(&'s self, o: Obj) -> Ref<'s> {
        let r = o.0;
        if !is_scalar(r) {
            self.held.borrow_mut().entry(r as usize).or_insert(o);
        }
        Ref(r, std::marker::PhantomData)
    }
    /// Whether the holder holds `o`.
    pub fn holds(&self, o: Ref<'_>) -> bool {
        self.held.borrow().contains_key(&(o.0 as usize))
    }
    /// The held object at address `addr`, if the holder holds it.
    pub fn get(&self, addr: usize) -> Option<Ref<'_>> {
        self.held.borrow().get(&addr).map(|o| Ref(o.0, std::marker::PhantomData))
    }
    /// Release all held objects into an iterator (for deferred drop outside finalizers).
    pub fn drain_objects(&mut self) -> impl Iterator<Item = Obj> + '_ {
        self.held.get_mut().drain().map(|(_, o)| o)
    }
}

impl Obj {
    /// A new mutable cell (`ST.Ref`) of value `value`.
    pub fn new_cell(value: Obj) -> Obj {
        // SAFETY: a fresh cell, which takes the value over.
        Obj(unsafe { alloc_cell(REF, value.into_raw(), bx(0)) }, std::marker::PhantomData)
    }
}

impl Ref<'_> {
    /// Set the unshared cell's value to `value` (`ST.Ref.set`); what it held was lent only as owned copies.
    pub fn set_cell(self, value: Obj) {
        assert!(self.heap_tag() == Some(REF) && self.ref_count() > 0, "an unshared cell");
        // SAFETY: an unshared cell's value slot, written on its thread.
        unsafe {
            let old = std::mem::replace(&mut *cell_val(self.0), value.into_raw());
            if !old.is_null() { dec(old); }
        }
    }
    /// A cell's context (`set_cell_context`).
    pub fn cell_context(self) -> usize {
        assert!(matches!(self.heap_tag(), Some(REF | THUNK | PROMISE | TASK)), "a cell");
        // SAFETY: a cell's context word.
        unsafe { cell_context(self.0) }
    }
    /// Set a cell's context to `context`.
    pub fn set_cell_context(self, context: usize) {
        assert!(matches!(self.heap_tag(), Some(REF | THUNK)), "a cell");
        // SAFETY: a cell's context word, written on its thread.
        unsafe { set_cell_context(self.0, context) };
    }
}

/// The types whose values include any external object: a host's handles stand for them ([`ExternalEntry::object_as`]).
pub trait Hosted {}
impl Hosted for crate::views::Expr {}
impl Hosted for crate::views::Level {}

impl ExternalEntry {
    /// The entry's object as a `T`, which it is: an external object.
    #[inline(always)]
    pub fn object_as<T: Hosted>(&self) -> Ref<'_, T> {
        Ref(self.ptr(), std::marker::PhantomData)
    }
}
