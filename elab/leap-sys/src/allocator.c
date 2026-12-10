#define _GNU_SOURCE
#include <fcntl.h>
#include <link.h>
#include <mimalloc.h>
#include <pthread.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <unistd.h>

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif

extern void _mi_theap_default_set(mi_theap_t* theap);
extern void* _mi_page_map;

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

uintptr_t leap_allocator_page_map_base(void) {
    return (uintptr_t)_mi_page_map;
}

// The heap this process's threads allocate from once it left its first heap (`leap_allocator_fresh_heap`,
// `leap_allocator_after_fork`).
static mi_heap_t* fresh = NULL;
static mi_theap_t* shared_theap = NULL;
// The heap a zygote made for the children it forks (`leap_allocator_prepare_child_heap`).
static mi_heap_t* prepared = NULL;

// The prepared heap's arena, as addresses: none when the zygote prepared no heap in an arena of its own.
static uintptr_t prepared_start = 0;
static uintptr_t prepared_end = 0;

// Snapshot of mimalloc arena VMAs present in the zygote before lanes fork (excluding `prepared`),
// so forked lanes skip `mi_free` on inherited zygote/base blocks instead of CoW-faulting them.
#define BASE_MI_MAX 4096
static uintptr_t base_mi_lo[BASE_MI_MAX];
static uintptr_t base_mi_hi[BASE_MI_MAX];
static size_t base_mi_count = 0;

// Self-contained `MADV_DONTFORK` zygote-private allocator: entire 4 GiB mapping (including its own
// `PrivState` metadata, lock, slab headers, and freelists) carries `MADV_DONTFORK` so forked lanes
// never map a single byte of it and `priv_alloc`/`priv_free` touch zero mimalloc or shared pages.
#define PRIV_SLAB_BYTES   65536ULL
#define PRIV_SLAB_MASK    (PRIV_SLAB_BYTES - 1ULL)
#define PRIV_NUM_SMALL    11  // 16, 32, 64, 128, 256, 512, 1024, 2048, 4096, 8192, 16384
#define PRIV_NUM_LARGE    17  // 2^0 .. 2^16 slabs (64 KiB .. 4 GiB)
#define PRIV_LARGE_CLASS  0xFFFFFFFFu

typedef struct {
    uint32_t class_idx;
    uint32_t bucket;
} PrivSlabHdr;

typedef struct {
    pthread_mutex_t lock;
    uintptr_t cursor;
    void* small_free[PRIV_NUM_SMALL];
    void* large_free[PRIV_NUM_LARGE];
    uintptr_t pub_cursor;
    uintptr_t pub_committed;
    uintptr_t pub_sealed;
    uintptr_t pub_epoch_start;
    uintptr_t pub_collapsed;
    uint64_t publish_epoch;
} PrivState;

static uintptr_t priv_base = 0;
static uintptr_t priv_end = 0;

// Page-aligned append-only publish arena for post-freeze zygote data that future lanes will read.
// Pages below `pub_sealed` have been inherited by live lanes and are never written again;
// `seal_publish_for_fork()` advances `pub_cursor` to a 4 KiB page boundary and reverts any unused
// tail back to `PROT_NONE` before `fork()` so subsequent publishes allocate only on fresh pages.
// Mutable cursors live inside `PrivState` (`MADV_DONTFORK`) so zygote publishes never write `.bss`.
#ifndef MADV_COLLAPSE
#define MADV_COLLAPSE 25
#endif

static uintptr_t pub_base = 0;
static uintptr_t pub_end = 0;

// Thread-local allocation routing mode inside a frozen zygote:
//   0 = mimalloc (default before freeze and in all lanes)
//   1 = `priv_arena` (`MADV_DONTFORK` zygote-private)
//   2 = `pub_arena` (append-only page-aligned publish arena)
// Previous mode is saved in each Rust `ZygoteHeapGuard(u8)` on the call stack (unlimited nesting depth).
static _Thread_local uint8_t tls_mode = 0;

// A heap whose pages come from an arena of its own (`*arena`; none when no arena could be reserved): nothing allocated
// from it lands in a page or an arena that existed before.
static mi_heap_t* heap_in_own_arena(mi_arena_id_t* arena, const size_t* sizes, size_t nsizes) {
    for (size_t i = 0; i < nsizes; i++) {
        if (mi_reserve_os_memory_ex(sizes[i], false, false, true, arena) == 0) {
            mi_heap_t* h = mi_heap_new_in_arena(*arena);
            if (h != NULL) return h;
        }
    }
    *arena = 0;
    return mi_heap_new();
}

static void allocate_from(mi_heap_t* h) {
    mi_theap_t* t = mi_heap_theap(h);
    if (t != NULL) {
        fresh = h;
        shared_theap = t;
        _mi_theap_default_set(t);
    }
}

// The calling thread allocates from a heap of its own from here on, in an arena of its own, so that memory the process
// shares with another (the zygote's base with its lanes) is not written by allocation. Blocks allocated before stay
// valid, and freeing one writes its page as any free does.
void leap_allocator_fresh_heap(void) {
    static const size_t sizes[] = {
        8ULL * 1024 * 1024 * 1024,
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    mi_arena_id_t arena = 0;
    mi_heap_t* h = heap_in_own_arena(&arena, sizes, sizeof(sizes) / sizeof(sizes[0]));
    if (h != NULL) {
        allocate_from(h);
    }
}

// In a zygote, on the thread that forks, before its first fork: the heap its children allocate from, made here once
// with the tables mimalloc keeps per heap and arena (megabytes of them, zeroed on the heap's first allocation), which
// a child then inherits instead of making its own in memory it shares. The zygote never allocates from it again: each
// child has the arena's pages to itself.
void leap_allocator_prepare_child_heap(void) {
    static const size_t sizes[] = {
        8ULL * 1024 * 1024 * 1024,
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    // Disable full-page abandonment on `prepared`'s theap (`theap->allow_page_abandon = false`)
    // so lanes retain full pages in their thread-local `MI_BIN_FULL` queue instead of writing
    // `prepared`'s pre-fork `arena_pages->pages_abandoned` bitmap.
    long prev_retain = mi_option_get(mi_option_page_full_retain);
    mi_option_set(mi_option_page_full_retain, -1);
    mi_arena_id_t arena = 0;
    mi_heap_t* h = heap_in_own_arena(&arena, sizes, sizeof(sizes) / sizeof(sizes[0]));
    if (h != NULL && mi_heap_malloc(h, 64) != NULL) {
        prepared = h;
        if (arena != 0) {
            size_t size = 0;
            void* start = mi_arena_area(arena, &size);
            prepared_start = (uintptr_t)start;
            prepared_end = (uintptr_t)start + size;
        }
    }
    mi_option_set(mi_option_page_full_retain, prev_retain);
}

// In a zygote, after `leap_allocator_fresh_heap`: reserve a 64 KiB-aligned `MADV_DONTFORK` region
// for the self-contained zygote-private allocator (metadata + slabs + large blocks all inside).
void leap_allocator_prepare_private_heap(void) {
    static const size_t sizes[] = {
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        size_t req = sizes[i] + PRIV_SLAB_BYTES;
        void* raw = mmap(NULL, req, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (raw == MAP_FAILED) continue;
        uintptr_t rlo = (uintptr_t)raw;
        uintptr_t lo = (rlo + PRIV_SLAB_MASK) & ~PRIV_SLAB_MASK;
        uintptr_t hi = lo + sizes[i];
        if (lo > rlo) {
            (void)munmap((void*)rlo, lo - rlo);
        }
        if (rlo + req > hi) {
            (void)munmap((void*)hi, (rlo + req) - hi);
        }
        if (madvise((void*)lo, sizes[i], MADV_DONTFORK) != 0) {
            (void)munmap((void*)lo, sizes[i]);
            continue;
        }
        PrivState* st = (PrivState*)lo;
        memset(st, 0, sizeof(*st));
        pthread_mutex_init(&st->lock, NULL);
        st->cursor = lo + PRIV_SLAB_BYTES;
        priv_base = lo;
        priv_end = hi;
        return;
    }
}

void* leap_allocator_priv_alloc(size_t size, size_t align) {
    if (priv_base == 0) {
        fprintf(stderr, "leap: zygote private arena not initialized\n");
        abort();
    }
    if (align > 32768) {
        fprintf(stderr, "leap: zygote private alloc unsupported align %zu (size %zu)\n", align, size);
        abort();
    }
    if (align < 8) align = 8;
    if (size == 0) size = 1;
    size_t req = size > align ? size : align;
    if (req < 16) req = 16;

    PrivState* st = (PrivState*)priv_base;
    pthread_mutex_lock(&st->lock);

    if (req <= 16384) {
        uint32_t c = 0;
        size_t bsize = 16;
        while (bsize < req) {
            bsize <<= 1;
            c++;
        }
        void* p = st->small_free[c];
        if (p != NULL) {
            st->small_free[c] = *(void**)p;
            pthread_mutex_unlock(&st->lock);
            return p;
        }
        if (st->cursor + PRIV_SLAB_BYTES > priv_end) {
            pthread_mutex_unlock(&st->lock);
            fprintf(stderr, "leap: zygote private arena exhausted (small alloc %zu)\n", size);
            abort();
        }
        uintptr_t slab_addr = st->cursor;
        st->cursor += PRIV_SLAB_BYTES;
        PrivSlabHdr* hdr = (PrivSlabHdr*)slab_addr;
        hdr->class_idx = c;
        hdr->bucket = 0;
        size_t first = bsize >= 64 ? bsize : 64;
        void* ret = (void*)(slab_addr + first);
        void* head = NULL;
        for (size_t off = first + bsize; off + bsize <= PRIV_SLAB_BYTES; off += bsize) {
            void* slot = (void*)(slab_addr + off);
            *(void**)slot = head;
            head = slot;
        }
        st->small_free[c] = head;
        pthread_mutex_unlock(&st->lock);
        return ret;
    }

    size_t hdr_off = align > 64 ? align : 64;
    size_t need = hdr_off + size;
    size_t chunks = (need + PRIV_SLAB_MASK) >> 16;
    uint32_t bucket = 0;
    size_t cap_chunks = 1;
    while (cap_chunks < chunks && bucket + 1 < PRIV_NUM_LARGE) {
        cap_chunks <<= 1;
        bucket++;
    }
    if (cap_chunks < chunks) {
        pthread_mutex_unlock(&st->lock);
        fprintf(stderr, "leap: zygote private alloc exceeds maximum block size (%zu)\n", size);
        abort();
    }
    uintptr_t slab_addr = 0;
    if (st->large_free[bucket] != NULL) {
        void* popped = st->large_free[bucket];
        st->large_free[bucket] = *(void**)popped;
        slab_addr = (uintptr_t)popped;
    } else {
        size_t total = cap_chunks << 16;
        if (st->cursor + total > priv_end) {
            pthread_mutex_unlock(&st->lock);
            fprintf(stderr, "leap: zygote private arena exhausted (large alloc %zu)\n", size);
            abort();
        }
        slab_addr = st->cursor;
        st->cursor += total;
    }
    PrivSlabHdr* hdr = (PrivSlabHdr*)slab_addr;
    hdr->class_idx = PRIV_LARGE_CLASS;
    hdr->bucket = bucket;
    pthread_mutex_unlock(&st->lock);
    return (void*)(slab_addr + hdr_off);
}

void* leap_allocator_priv_zalloc(size_t size, size_t align) {
    void* p = leap_allocator_priv_alloc(size, align);
    if (p != NULL && size > 0) {
        memset(p, 0, size);
    }
    return p;
}

void leap_allocator_priv_free(uintptr_t addr) {
    if (priv_base == 0 || addr < priv_base || addr >= priv_end) return;
    uintptr_t slab_addr = addr & ~PRIV_SLAB_MASK;
    PrivSlabHdr* hdr = (PrivSlabHdr*)slab_addr;
    PrivState* st = (PrivState*)priv_base;
    pthread_mutex_lock(&st->lock);
    if (hdr->class_idx < PRIV_NUM_SMALL) {
        uint32_t c = hdr->class_idx;
        *(void**)addr = st->small_free[c];
        st->small_free[c] = (void*)addr;
    } else if (hdr->class_idx == PRIV_LARGE_CLASS && hdr->bucket < PRIV_NUM_LARGE) {
        uint32_t bucket = hdr->bucket;
        size_t total = (1ULL << bucket) << 16;
        if (total > 4096) {
            (void)madvise((void*)(slab_addr + 4096), total - 4096, MADV_DONTNEED);
        }
        *(void**)slab_addr = st->large_free[bucket];
        st->large_free[bucket] = (void*)slab_addr;
    }
    pthread_mutex_unlock(&st->lock);
}

// In a zygote, after `leap_allocator_fresh_heap`: prepare a 2 MiB-aligned append-only publish arena
// for immutable objects installed between forks. Completed 2 MiB chunks are collapsed into huge pages
// before any lane maps them, keeping `fork()` page-table work flat.
void leap_allocator_prepare_publish_arena(void) {
    static const size_t sizes[] = {
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    const uintptr_t align = 2ULL * 1024 * 1024;
    const uintptr_t mask = align - 1ULL;
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        size_t req = sizes[i] + align;
        void* raw = mmap(NULL, req, PROT_NONE, MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (raw == MAP_FAILED) continue;
        uintptr_t rlo = (uintptr_t)raw;
        uintptr_t lo = (rlo + mask) & ~mask;
        uintptr_t hi = lo + sizes[i];
        if (lo > rlo) {
            (void)munmap((void*)rlo, lo - rlo);
        }
        if (rlo + req > hi) {
            (void)munmap((void*)hi, (rlo + req) - hi);
        }
        pub_base = lo;
        pub_end = hi;
        if (priv_base != 0) {
            PrivState* st = (PrivState*)priv_base;
            st->pub_cursor = lo;
            st->pub_committed = lo;
            st->pub_sealed = lo;
            st->pub_epoch_start = lo;
            st->pub_collapsed = lo;
            st->publish_epoch = 0;
        }
        return;
    }
}

void* leap_allocator_pub_alloc(size_t size, size_t align) {
    if (pub_base == 0 || priv_base == 0) {
        fprintf(stderr, "leap: publish arena not initialized\n");
        abort();
    }
    PrivState* st = (PrivState*)priv_base;
    if (align < 8) align = 8;
    if (size == 0) size = 1;
    uintptr_t mask = align - 1;
    uintptr_t p = (st->pub_cursor + mask) & ~mask;
    uintptr_t next = p + size;
    if (next < p || next > pub_end) {
        fprintf(stderr, "leap: zygote publish arena exhausted (used %zu MiB, req %zu)\n",
                (size_t)((st->pub_cursor - pub_base) >> 20), size);
        abort();
    }
    if (next > st->pub_committed) {
        const uintptr_t chunk = 64ULL * 1024;
        uintptr_t target = (next + chunk - 1) & ~(chunk - 1);
        if (target > pub_end) target = pub_end;
        if (mprotect((void*)st->pub_committed, target - st->pub_committed, PROT_READ | PROT_WRITE) != 0) {
            fprintf(stderr, "leap: publish arena mprotect failed\n");
            abort();
        }
        st->pub_committed = target;
    }
    st->pub_cursor = next;
    return (void*)p;
}

void leap_allocator_seal_publish_for_fork(void) {
    if (pub_base == 0 || priv_base == 0) return;
    PrivState* st = (PrivState*)priv_base;
    st->publish_epoch++;
    if (st->pub_cursor == st->pub_sealed) return;
    uintptr_t aligned = (st->pub_cursor + 4095ULL) & ~4095ULL;
    if (aligned > pub_end) aligned = pub_end;
    if (st->pub_committed > aligned) {
        (void)mprotect((void*)aligned, st->pub_committed - aligned, PROT_NONE);
        st->pub_committed = aligned;
    }
    st->pub_cursor = aligned;
    st->pub_sealed = aligned;
    // Only collapse 2 MiB chunks allocated wholly within the current epoch (never mapped by live lanes).
    const uintptr_t huge = 2ULL * 1024 * 1024;
    uintptr_t collapse_from = (st->pub_epoch_start + huge - 1ULL) & ~(huge - 1ULL);
    if (collapse_from < st->pub_collapsed) collapse_from = st->pub_collapsed;
    uintptr_t collapse_to = st->pub_sealed & ~(huge - 1ULL);
    if (collapse_to > collapse_from) {
        if (madvise((void*)collapse_from, collapse_to - collapse_from, MADV_COLLAPSE) == 0) {
            st->pub_collapsed = collapse_to;
        }
    }
    st->pub_epoch_start = st->pub_sealed;
}

uint64_t leap_allocator_publish_epoch(void) {
    if (priv_base == 0) return 0;
    return ((PrivState*)priv_base)->publish_epoch;
}

uintptr_t leap_allocator_pub_base(void) {
    return pub_base;
}

size_t leap_allocator_pub_size(void) {
    return pub_end - pub_base;
}

size_t leap_allocator_pub_used(void) {
    if (priv_base == 0 || pub_base == 0) return 0;
    return ((PrivState*)priv_base)->pub_cursor - pub_base;
}

size_t leap_allocator_priv_used(void) {
    if (priv_base == 0) return 0;
    return ((PrivState*)priv_base)->cursor - priv_base;
}

uintptr_t leap_allocator_pub_sealed(void) {
    if (priv_base == 0) return pub_base;
    return ((PrivState*)priv_base)->pub_sealed;
}

uint8_t leap_allocator_mode(void) {
    return tls_mode;
}

bool leap_allocator_in_publish(void) {
    return tls_mode == 2;
}

uintptr_t leap_allocator_prepared_start(void) {
    return prepared_start;
}

uintptr_t leap_allocator_prepared_end(void) {
    return prepared_end;
}

uintptr_t leap_allocator_private_start(void) {
    return priv_base;
}

uintptr_t leap_allocator_private_end(void) {
    return priv_end;
}

void leap_allocator_set_zygote_default_private(void) {
    tls_mode = (priv_base != 0) ? 1 : 0;
}

void leap_allocator_set_zygote_default_shared(void) {
    tls_mode = 0;
}

uint8_t leap_allocator_swap_private(void) {
    uint8_t prev = tls_mode;
    if (priv_base != 0) {
        tls_mode = 1;
    }
    return prev;
}

uint8_t leap_allocator_swap_shared(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0) {
        tls_mode = 2;
    }
    return prev;
}

void leap_allocator_restore_mode(uint8_t prev) {
    tls_mode = prev;
}

void leap_allocator_before_fork(void) {}
void leap_allocator_after_fork_parent(void) {}

// In a forked child: the calling thread allocates from the heap its parent prepared for it, or from a fresh heap of
// its own when the parent prepared none.
void leap_allocator_after_fork(void) {
    uintptr_t old_priv_base = priv_base;
    uintptr_t old_priv_end = priv_end;
    priv_base = 0;
    priv_end = 0;
    if (old_priv_base != 0 && old_priv_end > old_priv_base) {
        // Reserve the zygote-private `MADV_DONTFORK` VA hole as `PROT_NONE` in every forked lane
        // so no lane mapping can reuse those addresses and any stale pointer faults immediately.
        size_t span = old_priv_end - old_priv_base;
        void* r = mmap((void*)old_priv_base, span, PROT_NONE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0);
        if (r != (void*)old_priv_base) {
            fprintf(stderr, "leap: failed to reserve PROT_NONE guard over old priv_arena [%p..%p) (got %p)\n",
                    (void*)old_priv_base, (void*)old_priv_end, r);
            abort();
        }
    }
    shared_theap = NULL;
    tls_mode = 0;
    if (prepared != NULL) {
        mi_heap_t* h = prepared;
        prepared = NULL;
        // Reclaim the lane's own pages directly on free instead of re-abandoning into the
        // pre-fork `prepared` arena's abandoned bitmap.
        mi_option_set(mi_option_page_full_retain, -1);
        mi_option_set(mi_option_page_reclaim_on_free, 1);
        mi_option_set(mi_option_page_max_reclaim, -1);
        mi_option_set(mi_option_page_cross_thread_max_reclaim, -1);
        allocate_from(h);
        void* p = mi_malloc(64);
        if (p != NULL) mi_free(p);
        void* p2 = mi_malloc(131072);
        if (p2 != NULL) mi_free(p2);
        if (shared_theap != NULL) mi_theap_collect(shared_theap, false);
    } else {
        leap_allocator_fresh_heap();
    }
}

// A thread started after the process left its first heap, before it allocates: in a frozen zygote,
// route background threads to `priv_arena` (`MADV_DONTFORK`) so they never dirty shared pages; in a
// forked lane, join the lane's fresh mimalloc heap.
void leap_allocator_join_fresh_heap(void) {
    if (priv_base != 0) {
        tls_mode = 1;
        return;
    }
    if (fresh != NULL) {
        mi_theap_t* t = mi_heap_theap(fresh);
        if (t != NULL) {
            _mi_theap_default_set(t);
        }
    }
}

void leap_allocator_record_base_mimalloc(void) {
    FILE* f = fopen("/proc/self/maps", "r");
    if (f == NULL) return;
    base_mi_count = 0;
    char line[512];
    while (fgets(line, sizeof(line), f) != NULL) {
        unsigned long lo = 0, hi = 0;
        char perms[8] = {0};
        unsigned long off = 0, inode = 0;
        unsigned int dev_maj = 0, dev_min = 0;
        int n = sscanf(line, "%lx-%lx %7s %lx %x:%x %lu", &lo, &hi, perms, &off, &dev_maj, &dev_min, &inode);
        if (n < 7) continue;
        // `write_watch::before_fork()` may have already flipped base VMAs from `rw-p` to `r--p`.
        if (perms[0] != 'r' || perms[2] == 'x' || perms[3] != 'p') continue;
        // Skip file-backed mappings (inode != 0) and special kernel/stack mappings.
        if (inode != 0) continue;
        if (strstr(line, "[stack") != NULL || strstr(line, "[vvar]") != NULL
            || strstr(line, "[vdso]") != NULL || strstr(line, "[vsyscall]") != NULL) {
            continue;
        }
        if (prepared_end > prepared_start && (uintptr_t)lo >= prepared_start && (uintptr_t)hi <= prepared_end) continue;
        if (base_mi_count > 0 && base_mi_hi[base_mi_count - 1] == (uintptr_t)lo) {
            base_mi_hi[base_mi_count - 1] = (uintptr_t)hi;
        } else {
            if (base_mi_count >= BASE_MI_MAX) {
                fclose(f);
                fprintf(stderr, "leap: base mimalloc VMA table overflow (limit %d)\n", BASE_MI_MAX);
                abort();
            }
            base_mi_lo[base_mi_count] = (uintptr_t)lo;
            base_mi_hi[base_mi_count] = (uintptr_t)hi;
            base_mi_count++;
        }
    }
    fclose(f);
}

bool leap_allocator_is_base_mimalloc(uintptr_t addr) {
    for (size_t i = 0; i < base_mi_count; i++) {
        if (addr >= base_mi_lo[i] && addr < base_mi_hi[i]) return true;
    }
    return false;
}

// Collect freed pages of the calling thread's current fresh heap only.
void leap_allocator_collect_default_heap(bool force) {
    if (priv_base != 0) return;
    if (fresh != NULL) {
        mi_heap_collect(fresh, force);
    } else {
        mi_collect(force);
    }
}

// Raw `getdents64` wrapper so zygote directory scans avoid `libc::opendir`'s internal `malloc`.
long leap_allocator_getdents64(int fd, void* buf, size_t len) {
    return syscall(SYS_getdents64, fd, buf, len);
}

// Current thread ID via raw syscall (zero heap allocations).
int32_t leap_allocator_current_tid(void) {
    return (int32_t)syscall(SYS_gettid);
}

static int sum_pt_tls_cb(struct dl_phdr_info* info, size_t size, void* data) {
    (void)size;
    size_t* total = (size_t*)data;
    for (ElfW(Half) i = 0; i < info->dlpi_phnum; i++) {
        if (info->dlpi_phdr[i].p_type == PT_TLS) {
            size_t align = info->dlpi_phdr[i].p_align;
            if (align < 8) align = 8;
            size_t memsz = (info->dlpi_phdr[i].p_memsz + align - 1) & ~(align - 1);
            *total += memsz;
        }
    }
    return 0;
}

// Total static TLS size across all loaded ELF modules (PT_TLS p_memsz), rounded up to 4 KiB.
size_t leap_allocator_static_tls_bytes(void) {
    size_t total = 0;
    dl_iterate_phdr(sum_pt_tls_cb, &total);
    // Align up to page boundary with room for glibc's static TLS alignment padding.
    return (total + 4095ULL) & ~4095ULL;
}

// Read numeric thread IDs from `/proc/self/task` using a stack buffer (zero heap/mimalloc allocations).
size_t leap_allocator_list_tids(int32_t* out, size_t max) {
    int fd = open("/proc/self/task", O_RDONLY | O_DIRECTORY | O_CLOEXEC);
    if (fd < 0) return 0;
    char buf[4096];
    size_t count = 0;
    for (;;) {
        long n = syscall(SYS_getdents64, fd, buf, sizeof(buf));
        if (n <= 0) break;
        long pos = 0;
        while (pos < n) {
            unsigned short reclen = 0;
            memcpy(&reclen, buf + pos + 16, sizeof(reclen));
            if (reclen == 0) break;
            const char* name = buf + pos + 19;
            if (name[0] >= '0' && name[0] <= '9') {
                int32_t tid = 0;
                bool ok = true;
                for (const char* p = name; *p != '\0'; p++) {
                    if (*p < '0' || *p > '9') { ok = false; break; }
                    tid = tid * 10 + (*p - '0');
                }
                if (ok && count < max) {
                    out[count++] = tid;
                }
            }
            pos += reclen;
        }
    }
    close(fd);
    return count;
}
