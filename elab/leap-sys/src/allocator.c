#define _GNU_SOURCE
#include <errno.h>
#include <fcntl.h>
#include <limits.h>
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
#include <unwind.h>

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif

#ifndef MADV_COLLAPSE
#define MADV_COLLAPSE 25
#endif

extern void leap_ww_retire_range(uintptr_t start, size_t len);
void* leap_allocator_pub_alloc(size_t size, size_t align);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

// Self-contained 64 KiB-chunk slab allocator shared by:
//   - `priv_arena`: zygote-private `MADV_DONTFORK` arena (8 GiB)
//   - `lane_arena`: fresh post-fork arena created in every forked lane (8 GiB)
// All metadata (lock, cursors, freelists, and 1-byte-per-64-KiB chunk tag table) lives inside the
// arena's own header pages so neither the zygote nor any forked lane ever writes to inherited
// mimalloc arenas or `_mi_page_map`.
#define SLAB_CHUNK_BYTES   65536ULL
#define SLAB_CHUNK_MASK    (SLAB_CHUNK_BYTES - 1ULL)
#define SLAB_NUM_SMALL     21
#define SLAB_NUM_LARGE     18  // 2^0 .. 2^17 chunks (64 KiB .. 8 GiB)
#define SLAB_LARGE_TAG     32u
#define SLAB_FREE_ADVISED_TAG 254u
#define SLAB_FREE_TAG      255u
#define SLAB_MAX_CHUNKS    131072u  // 8 GiB / 64 KiB
#define SLAB_STATE_BYTES   (48ULL * SLAB_CHUNK_BYTES)  // 3 MiB virtual (zero-filled on demand)
// Freed chunks a module arena keeps resident before one sweep returns them: a module's threads share the
// build process's address space, so every `MADV_DONTNEED` costs a TLB shootdown on every CPU running one.
#define MODULE_ARENA_SWEEP_BYTES (2ULL << 20)
#define SLAB_OFF_NONE      0xFFFFu

typedef struct {
    uint32_t next_idx;   // 0 = none (allocated chunk idx is always >= 48 > 0)
    uint32_t prev_idx;   // 0 = none
    uint16_t free_div8;  // byte offset >> 3 of head of chunk's freelist, or SLAB_OFF_NONE
    uint16_t bump_div8;  // next uninitialized byte offset >> 3 (0 .. 8192)
    uint16_t live;       // count of live objects in this 64 KiB chunk
    uint8_t  in_avail;   // 1 if linked in st->small_avail[c]
    uint8_t  owner;      // low 4 bits of pub_owner for priv_arena large chunks
} SmallChunkMeta;

typedef struct {
    uintptr_t start;     // 4 KiB-aligned start of dedicated-page publish allocation
    uint32_t page_len;   // multiple of 4096
    uint32_t released;   // 0 = resident, 1 = released via MADV_DONTNEED + PROT_NONE
} PubDedAlloc;

static const size_t SLAB_SMALL_SIZES[SLAB_NUM_SMALL] = {
    16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768,
    1024, 1536, 2048, 3072, 4096, 6144, 8192, 12288, 16384
};

// Direct O(1) size-class lookup for `size <= 256` indexed by `(size + 7) >> 3`.
static const uint8_t SLAB_CLASS_LUT8[33] = {
    0, 0, 0, 1, 2, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6,
    7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8
};
static const uint8_t SLAB_CLASS_LUT16[33] = {
    0, 0, 0, 2, 2, 3, 3, 4, 4, 5, 5, 5, 5, 6, 6, 6, 6,
    7, 7, 7, 7, 7, 7, 7, 7, 8, 8, 8, 8, 8, 8, 8, 8
};

typedef struct {
    uintptr_t start;
    uint32_t size;
    uint32_t retired;
} PubEphAlloc;

typedef struct {
    uintptr_t start;
    size_t len;
    uint64_t retire_epoch;
} PubPendingDed;

typedef struct {
    uintptr_t lo;
    uintptr_t hi;
    uint64_t retire_epoch;
    uint8_t kind; // 0 = simp, 1 = inst, 2 = views
} PubPendingBulk;

typedef struct {
    uint32_t off_div8;  // (ptr - pub_base) >> 3
    uint32_t size;      // requested payload size
    uint16_t owner;     // low 8 bits: owner id (0..15), high 8 bits: kind flags (1=thaw, 2=epoch, 4=clone, 8=pages)
    uint16_t epoch;     // publish_epoch & 0xFFFF
} CensusAlloc;

typedef struct {
    uintptr_t start;
    uintptr_t end;
} CensusRelRange;

#define LEAP_MAX_APPEND_REGIONS 128u

typedef struct {
    uintptr_t start;
    uintptr_t sealed_end;
    uintptr_t end;
} AppendRegion;

typedef struct {
    pthread_mutex_t lock;
    uint8_t multi_threaded;
    uintptr_t cursor;
    uint32_t small_avail[SLAB_NUM_SMALL];
    uint32_t large_free_idx[SLAB_NUM_LARGE];
    // Small bounded warm cache for transient 64 KiB / 128 KiB buffers and empty small slabs
    // (<= 512 KiB max resident per arena), avoiding repeated MADV_DONTNEED + minor page faults.
    uint32_t warm_64k[4];
    uint32_t warm_64k_n;
    uint32_t warm_128k[2];
    uint32_t warm_128k_n;
    // Unadvised freed bytes sitting on `large_free_idx[0..6]` when per-free `MADV_DONTNEED` is skipped.
    size_t unadvised_free_bytes;
    // Publish-arena cursors (used only on `priv_base` so zygote publishes never dirty `.bss`).
    // Six contiguous sub-regions inside the single 32 GiB `pub_arena` reservation:
    //   1. Dense `[pub_base, pub_ded_base)`: 2 MiB huge pages, monotonic append-only immortal data.
    //   2. Dedicated `[pub_ded_base, pub_eph_base)`: 4 KiB pages, dedicated >= 4 KiB retired generations.
    //   3. Ephemeral `[pub_eph_base, pub_simp_base)`: 4 KiB pages (`MADV_NOHUGEPAGE`), per-page live-counted replaceable data.
    //   4. Simp `[pub_simp_base, pub_inst_base)`: 2 MiB THP, bulk-reclaimed on `finish_async_restage_simp`.
    //   5. Inst `[pub_inst_base, pub_views_base)`: 2 MiB THP, bulk-reclaimed on `finish_async_restage_inst`.
    //   6. Views `[pub_views_base, pub_end)`: 2 MiB THP, bulk-reclaimed on `Views::project_views` reset.
    uintptr_t pub_cursor;
    uintptr_t pub_committed;
    uintptr_t pub_sealed;
    uintptr_t pub_collapsed;
    uintptr_t pub_ded_cursor;
    uintptr_t pub_ded_committed;
    uintptr_t pub_ded_sealed;
    uintptr_t pub_eph_cursor;
    uintptr_t pub_eph_committed;
    uintptr_t pub_eph_sealed;
    uintptr_t pub_simp_cursor;
    uintptr_t pub_simp_committed;
    uintptr_t pub_simp_sealed;
    uintptr_t pub_simp_collapsed;
    uintptr_t pub_simp_pinned_to;
    uintptr_t pub_simp_released_to;
    uintptr_t pub_simp_queued_to;
    uintptr_t pub_inst_cursor;
    uintptr_t pub_inst_committed;
    uintptr_t pub_inst_sealed;
    uintptr_t pub_inst_collapsed;
    uintptr_t pub_inst_pinned_to;
    uintptr_t pub_inst_released_to;
    uintptr_t pub_inst_queued_to;
    uintptr_t pub_views_cursor;
    uintptr_t pub_views_committed;
    uintptr_t pub_views_sealed;
    uintptr_t pub_views_collapsed;
    uintptr_t pub_views_pinned_to;
    uintptr_t pub_views_released_to;
    uintptr_t pub_views_queued_to;
    uint64_t publish_epoch;
    uint8_t debug_ret_prot_none;
    size_t pub_payload_bytes;
    size_t pub_seal_slack_bytes;
    size_t pub_released_bytes;
    size_t pub_ded_released_bytes;
    size_t pub_eph_released_bytes;
    size_t pub_eph_live_bytes;
    size_t pub_simp_released_bytes;
    size_t pub_inst_released_bytes;
    size_t pub_views_released_bytes;
    size_t pub_bulk_pins;
    size_t pub_retired_generations;
    size_t pub_retired_bytes;
    // Dedicated-page publish allocations (sorted by `start`), MADV_DONTFORK.
    PubDedAlloc* ded_allocs;
    size_t ded_count;
    size_t ded_cap;
    // Ephemeral publish allocations + per-4KiB-page live counts (sorted by `start`), MADV_DONTFORK.
    PubEphAlloc* eph_allocs;
    size_t eph_count;
    size_t eph_cap;
    uint16_t* eph_page_live;
    uint8_t* eph_page_released;
    uint64_t* eph_page_retire_epoch;
    size_t eph_page_cap;
    size_t eph_pending_from_pg;
    size_t eph_prot_none_pg;
    // Deferred epoch-gated reclamation queues for shared-address-space mode (M2a).
    PubPendingDed* pending_ded;
    size_t pending_ded_count;
    size_t pending_ded_cap;
    PubPendingBulk pending_bulk[64];
    size_t pending_bulk_count;
    size_t pending_reclaim_bytes;
    uintptr_t stack_lo;
    uintptr_t stack_hi;
    // Diagnostic zygote byte census (`LEAP_PUB_CENSUS`), allocated MADV_DONTFORK only when enabled.
    uint16_t pub_owner;
    uint8_t census_enabled;
    uint8_t census_overflow;
    CensusAlloc* census_log;
    size_t census_count;
    size_t census_cap;
    CensusRelRange* census_rel;
    size_t census_rel_count;
    size_t census_rel_cap;
    // Diagnostic allocation-site sampling (`LEAP_PUB_SAMPLE=<bytes>`):
    //   sample_mode 0 = all pub_arena, 1 = pub_dense only (`LEAP_PUB_SAMPLE_DENSE=1`),
    //   2 = priv_arena large allocations (`LEAP_PUB_SAMPLE_PRIV_LARGE=1`).
    size_t sample_every;
    size_t sample_acc;
    uint8_t sample_mode;
    // Contiguous page-sealed append-only mappings (`MapVec` / `Slab` zygote layers), MADV_DONTFORK.
    AppendRegion append_regions[LEAP_MAX_APPEND_REGIONS];
    size_t append_region_count;
    uint8_t chunk_tag[SLAB_MAX_CHUNKS];
    SmallChunkMeta chunk_meta[SLAB_MAX_CHUNKS];
} SlabState;

_Static_assert(sizeof(SlabState) <= SLAB_STATE_BYTES, "SlabState exceeds SLAB_STATE_BYTES");

static uintptr_t priv_base = 0;
static uintptr_t priv_end = 0;
static uintptr_t lane_base = 0;
static uintptr_t lane_end = 0;
static uintptr_t pub_base = 0;
static uintptr_t pub_ded_base = 0;
static uintptr_t pub_eph_base = 0;
static uintptr_t pub_simp_base = 0;
static uintptr_t pub_inst_base = 0;
static uintptr_t pub_views_base = 0;
static uintptr_t pub_end = 0;
// Forward-compatibility epoch-lease gate for shared-address-space readers (M2a):
// Under forks (`pub_shared_addr_space == 0`), parent-only release is always safe because forked
// lanes keep their own CoW page-table mappings until exit. Under M2a (`pub_shared_addr_space == 1`),
// release waits until `retire_epoch < pub_oldest_reader_epoch`.
static bool pub_pages_held = false;
static uint8_t pub_shared_addr_space = 0;
static uint64_t pub_oldest_reader_epoch = UINT64_MAX;

static inline uint64_t pub_load_oldest_reader_epoch(void) {
    return __atomic_load_n(&pub_oldest_reader_epoch, __ATOMIC_ACQUIRE);
}

static inline bool pub_can_release_epoch(uint64_t retire_epoch) {
    return !pub_shared_addr_space || retire_epoch < pub_load_oldest_reader_epoch();
}

// Thread-local allocation routing mode inside a frozen zygote:
//   0 = mimalloc (default before freeze)
//   1 = `priv_arena` (`MADV_DONTFORK` zygote-private)
//   2 = `pub_dense` (2 MiB THP append-only immortal publish arena)
//   3 = `pub_ded` (>= 4 KiB dedicated pages; < 4 KiB routes to `pub_eph`)
//   4 = `pub_eph` (4 KiB per-page live-counted ephemeral publish arena)
//   5 = `pub_simp` (4 KiB bulk-reclaimable `simp_data` publish arena)
//   6 = `pub_inst` (4 KiB bulk-reclaimable `inst_trie` publish arena)
//   7 = `pub_views` (4 KiB bulk-reclaimable `Views::project_views` publish arena)
// Previous mode is saved in each Rust `ZygoteHeapGuard(u8)` on the call stack (unlimited nesting).
static _Thread_local uint8_t tls_mode = 0;

// A module thread's arena, in a build process that builds modules on threads: everything the thread allocates comes
// from it, and it is unmapped whole at the module's end. Zero on every other thread. A module thread frees only into
// its own arena: a pointer of the base or the publish arena is not its to free, and one of another module's arena it
// leaves to that arena's unmapping.
static _Thread_local uintptr_t tls_arena_base = 0;
static _Thread_local uintptr_t tls_arena_end = 0;
static _Thread_local uintptr_t tls_last_arena_base = 0;
static _Thread_local uintptr_t tls_last_arena_end = 0;

// Dedicated process-shared slab arena for tables and `dlopen` shared across publisher and module threads,
// kept strictly separate from the publisher-private `priv_arena`.
static uintptr_t proc_base = 0;
static uintptr_t proc_end = 0;
static pthread_mutex_t proc_init_lock = PTHREAD_MUTEX_INITIALIZER;
static _Thread_local uint32_t tls_proc_heap_depth = 0;

static inline void slab_unlink_avail(SlabState* st, uint32_t c, uint32_t idx) {
    SmallChunkMeta* m = &st->chunk_meta[idx];
    if (!m->in_avail) return;
    uint32_t prev = m->prev_idx;
    uint32_t next = m->next_idx;
    if (prev != 0) st->chunk_meta[prev].next_idx = next;
    else st->small_avail[c] = next;
    if (next != 0) st->chunk_meta[next].prev_idx = prev;
    m->prev_idx = 0;
    m->next_idx = 0;
    m->in_avail = 0;
}

static inline void slab_link_avail(SlabState* st, uint32_t c, uint32_t idx) {
    SmallChunkMeta* m = &st->chunk_meta[idx];
    if (m->in_avail) return;
    uint32_t head = st->small_avail[c];
    m->prev_idx = 0;
    m->next_idx = head;
    if (head != 0) st->chunk_meta[head].prev_idx = idx;
    st->small_avail[c] = idx;
    m->in_avail = 1;
}

static bool slab_arena_init(const size_t* sizes, size_t nsizes, bool dontfork,
                            uintptr_t* out_base, uintptr_t* out_end) {
    for (size_t i = 0; i < nsizes; i++) {
        size_t req = sizes[i] + SLAB_CHUNK_BYTES;
        void* raw = mmap(NULL, req, PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (raw == MAP_FAILED) continue;
        uintptr_t rlo = (uintptr_t)raw;
        uintptr_t lo = (rlo + SLAB_CHUNK_MASK) & ~SLAB_CHUNK_MASK;
        uintptr_t hi = lo + sizes[i];
        if (lo > rlo) {
            (void)munmap((void*)rlo, lo - rlo);
        }
        if (rlo + req > hi) {
            (void)munmap((void*)hi, (rlo + req) - hi);
        }
        if (dontfork && madvise((void*)lo, sizes[i], MADV_DONTFORK) != 0) {
            (void)munmap((void*)lo, sizes[i]);
            continue;
        }
        SlabState* st = (SlabState*)lo;
        // Anonymous mmap is already zero-filled; initialize only the header prefix before `chunk_tag`
        // so untouched `chunk_tag` pages stay unpopulated.
        memset(st, 0, offsetof(SlabState, chunk_tag));
        pthread_mutex_init(&st->lock, NULL);
        st->cursor = lo + SLAB_STATE_BYTES;
        *out_base = lo;
        *out_end = hi;
        return true;
    }
    return false;
}

static inline uint32_t slab_small_class(size_t req, size_t align) {
    if (req <= 16) return 0;
    uint32_t msb = 63u - (uint32_t)__builtin_clzll((unsigned long long)(req - 1));
    uint32_t k = msb - 4u;
    uint32_t c = (req <= (24ULL << k)) ? (2u * k + 1u) : (2u * k + 2u);
    if ((c & 1u) != 0 && (SLAB_SMALL_SIZES[c] & (align - 1)) != 0) {
        c++;
    }
    return c;
}

static void pub_sample(SlabState* st, size_t size);

static void* slab_alloc(uintptr_t base, uintptr_t end, const char* name, size_t size, size_t align) {
    if (base == 0) {
        fprintf(stderr, "leap: %s arena not initialized\n", name);
        abort();
    }
    if (align > (2ULL << 20)) {
        fprintf(stderr, "leap: %s alloc unsupported align %zu (size %zu)\n", name, align, size);
        abort();
    }
    if (align < 8) align = 8;
    if (size == 0) size = 1;
    size_t req = size > align ? size : align;

    SlabState* st = (SlabState*)base;
    bool locked = __builtin_expect(st->multi_threaded != 0, 0);
    if (locked) pthread_mutex_lock(&st->lock);

    if (req <= 16384 && align <= 16384) {
        uint32_t c = slab_small_class(req, align);
        if (c < SLAB_NUM_SMALL) {
            size_t bsize = SLAB_SMALL_SIZES[c];
            uint32_t idx = st->small_avail[c];
            if (idx != 0) {
                SmallChunkMeta* m = &st->chunk_meta[idx];
                uintptr_t slab_addr = base + ((uintptr_t)idx << 16);
                void* p;
                if (m->free_div8 != SLAB_OFF_NONE) {
                    size_t off = (size_t)m->free_div8 << 3;
                    p = (void*)(slab_addr + off);
                    m->free_div8 = *(uint16_t*)p;
                } else {
                    size_t off = (size_t)m->bump_div8 << 3;
                    p = (void*)(slab_addr + off);
                    m->bump_div8 = (uint16_t)((off + bsize) >> 3);
                }
                m->live++;
                if (m->free_div8 == SLAB_OFF_NONE && ((size_t)m->bump_div8 << 3) + bsize > SLAB_CHUNK_BYTES) {
                    slab_unlink_avail(st, c, idx);
                }
                if (locked) pthread_mutex_unlock(&st->lock);
                return p;
            }
            uintptr_t slab_addr;
            if (st->warm_64k_n > 0) {
                idx = st->warm_64k[--st->warm_64k_n];
                slab_addr = base + ((uintptr_t)idx << 16);
            } else if (st->large_free_idx[0] != 0) {
                idx = st->large_free_idx[0];
                st->large_free_idx[0] = st->chunk_meta[idx].next_idx;
                st->chunk_meta[idx].next_idx = 0;
                slab_addr = base + ((uintptr_t)idx << 16);
            } else {
                if (st->cursor + SLAB_CHUNK_BYTES > end) {
                    if (locked) pthread_mutex_unlock(&st->lock);
                    fprintf(stderr, "leap: %s arena exhausted (small alloc %zu, used %zu MiB)\n",
                            name, size, (size_t)((st->cursor - base) >> 20));
                    abort();
                }
                slab_addr = st->cursor;
                st->cursor += SLAB_CHUNK_BYTES;
                idx = (uint32_t)((slab_addr - base) >> 16);
            }
            st->chunk_tag[idx] = (uint8_t)c;
            SmallChunkMeta* m = &st->chunk_meta[idx];
            m->next_idx = 0;
            m->prev_idx = 0;
            m->free_div8 = SLAB_OFF_NONE;
            m->bump_div8 = (uint16_t)(bsize >> 3);
            m->live = 1;
            m->in_avail = 0;
            if (bsize * 2 <= SLAB_CHUNK_BYTES) {
                slab_link_avail(st, c, idx);
            }
            if (locked) pthread_mutex_unlock(&st->lock);
            return (void*)slab_addr;
        }
    }

    size_t chunks = (size + SLAB_CHUNK_MASK) >> 16;
    if (chunks == 0) chunks = 1;
    uint32_t bucket = 0;
    size_t cap_chunks = 1;
    while (cap_chunks < chunks && bucket + 1 < SLAB_NUM_LARGE) {
        cap_chunks <<= 1;
        bucket++;
    }
    if (cap_chunks < chunks) {
        if (locked) pthread_mutex_unlock(&st->lock);
        fprintf(stderr, "leap: %s alloc exceeds maximum block size (%zu)\n", name, size);
        abort();
    }
    uintptr_t slab_addr = 0;
    if (align <= SLAB_CHUNK_BYTES && bucket == 0 && st->warm_64k_n > 0) {
        uint32_t popped = st->warm_64k[--st->warm_64k_n];
        slab_addr = base + ((uintptr_t)popped << 16);
    } else if (align <= SLAB_CHUNK_BYTES && bucket == 1 && st->warm_128k_n > 0) {
        uint32_t popped = st->warm_128k[--st->warm_128k_n];
        slab_addr = base + ((uintptr_t)popped << 16);
    } else if (align <= SLAB_CHUNK_BYTES && st->large_free_idx[bucket] != 0) {
        uint32_t popped = st->large_free_idx[bucket];
        st->large_free_idx[bucket] = st->chunk_meta[popped].next_idx;
        st->chunk_meta[popped].next_idx = 0;
        slab_addr = base + ((uintptr_t)popped << 16);
    } else {
        size_t total = cap_chunks << 16;
        uintptr_t aligned = st->cursor;
        if (align > SLAB_CHUNK_BYTES) {
            uintptr_t amask = align - 1;
            aligned = (aligned + amask) & ~amask;
        }
        if (aligned + total > end || aligned + total < aligned) {
            if (locked) pthread_mutex_unlock(&st->lock);
            fprintf(stderr, "leap: %s arena exhausted (large alloc %zu, align %zu, used %zu MiB)\n",
                    name, size, align, (size_t)((st->cursor - base) >> 20));
            abort();
        }
        slab_addr = aligned;
        st->cursor = aligned + total;
    }
    size_t idx = (slab_addr - base) >> 16;
    st->chunk_tag[idx] = (uint8_t)(SLAB_LARGE_TAG + bucket);
    if (base == priv_base) {
        st->chunk_meta[idx].owner = (uint8_t)(st->pub_owner & 0xFu);
    }
    if (locked) pthread_mutex_unlock(&st->lock);
    if (__builtin_expect(base == priv_base && st->sample_every != 0 && st->sample_mode == 2, 0)) {
        pub_sample(st, cap_chunks << 16);
    }
    return (void*)slab_addr;
}

static void* slab_zalloc(uintptr_t base, uintptr_t end, const char* name, size_t size, size_t align) {
    void* p = slab_alloc(base, end, name, size, align);
    if (p != NULL && size > 0) {
        memset(p, 0, size);
    }
    return p;
}

// Sweep unadvised free chunks on `large_free_idx[0..max_bucket)` of `st` (caller holds `st->lock`
// if `st->multi_threaded != 0`). Because `warm_64k[4]` and `warm_128k[2]` already keep hot chunks
// off `large_free_idx`, advising from the head of each bucket keeps warm caches intact while
// returning all excess freed pages. LIFO push (`SLAB_FREE_TAG`) + head sweep (`SLAB_FREE_ADVISED_TAG`)
// preserves the invariant that every node after the first `SLAB_FREE_ADVISED_TAG` is already advised.
static void slab_advise_free_lists_locked(uintptr_t base, SlabState* st, uint32_t max_bucket) {
    for (uint32_t bucket = 0; bucket < max_bucket; bucket++) {
        uint32_t idx = st->large_free_idx[bucket];
        size_t total = (1ULL << bucket) << 16;
        while (idx != 0 && st->chunk_tag[idx] == SLAB_FREE_TAG) {
            uintptr_t slab_addr = base + ((uintptr_t)idx << 16);
            (void)madvise((void*)slab_addr, total, MADV_DONTNEED);
            st->chunk_tag[idx] = SLAB_FREE_ADVISED_TAG;
            idx = st->chunk_meta[idx].next_idx;
        }
    }
    st->unadvised_free_bytes = 0;
}

static void slab_free(uintptr_t base, uintptr_t end, uintptr_t addr) {
    if (base == 0 || addr < base + SLAB_STATE_BYTES || addr >= end) return;
    SlabState* st = (SlabState*)base;
    uint32_t idx = (uint32_t)((addr - base) >> 16);
    bool locked = __builtin_expect(st->multi_threaded != 0, 0);
    if (locked) pthread_mutex_lock(&st->lock);
    uint8_t tag = st->chunk_tag[idx];
    if (tag < SLAB_NUM_SMALL) {
        SmallChunkMeta* m = &st->chunk_meta[idx];
        if (m->live == 0) {
            if (locked) pthread_mutex_unlock(&st->lock);
            return;
        }
        uintptr_t slab_addr = base + ((uintptr_t)idx << 16);
        m->live--;
        if (m->live == 0) {
            if (m->in_avail && m->prev_idx == 0 && m->next_idx == 0 && ((size_t)m->bump_div8 << 3) <= 4096) {
                m->free_div8 = SLAB_OFF_NONE;
                m->bump_div8 = 0;
            } else {
                slab_unlink_avail(st, tag, idx);
                st->chunk_tag[idx] = SLAB_FREE_TAG;
                m->free_div8 = SLAB_OFF_NONE;
                m->bump_div8 = 0;
                if (st->warm_64k_n < 4) {
                    st->warm_64k[st->warm_64k_n++] = idx;
                } else {
                    // In a multi-threaded build process, `MADV_DONTNEED` triggers cross-CPU TLB shootdown
                    // IPIs (`kvm_flush_tlb_multi`) on every active thread. A module arena unmaps whole at
                    // module end, and recycled 64 KiB chunks are immediately reused on the next allocation.
                    bool skip_madv = (base == tls_arena_base) || (base == proc_base) || (base == priv_base && pub_pages_held);
                    if (!skip_madv) {
                        (void)madvise((void*)slab_addr, SLAB_CHUNK_BYTES, MADV_DONTNEED);
                        st->chunk_tag[idx] = SLAB_FREE_ADVISED_TAG;
                    }
                    m->next_idx = st->large_free_idx[0];
                    st->large_free_idx[0] = idx;
                    if (skip_madv) {
                        st->unadvised_free_bytes += SLAB_CHUNK_BYTES;
                        if (base == tls_arena_base && st->unadvised_free_bytes >= MODULE_ARENA_SWEEP_BYTES) {
                            slab_advise_free_lists_locked(base, st, 6);
                        }
                    }
                }
            }
        } else {
            size_t off = addr - slab_addr;
            *(uint16_t*)addr = m->free_div8;
            m->free_div8 = (uint16_t)(off >> 3);
            if (!m->in_avail) {
                slab_link_avail(st, tag, idx);
            }
        }
    } else if (tag >= SLAB_LARGE_TAG && tag < SLAB_LARGE_TAG + SLAB_NUM_LARGE) {
        uint32_t bucket = tag - SLAB_LARGE_TAG;
        uintptr_t slab_addr = base + ((uintptr_t)idx << 16);
        size_t total = (1ULL << bucket) << 16;
        st->chunk_tag[idx] = SLAB_FREE_TAG;
        if (bucket == 0 && st->warm_64k_n < 4) {
            st->warm_64k[st->warm_64k_n++] = idx;
        } else if (bucket == 1 && st->warm_128k_n < 2) {
            st->warm_128k[st->warm_128k_n++] = idx;
        } else {
            // Avoid cross-CPU TLB shootdown IPIs on transient medium frees in a threaded build process;
            // still advise truly huge buffers (>= 4 MiB in module arenas, >= 1 MiB in publisher priv).
            bool skip_madv = (base == tls_arena_base && bucket < 6)
                || ((base == proc_base || (base == priv_base && pub_pages_held)) && bucket < 4);
            if (!skip_madv) {
                (void)madvise((void*)slab_addr, total, MADV_DONTNEED);
                st->chunk_tag[idx] = SLAB_FREE_ADVISED_TAG;
            }
            st->chunk_meta[idx].next_idx = st->large_free_idx[bucket];
            st->large_free_idx[bucket] = idx;
            if (skip_madv) {
                st->unadvised_free_bytes += total;
                if (base == tls_arena_base && st->unadvised_free_bytes >= MODULE_ARENA_SWEEP_BYTES) {
                    slab_advise_free_lists_locked(base, st, 6);
                }
            }
        }
    }
    if (locked) pthread_mutex_unlock(&st->lock);
}

static void* slab_realloc(uintptr_t base, uintptr_t end, const char* name,
                          void* ptr, size_t old_size, size_t new_size, size_t align) {
    uintptr_t addr = (uintptr_t)ptr;
    if (align < 8) align = 8;
    if (base != 0 && addr >= base + SLAB_STATE_BYTES && addr < end) {
        SlabState* st = (SlabState*)base;
        size_t idx = (addr - base) >> 16;
        uint8_t tag = st->chunk_tag[idx];
        size_t cap = 0;
        if (tag < SLAB_NUM_SMALL) {
            cap = SLAB_SMALL_SIZES[tag];
        } else if (tag >= SLAB_LARGE_TAG && tag < SLAB_LARGE_TAG + SLAB_NUM_LARGE) {
            cap = (1ULL << (tag - SLAB_LARGE_TAG)) << 16;
        }
        if (new_size <= cap && (addr & (align - 1)) == 0) {
            return ptr;
        }
        void* out = slab_alloc(base, end, name, new_size, align);
        size_t copy = old_size < new_size ? old_size : new_size;
        if (copy > 0) memcpy(out, ptr, copy);
        slab_free(base, end, addr);
        return out;
    }
    void* out = slab_alloc(base, end, name, new_size, align);
    size_t copy = old_size < new_size ? old_size : new_size;
    if (copy > 0) memcpy(out, ptr, copy);
    return out;
}

void leap_allocator_prepare_private_heap(void) {
    static const size_t sizes[] = {
        8ULL * 1024 * 1024 * 1024,
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    if (slab_arena_init(sizes, sizeof(sizes) / sizeof(sizes[0]), true, &priv_base, &priv_end) && pub_pages_held) {
        ((SlabState*)priv_base)->multi_threaded = 1;
    }
}

void* leap_allocator_priv_alloc(size_t size, size_t align) {
    return slab_alloc(priv_base, priv_end, "zygote private", size, align);
}

void* leap_allocator_priv_zalloc(size_t size, size_t align) {
    return slab_zalloc(priv_base, priv_end, "zygote private", size, align);
}

void leap_allocator_priv_free(uintptr_t addr) {
    slab_free(priv_base, priv_end, addr);
}

void* leap_allocator_priv_realloc(void* ptr, size_t old_size, size_t new_size, size_t align) {
    return slab_realloc(priv_base, priv_end, "zygote private", ptr, old_size, new_size, align);
}

static inline void* slab_alloc_small_fast(uintptr_t base, uint32_t c) {
    SlabState* st = (SlabState*)base;
    if (__builtin_expect(st->multi_threaded != 0, 0)) return NULL;
    uint32_t idx = st->small_avail[c];
    if (__builtin_expect(idx == 0, 0)) return NULL;
    SmallChunkMeta* m = &st->chunk_meta[idx];
    uintptr_t slab_addr = base + ((uintptr_t)idx << 16);
    uint16_t f = m->free_div8;
    if (f != SLAB_OFF_NONE) {
        void* p = (void*)(slab_addr + ((uintptr_t)f << 3));
        uint16_t nf = *(uint16_t*)p;
        m->free_div8 = nf;
        m->live++;
        if (__builtin_expect(nf == SLAB_OFF_NONE && ((size_t)m->bump_div8 << 3) + SLAB_SMALL_SIZES[c] > SLAB_CHUNK_BYTES, 0)) {
            slab_unlink_avail(st, c, idx);
        }
        return p;
    }
    size_t off = (size_t)m->bump_div8 << 3;
    size_t bsize = SLAB_SMALL_SIZES[c];
    void* p = (void*)(slab_addr + off);
    size_t next_off = off + bsize;
    m->bump_div8 = (uint16_t)(next_off >> 3);
    m->live++;
    if (__builtin_expect(next_off + bsize > SLAB_CHUNK_BYTES, 0)) {
        slab_unlink_avail(st, c, idx);
    }
    return p;
}

static inline bool slab_free_small_fast(uintptr_t base, uintptr_t addr) {
    SlabState* st = (SlabState*)base;
    if (__builtin_expect(st->multi_threaded != 0, 0)) return false;
    uint32_t idx = (uint32_t)((addr - base) >> 16);
    uint8_t tag = st->chunk_tag[idx];
    if (__builtin_expect(tag >= SLAB_NUM_SMALL, 0)) return false;
    SmallChunkMeta* m = &st->chunk_meta[idx];
    if (__builtin_expect(m->live <= 1, 0)) return false;
    m->live--;
    *(uint16_t*)addr = m->free_div8;
    m->free_div8 = (uint16_t)((addr & SLAB_CHUNK_MASK) >> 3);
    if (__builtin_expect(!m->in_avail, 0)) {
        slab_link_avail(st, tag, idx);
    }
    return true;
}

void* leap_allocator_lane_alloc(size_t size, size_t align) {
    uintptr_t lb = lane_base;
    if (__builtin_expect(lb != 0 && size <= 256 && align <= 16, 1)) {
        uint32_t c = (align <= 8) ? SLAB_CLASS_LUT8[(size + 7) >> 3] : SLAB_CLASS_LUT16[(size + 7) >> 3];
        void* p = slab_alloc_small_fast(lb, c);
        if (__builtin_expect(p != NULL, 1)) return p;
    }
    return slab_alloc(lb, lane_end, "lane", size, align);
}

void* leap_allocator_lane_zalloc(size_t size, size_t align) {
    return slab_zalloc(lane_base, lane_end, "lane", size, align);
}

void leap_allocator_lane_free(uintptr_t addr) {
    uintptr_t lb = lane_base;
    if (__builtin_expect(lb != 0 && addr >= lb + SLAB_STATE_BYTES && addr < lane_end, 1)) {
        if (__builtin_expect(slab_free_small_fast(lb, addr), 1)) return;
        slab_free(lb, lane_end, addr);
    }
}

void* leap_allocator_lane_realloc(void* ptr, size_t old_size, size_t new_size, size_t align) {
    return slab_realloc(lane_base, lane_end, "lane", ptr, old_size, new_size, align);
}

uintptr_t leap_allocator_lane_start(void) { return lane_base; }
uintptr_t leap_allocator_lane_end(void) { return lane_end; }

// In a zygote: prepare a 2 MiB-aligned append-only publish arena for immutable objects installed
// between forks. Completed 2 MiB chunks are collapsed into huge pages before any lane maps them.
void leap_allocator_prepare_publish_arena(void) {
    static const size_t sizes[] = {
        32ULL * 1024 * 1024 * 1024,
        16ULL * 1024 * 1024 * 1024,
        8ULL * 1024 * 1024 * 1024,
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
        // Partition the single reservation into 6 contiguous sub-regions:
        //   1/4  `pub_dense` (2 MiB THP, immortal)
        //   3/8  `pub_ded` (4 KiB `MADV_NOHUGEPAGE`, per-alloc dedicated-page reclaim for replaceable tables)
        //   1/8  `pub_eph` (4 KiB `MADV_NOHUGEPAGE`, per-4KiB-page live-counted reclaim)
        //   1/16 `pub_simp`, 1/16 `pub_inst`, 1/8 `pub_views` (2 MiB THP, bulk 2 MiB prefix reclaim).
        size_t dense_size = (sizes[i] / 4ULL) & ~mask;
        size_t ded_size = ((sizes[i] * 3ULL) / 8ULL) & ~mask;
        size_t eighth = (sizes[i] / 8ULL) & ~mask;
        size_t sixteenth = (sizes[i] / 16ULL) & ~mask;
        uintptr_t ded_lo = lo + dense_size;
        uintptr_t eph_lo = ded_lo + ded_size;
        uintptr_t simp_lo = eph_lo + eighth;
        uintptr_t inst_lo = simp_lo + sixteenth;
        uintptr_t views_lo = inst_lo + sixteenth;
        (void)madvise((void*)lo, (size_t)(ded_lo - lo), MADV_HUGEPAGE);
        (void)madvise((void*)ded_lo, (size_t)(simp_lo - ded_lo), MADV_NOHUGEPAGE);
        (void)madvise((void*)simp_lo, (size_t)(hi - simp_lo), MADV_HUGEPAGE);
        pub_base = lo;
        pub_ded_base = ded_lo;
        pub_eph_base = eph_lo;
        pub_simp_base = simp_lo;
        pub_inst_base = inst_lo;
        pub_views_base = views_lo;
        pub_end = hi;
        if (priv_base != 0) {
            SlabState* st = (SlabState*)priv_base;
            st->pub_cursor = lo;
            st->pub_committed = lo;
            st->pub_sealed = lo;
            st->pub_collapsed = lo;
            st->pub_ded_cursor = ded_lo;
            st->pub_ded_committed = ded_lo;
            st->pub_ded_sealed = ded_lo;
            st->pub_eph_cursor = eph_lo;
            st->pub_eph_committed = eph_lo;
            st->pub_eph_sealed = eph_lo;
            st->pub_simp_cursor = simp_lo;
            st->pub_simp_committed = simp_lo;
            st->pub_simp_sealed = simp_lo;
            st->pub_simp_collapsed = simp_lo;
            st->pub_simp_pinned_to = simp_lo;
            st->pub_simp_released_to = simp_lo;
            st->pub_simp_queued_to = simp_lo;
            st->pub_inst_cursor = inst_lo;
            st->pub_inst_committed = inst_lo;
            st->pub_inst_sealed = inst_lo;
            st->pub_inst_collapsed = inst_lo;
            st->pub_inst_pinned_to = inst_lo;
            st->pub_inst_released_to = inst_lo;
            st->pub_inst_queued_to = inst_lo;
            st->pub_views_cursor = views_lo;
            st->pub_views_committed = views_lo;
            st->pub_views_sealed = views_lo;
            st->pub_views_collapsed = views_lo;
            st->pub_views_pinned_to = views_lo;
            st->pub_views_released_to = views_lo;
            st->pub_views_queued_to = views_lo;
            st->eph_pending_from_pg = 0;
            st->eph_prot_none_pg = 0;
            // Eagerly reserve `MADV_DONTFORK` dedicated and ephemeral tracking tables before any
            // pointer can be issued, so no live allocation can ever be omitted from the ledger.
            {
                const size_t dcap = 2ULL * 1024 * 1024;
                void* dmem = mmap(NULL, dcap * sizeof(PubDedAlloc), PROT_READ | PROT_WRITE,
                                  MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
                const size_t ecap = 4ULL * 1024 * 1024;
                size_t pg_cap = (size_t)((simp_lo - eph_lo) >> 12);
                void* emem = mmap(NULL, ecap * sizeof(PubEphAlloc), PROT_READ | PROT_WRITE,
                                  MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
                void* elive = mmap(NULL, pg_cap * sizeof(uint16_t), PROT_READ | PROT_WRITE,
                                   MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
                void* erel = mmap(NULL, pg_cap * sizeof(uint8_t), PROT_READ | PROT_WRITE,
                                  MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
                if (dmem == MAP_FAILED || emem == MAP_FAILED || elive == MAP_FAILED || erel == MAP_FAILED ||
                    madvise(dmem, dcap * sizeof(PubDedAlloc), MADV_DONTFORK) != 0 ||
                    madvise(emem, ecap * sizeof(PubEphAlloc), MADV_DONTFORK) != 0 ||
                    madvise(elive, pg_cap * sizeof(uint16_t), MADV_DONTFORK) != 0 ||
                    madvise(erel, pg_cap * sizeof(uint8_t), MADV_DONTFORK) != 0) {
                    fprintf(stderr, "leap: failed to initialize publish reclamation metadata\n");
                    abort();
                }
                st->ded_allocs = (PubDedAlloc*)dmem;
                st->ded_cap = dcap;
                st->eph_allocs = (PubEphAlloc*)emem;
                st->eph_cap = ecap;
                st->eph_page_live = (uint16_t*)elive;
                st->eph_page_released = (uint8_t*)erel;
                st->eph_page_cap = pg_cap;
            }
            st->publish_epoch = 0;
            st->debug_ret_prot_none = getenv("LEAP_DEBUG_RET_PROT_NONE") != NULL ? 1 : 0;
            const char* sample = getenv("LEAP_PUB_SAMPLE");
            if (sample != NULL) {
                st->sample_every = (size_t)strtoull(sample, NULL, 10);
                if (getenv("LEAP_PUB_SAMPLE_PRIV_LARGE") != NULL) {
                    st->sample_mode = 2;
                } else if (getenv("LEAP_PUB_SAMPLE_DENSE") != NULL) {
                    st->sample_mode = 1;
                } else {
                    st->sample_mode = 0;
                }
                char line[64];
                int n = snprintf(line, sizeof line, "[pub-sample-anchor] %lx\n", (unsigned long)(uintptr_t)&leap_allocator_pub_alloc);
                (void)!write(2, line, (size_t)n);
            }
            if (getenv("LEAP_PUB_CENSUS") != NULL) {
                const size_t cap = 32ULL * 1024 * 1024;
                void* log_mem = mmap(NULL, cap * sizeof(CensusAlloc), PROT_READ | PROT_WRITE,
                                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
                const size_t rcap = 262144;
                void* rel_mem = mmap(NULL, rcap * sizeof(CensusRelRange), PROT_READ | PROT_WRITE,
                                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
                if (log_mem != MAP_FAILED && rel_mem != MAP_FAILED) {
                    (void)madvise(log_mem, cap * sizeof(CensusAlloc), MADV_DONTFORK);
                    (void)madvise(rel_mem, rcap * sizeof(CensusRelRange), MADV_DONTFORK);
                    st->census_enabled = 1;
                    st->census_log = (CensusAlloc*)log_mem;
                    st->census_cap = cap;
                    st->census_rel = (CensusRelRange*)rel_mem;
                    st->census_rel_cap = rcap;
                } else {
                    if (log_mem != MAP_FAILED) (void)munmap(log_mem, cap * sizeof(CensusAlloc));
                    if (rel_mem != MAP_FAILED) (void)munmap(rel_mem, rcap * sizeof(CensusRelRange));
                }
            }
        }
        return;
    }
}

typedef struct {
    char* out;
    size_t len;
    size_t cap;
    int depth;
} PubSampleWalk;

static void pub_sample_hex(PubSampleWalk* w, uintptr_t v) {
    char tmp[17];
    int n = 0;
    do { tmp[n++] = "0123456789abcdef"[v & 15]; v >>= 4; } while (v != 0);
    if (w->len + (size_t)n + 1 >= w->cap) return;
    w->out[w->len++] = ' ';
    while (n > 0) w->out[w->len++] = tmp[--n];
}

static _Unwind_Reason_Code pub_sample_frame(struct _Unwind_Context* ctx, void* arg) {
    PubSampleWalk* w = (PubSampleWalk*)arg;
    if (w->depth++ >= 40) return _URC_END_OF_STACK;
    pub_sample_hex(w, (uintptr_t)_Unwind_GetIP(ctx));
    return _URC_NO_REASON;
}

// One stderr line per `sample_every` bytes published: the owner, the bytes it stands for and the return addresses.
static void pub_sample(SlabState* st, size_t size) {
    static __thread uint8_t in_sample = 0;
    if (in_sample) return;
    st->sample_acc += size;
    if (st->sample_acc < st->sample_every) return;
    size_t bytes = st->sample_acc;
    st->sample_acc = 0;
    in_sample = 1;
    char line[1024];
    PubSampleWalk w = { line, 0, sizeof line, 0 };
    const char* head = "[pub-sample]";
    while (*head) line[w.len++] = *head++;
    pub_sample_hex(&w, st->pub_owner);
    pub_sample_hex(&w, bytes);
    line[w.len++] = ' ';
    line[w.len++] = '|';
    _Unwind_Backtrace(pub_sample_frame, &w);
    line[w.len++] = '\n';
    (void)!write(2, line, w.len);
    in_sample = 0;
}

static void pub_record_dedicated(SlabState* st, uintptr_t start, size_t page_len) {
    if (page_len == 0 || page_len > UINT32_MAX) return;
    if (st->ded_allocs == NULL) {
        const size_t cap = 262144;
        void* mem = mmap(NULL, cap * sizeof(PubDedAlloc), PROT_READ | PROT_WRITE,
                         MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (mem == MAP_FAILED) return;
        (void)madvise(mem, cap * sizeof(PubDedAlloc), MADV_DONTFORK);
        st->ded_allocs = (PubDedAlloc*)mem;
        st->ded_cap = cap;
    }
    if (st->ded_count < st->ded_cap) {
        PubDedAlloc* e = &st->ded_allocs[st->ded_count++];
        e->start = start;
        e->page_len = (uint32_t)page_len;
        e->released = 0;
    }
}

static PubDedAlloc* pub_find_dedicated(SlabState* st, uintptr_t addr) {
    if (st->ded_allocs == NULL || st->ded_count == 0) return NULL;
    size_t lo = 0, hi = st->ded_count;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (st->ded_allocs[mid].start <= addr) lo = mid + 1;
        else hi = mid;
    }
    if (lo == 0) return NULL;
    PubDedAlloc* e = &st->ded_allocs[lo - 1];
    if (addr >= e->start && addr < e->start + (uintptr_t)e->page_len) return e;
    return NULL;
}

static void pub_record_ephemeral(SlabState* st, uintptr_t start, size_t size) {
    if (size == 0 || size > UINT32_MAX || start < pub_eph_base || start >= pub_simp_base) return;
    if (st->eph_allocs == NULL || st->eph_page_live == NULL || st->eph_page_released == NULL) {
        fprintf(stderr, "leap: pub_record_ephemeral called without initialized metadata\n");
        abort();
    }
    size_t pg_lo = (size_t)((start - pub_eph_base) >> 12);
    size_t pg_hi = (size_t)((start + size - 1 - pub_eph_base) >> 12);
    if (st->eph_count < st->eph_cap) {
        PubEphAlloc* e = &st->eph_allocs[st->eph_count++];
        e->start = start;
        e->size = (uint32_t)size;
        e->retired = 0;
        st->pub_eph_live_bytes += size;
        for (size_t pg = pg_lo; pg <= pg_hi && pg < st->eph_page_cap; pg++) {
            if (st->eph_page_live[pg] < 0xFFFFu) st->eph_page_live[pg]++;
        }
    } else {
        for (size_t pg = pg_lo; pg <= pg_hi && pg < st->eph_page_cap; pg++) {
            st->eph_page_live[pg] = 0xFFFFu;
        }
    }
}

static void leap_allocator_pub_release_pages(uintptr_t addr, size_t size);

static void pub_ensure_deferred_meta(SlabState* st) {
    if (st == NULL) return;
    if (st->eph_page_retire_epoch == NULL && st->eph_page_cap > 0) {
        void* ep = mmap(NULL, st->eph_page_cap * sizeof(uint64_t), PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (ep == MAP_FAILED || madvise(ep, st->eph_page_cap * sizeof(uint64_t), MADV_DONTFORK) != 0) {
            fprintf(stderr, "leap: failed to initialize eph_page_retire_epoch\n");
            abort();
        }
        st->eph_page_retire_epoch = (uint64_t*)ep;
    }
    if (st->pending_ded == NULL) {
        size_t cap = 65536;
        void* pd = mmap(NULL, cap * sizeof(PubPendingDed), PROT_READ | PROT_WRITE,
                        MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
        if (pd == MAP_FAILED || madvise(pd, cap * sizeof(PubPendingDed), MADV_DONTFORK) != 0) {
            fprintf(stderr, "leap: failed to initialize pending_ded\n");
            abort();
        }
        st->pending_ded = (PubPendingDed*)pd;
        st->pending_ded_cap = cap;
    }
}

static void pub_release_pages_raw(uintptr_t addr, size_t size);

static void pub_eph_retire(SlabState* st, uintptr_t addr) {
    if (st->eph_allocs == NULL || st->eph_count == 0) return;
    if (addr < pub_eph_base || addr >= pub_simp_base) return;
    if (pub_shared_addr_space) pub_ensure_deferred_meta(st);
    size_t lo = 0, hi = st->eph_count;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if (st->eph_allocs[mid].start <= addr) lo = mid + 1;
        else hi = mid;
    }
    if (lo == 0) return;
    PubEphAlloc* e = &st->eph_allocs[lo - 1];
    if (e->retired || addr < e->start || addr >= e->start + (uintptr_t)e->size) return;
    e->retired = 1;
    if (st->pub_eph_live_bytes >= e->size) st->pub_eph_live_bytes -= e->size;
    else st->pub_eph_live_bytes = 0;
    size_t pg_lo = (size_t)((e->start - pub_eph_base) >> 12);
    size_t pg_hi = (size_t)((e->start + (uintptr_t)e->size - 1 - pub_eph_base) >> 12);
    for (size_t pg = pg_lo; pg <= pg_hi && pg < st->eph_page_cap; pg++) {
        uint16_t cur = st->eph_page_live[pg];
        if (cur == 0xFFFFu) continue;
        if (cur > 0) cur--;
        st->eph_page_live[pg] = cur;
        if (st->eph_page_retire_epoch != NULL && st->publish_epoch > st->eph_page_retire_epoch[pg]) {
            st->eph_page_retire_epoch[pg] = st->publish_epoch;
        }
        if (cur == 0 && !st->eph_page_released[pg]) {
            uintptr_t paddr = pub_eph_base + ((uintptr_t)pg << 12);
            if (!pub_shared_addr_space && paddr + 4096ULL <= st->pub_eph_sealed) {
                st->eph_page_released[pg] = 1;
                pub_release_pages_raw(paddr, 4096ULL);
            } else {
                if (pg < st->eph_pending_from_pg) {
                    st->eph_pending_from_pg = pg;
                }
                if (pub_shared_addr_space) {
                    st->pending_reclaim_bytes += 4096ULL;
                }
            }
        }
    }
}

static uintptr_t pub_alloc_sub(
    uintptr_t* cursor, uintptr_t* committed, uintptr_t limit, const char* label,
    size_t size, size_t align, bool store_hdr, uintptr_t commit_chunk
) {
    uintptr_t mask = align - 1;
    uintptr_t p, next;
    if (store_hdr) {
        p = (*cursor + sizeof(size_t) + mask) & ~mask;
        if ((p & 4095ULL) == 0) {
            p += (align > sizeof(size_t) ? align : 16ULL);
        }
        next = p + size;
    } else {
        p = (*cursor + mask) & ~mask;
        next = p + size;
    }
    if (next < p || next > limit) {
        fprintf(stderr, "leap: zygote %s publish arena exhausted (req %zu)\n", label, size);
        abort();
    }
    if (next > *committed) {
        uintptr_t target = (next + commit_chunk - 1ULL) & ~(commit_chunk - 1ULL);
        if (target > limit) target = limit;
        if (mprotect((void*)*committed, target - *committed, PROT_READ | PROT_WRITE) != 0) {
            fprintf(stderr, "leap: %s publish arena mprotect failed\n", label);
            abort();
        }
        *committed = target;
    }
    if (store_hdr) {
        ((size_t*)p)[-1] = size;
    }
    *cursor = next;
    return p;
}

void* leap_allocator_pub_alloc(size_t size, size_t align) {
    if (pub_base == 0 || priv_base == 0) {
        fprintf(stderr, "leap: publish arena not initialized\n");
        abort();
    }
    SlabState* st = (SlabState*)priv_base;
    if (align < 8) align = 8;
    if (size == 0) size = 1;
    uintptr_t mask = align - 1;
    uintptr_t p;
    uintptr_t next;
    uintptr_t ded_start = 0;
    size_t ded_page_len = 0;
    bool store_hdr = align < 4096ULL;
    bool use_ded = (tls_mode == 3 && size >= 4096ULL && align <= 4096ULL);
    bool use_eph = (tls_mode == 4 || (tls_mode == 3 && !use_ded));
    if (use_ded) {
        // Large replaceable tables (>= 2 MiB, e.g. Exprs PersistedIndex, Published, Persistent)
        // align to 2 MiB and opt their whole 2 MiB prefix into THP so random probes avoid 4 KiB
        // dTLB misses, while keeping smaller dedicated allocations on 4 KiB pages.
        const uintptr_t huge = 2ULL << 20;
        bool huge_ded = (size >= huge);
        uintptr_t p_page = huge_ded
            ? ((st->pub_ded_cursor + huge - 1ULL) & ~(huge - 1ULL))
            : ((st->pub_ded_cursor + 4095ULL) & ~4095ULL);
        if (store_hdr) {
            size_t hdr = align > 16ULL ? align : 16ULL;
            p = p_page + hdr;
            ded_page_len = (hdr + size + 4095ULL) & ~4095ULL;
        } else {
            p = p_page;
            ded_page_len = (size + 4095ULL) & ~4095ULL;
        }
        ded_start = p_page;
        next = p_page + ded_page_len;
        if (next < p || next > pub_eph_base) {
            fprintf(stderr, "leap: zygote dedicated publish arena exhausted (used %zu MiB, req %zu)\n",
                    (size_t)((st->pub_ded_cursor - pub_ded_base) >> 20), size);
            abort();
        }
        if (next > st->pub_ded_committed) {
            const uintptr_t chunk = 256ULL * 1024;
            uintptr_t target = (next + chunk - 1) & ~(chunk - 1);
            if (target > pub_eph_base) target = pub_eph_base;
            if (mprotect((void*)st->pub_ded_committed, target - st->pub_ded_committed, PROT_READ | PROT_WRITE) != 0) {
                fprintf(stderr, "leap: dedicated publish arena mprotect failed\n");
                abort();
            }
            st->pub_ded_committed = target;
        }
        if (huge_ded) {
            size_t huge_len = ded_page_len & ~(huge - 1ULL);
            if (huge_len >= huge) {
                (void)madvise((void*)ded_start, huge_len, MADV_HUGEPAGE);
            }
        }
        if (store_hdr) {
            ((size_t*)p)[-1] = size;
        }
        st->pub_ded_cursor = next;
    } else if (use_eph) {
        p = pub_alloc_sub(&st->pub_eph_cursor, &st->pub_eph_committed, pub_simp_base,
                          "ephemeral", size, align, store_hdr, 64ULL * 1024);
        pub_record_ephemeral(st, p, size);
    } else if (tls_mode == 5) {
        p = pub_alloc_sub(&st->pub_simp_cursor, &st->pub_simp_committed, pub_inst_base,
                          "simp", size, align, store_hdr, 2ULL * 1024 * 1024);
    } else if (tls_mode == 6) {
        p = pub_alloc_sub(&st->pub_inst_cursor, &st->pub_inst_committed, pub_views_base,
                          "inst", size, align, store_hdr, 2ULL * 1024 * 1024);
    } else if (tls_mode == 7) {
        p = pub_alloc_sub(&st->pub_views_cursor, &st->pub_views_committed, pub_end,
                          "views", size, align, store_hdr, 2ULL * 1024 * 1024);
    } else {
        if (store_hdr) {
            // Store exact allocation size immediately before `p` so `malloc_usable_size`/`realloc`
            // work for `pub_arena` allocations under `std::alloc::System`, while ensuring `(p & 4095) != 0`
            // and `p - sizeof(size_t) >= st->pub_cursor >= st->pub_sealed` (never touching a sealed page).
            p = (st->pub_cursor + sizeof(size_t) + mask) & ~mask;
            if ((p & 4095ULL) == 0) {
                p += (align > sizeof(size_t) ? align : 16ULL);
            }
            next = p + size;
        } else {
            p = (st->pub_cursor + mask) & ~mask;
            next = p + size;
        }
        if (next < p || next > pub_ded_base) {
            fprintf(stderr, "leap: zygote publish arena exhausted (used %zu MiB, req %zu)\n",
                    (size_t)((st->pub_cursor - pub_base) >> 20), size);
            abort();
        }
        if (next > st->pub_committed) {
            // Committed in whole huge pages, which first touch then maps as such.
            const uintptr_t chunk = 2ULL * 1024 * 1024;
            uintptr_t target = (next + chunk - 1) & ~(chunk - 1);
            if (target > pub_ded_base) target = pub_ded_base;
            if (mprotect((void*)st->pub_committed, target - st->pub_committed, PROT_READ | PROT_WRITE) != 0) {
                fprintf(stderr, "leap: publish arena mprotect failed\n");
                abort();
            }
            st->pub_committed = target;
        }
        if (store_hdr) {
            ((size_t*)p)[-1] = size;
        }
        st->pub_cursor = next;
    }
    st->pub_payload_bytes += size;
    if (ded_page_len != 0) {
        pub_record_dedicated(st, ded_start, ded_page_len);
    }
    if (__builtin_expect(st->sample_every != 0, 0)
        && (st->sample_mode == 0 || (st->sample_mode == 1 && !use_ded && !use_eph && tls_mode == 2))) {
        pub_sample(st, size);
    }
    if (__builtin_expect(st->census_enabled, 0)) {
        if (st->census_count < st->census_cap) {
            CensusAlloc* e = &st->census_log[st->census_count++];
            e->off_div8 = (uint32_t)((p - pub_base) >> 3);
            e->size = (uint32_t)(size > UINT32_MAX ? UINT32_MAX : size);
            e->owner = ded_page_len != 0 ? (uint16_t)(st->pub_owner | 0x0800u) : st->pub_owner;
            e->epoch = (uint16_t)(st->publish_epoch & 0xFFFFu);
        } else {
            st->census_overflow = 1;
        }
    }
    return (void*)p;
}

// Memory rule 1: allocate dedicated whole 4 KiB pages inside `pub_arena` that can later be
// released with `leap_allocator_pub_release_pages` once unreachable from every zygote root.
void* leap_allocator_pub_alloc_pages(size_t size) {
    if (size == 0) size = 4096;
    size_t page_len = (size + 4095ULL) & ~4095ULL;
    SlabState* st = priv_base ? (SlabState*)priv_base : NULL;
    uint16_t prev_owner = st ? st->pub_owner : 0;
    uint8_t prev_mode = tls_mode;
    if (st) st->pub_owner = (uint16_t)(prev_owner | 0x0800u);
    tls_mode = 3;
    void* p = leap_allocator_pub_alloc(page_len, 4096ULL);
    tls_mode = prev_mode;
    if (st) st->pub_owner = prev_owner;
    return p;
}

void leap_allocator_hold_published_pages(void) {
    pub_pages_held = true;
    pub_shared_addr_space = 1;
    __atomic_store_n(&pub_oldest_reader_epoch, UINT64_MAX, __ATOMIC_RELEASE);
    if (priv_base != 0) {
        // Module threads allocate/free in `priv_base` during thread startup/teardown outside
        // `ModuleArena::enter`, concurrently with the publisher. Keep `priv_base`'s lock armed.
        ((SlabState*)priv_base)->multi_threaded = 1;
        pub_ensure_deferred_meta((SlabState*)priv_base);
    }
}
bool leap_allocator_threads_mode(void) { return pub_pages_held; }

// Memory rule 1: internal physical-page release after the caller has verified the epoch gate.
// Releases unreachable whole dedicated pages back to the OS via `MADV_DONTNEED`. Does NOT call
// `mprotect(PROT_NONE)` or split write-watch ranges by default.
static void pub_release_pages_raw(uintptr_t addr, size_t size) {
    if (size == 0) return;
    if (pub_base == 0 || priv_base == 0) {
        fprintf(stderr, "leap: pub_release_pages called before publish arena init\n");
        abort();
    }
    size_t page_len = (size + 4095ULL) & ~4095ULL;
    if ((addr & 4095ULL) != 0 || addr < pub_base || addr + page_len < addr || addr + page_len > pub_end) {
        fprintf(stderr, "leap: pub_release_pages invalid range 0x%zx..0x%zx (pub 0x%zx..0x%zx)\n",
                (size_t)addr, (size_t)(addr + page_len), (size_t)pub_base, (size_t)pub_end);
        abort();
    }
    SlabState* st = (SlabState*)priv_base;
    if (st->debug_ret_prot_none) {
        leap_ww_retire_range(addr, page_len);
    }
    if (madvise((void*)addr, page_len, MADV_DONTNEED) != 0) {
        fprintf(stderr, "leap: pub_release_pages madvise(MADV_DONTNEED, 0x%zx, %zu) failed: %s\n",
                (size_t)addr, page_len, strerror(errno));
        abort();
    }
    if (st->debug_ret_prot_none) {
        if (mprotect((void*)addr, page_len, PROT_NONE) != 0) {
            fprintf(stderr, "leap: pub_release_pages mprotect(PROT_NONE, 0x%zx, %zu) failed: %s\n",
                    (size_t)addr, page_len, strerror(errno));
            abort();
        }
    }
    st->pub_released_bytes += page_len;
    if (addr >= pub_views_base) st->pub_views_released_bytes += page_len;
    else if (addr >= pub_inst_base) st->pub_inst_released_bytes += page_len;
    else if (addr >= pub_simp_base) st->pub_simp_released_bytes += page_len;
    else if (addr >= pub_eph_base) st->pub_eph_released_bytes += page_len;
    else if (addr >= pub_ded_base) st->pub_ded_released_bytes += page_len;
    if (st->census_enabled && st->census_rel_count < st->census_rel_cap) {
        st->census_rel[st->census_rel_count].start = addr;
        st->census_rel[st->census_rel_count].end = addr + page_len;
        st->census_rel_count++;
    }
}

// Memory rule 1: release unreachable whole dedicated pages in the dedicated-page publish region
// back to the OS via `MADV_DONTNEED`. Does NOT call `mprotect(PROT_NONE)` or split write-watch
// ranges by default, keeping the region a single VMA and single write-watch range (no `max_map_count`
// or `WW_MAX_RANGES` growth, and `MADV_DONTNEED` works on `PROT_READ` pages without THP collapse).
// Existing forked lanes retain their own page-table mappings of the old physical pages until exit.
void leap_allocator_pub_release_pages(uintptr_t addr, size_t size) {
    if (size == 0 || pub_pages_held) return;
    pub_release_pages_raw(addr, size);
}

// Final M1 generation-retirement hook (plan.md §4): called at every place a superseded published
// generation is replaced and removed from current lookup. Preserves backing storage for any older
// snapshot or live reader (forked lane in M1, active reader thread in M2a). When `dedicated_pages`
// is true for a page-aligned range exclusively owned by the retired generation and unreachable from
// all zygote roots, immediately releases the physical pages back to the OS in fork mode, or queues
// them for epoch-gated reclamation once every active reader thread is strictly newer than `publish_epoch`.
void leap_allocator_retire_published(uintptr_t addr, size_t size, bool dedicated_pages) {
    if (size == 0 || pub_base == 0 || priv_base == 0) return;
    if (addr < pub_base || addr >= pub_end) return;
    SlabState* st = (SlabState*)priv_base;
    st->pub_retired_generations++;
    st->pub_retired_bytes += size;
    if (!dedicated_pages) return;
    if (addr >= pub_ded_base && addr < pub_eph_base) {
        PubDedAlloc* e = pub_find_dedicated(st, addr);
        if (e != NULL && !e->released) {
            e->released = 1;
            if (!pub_shared_addr_space) {
                pub_release_pages_raw(e->start, e->page_len);
            } else {
                pub_ensure_deferred_meta(st);
                if (st->pending_ded_count < st->pending_ded_cap) {
                    st->pending_ded[st->pending_ded_count].start = e->start;
                    st->pending_ded[st->pending_ded_count].len = e->page_len;
                    st->pending_ded[st->pending_ded_count].retire_epoch = st->publish_epoch;
                    st->pending_ded_count++;
                    st->pending_reclaim_bytes += e->page_len;
                }
            }
        }
    } else if (addr >= pub_eph_base && addr < pub_simp_base) {
        pub_eph_retire(st, addr);
    }
}

size_t leap_allocator_pub_retired_generations(void) {
    if (priv_base == 0) return 0;
    return ((SlabState*)priv_base)->pub_retired_generations;
}

size_t leap_allocator_pub_retired_bytes(void) {
    if (priv_base == 0) return 0;
    return ((SlabState*)priv_base)->pub_retired_bytes;
}

// Unmap dead zygote stack frames below the current stack pointer before `fork()` so forked lanes
// do not take CoW faults on pages dirtied by earlier `restore_artifact` / `compute_constant` calls.
static void leap_trim_unused_stack(SlabState* st) {
    volatile char anchor = 0;
    uintptr_t sp = (uintptr_t)&anchor;
    if (st->stack_lo == 0 || sp < st->stack_lo || sp >= st->stack_hi) {
        pthread_attr_t attr;
        if (pthread_getattr_np(pthread_self(), &attr) == 0) {
            void* addr = NULL;
            size_t sz = 0;
            if (pthread_attr_getstack(&attr, &addr, &sz) == 0 && addr != NULL && sz >= (1ULL << 20)) {
                st->stack_lo = (uintptr_t)addr;
                st->stack_hi = st->stack_lo + sz;
            }
            pthread_attr_destroy(&attr);
        }
    }
    if (st->stack_lo != 0 && sp > st->stack_lo + 65536ULL) {
        uintptr_t hi = (sp - 65536ULL) & ~4095ULL;
        uintptr_t lo = st->stack_lo;
        if (hi > lo + (16ULL << 20)) {
            lo = hi - (16ULL << 20);
        }
        if (hi > lo) {
            (void)madvise((void*)lo, hi - lo, MADV_DONTNEED);
        }
    }
}

static void seal_sub_4k(uintptr_t* cursor, uintptr_t* committed, uintptr_t* sealed, uintptr_t limit) {
    (void)committed;
    if (*cursor != *sealed) {
        uintptr_t aligned = (*cursor + 4095ULL) & ~4095ULL;
        if (aligned > limit) aligned = limit;
        // Keep `[aligned, *committed)` writable (untouched pages have 0 RSS, and `write_watch`
        // excludes `[sealed, limit)` via `leap_allocator_pub_unsealed_tails`), avoiding per-fork
        // `mprotect` VMA splitting and preserving native 2 MiB THP faulting on first touch.
        *cursor = aligned;
        *sealed = aligned;
    }
}

static void seal_sub_huge(uintptr_t* cursor, uintptr_t* committed, uintptr_t* sealed, uintptr_t* collapsed, uintptr_t limit) {
    seal_sub_4k(cursor, committed, sealed, limit);
    const uintptr_t huge = 2ULL * 1024 * 1024;
    uintptr_t collapse_to = *sealed & ~(huge - 1ULL);
    for (uintptr_t chunk = *collapsed; chunk < collapse_to; chunk += huge) {
        (void)madvise((void*)chunk, huge, MADV_COLLAPSE);
    }
    if (collapse_to > *collapsed) *collapsed = collapse_to;
}

static void slab_advise_free_lists(uintptr_t base, bool force) {
    if (base == 0) return;
    SlabState* st = (SlabState*)base;
    if (!force && __atomic_load_n(&st->unadvised_free_bytes, __ATOMIC_RELAXED) < (8ULL << 20)) {
        return;
    }
    pthread_mutex_lock(&st->lock);
    if (force || st->unadvised_free_bytes >= (8ULL << 20)) {
        slab_advise_free_lists_locked(base, st, 4);
    }
    pthread_mutex_unlock(&st->lock);
}

static void pub_drain_reclaimable(SlabState* st, bool force) {
    if (st == NULL || pub_base == 0) return;
    uint64_t oldest = pub_shared_addr_space ? pub_load_oldest_reader_epoch() : UINT64_MAX;
    // In threaded mode, batch reclamation to avoid cross-CPU TLB shootdown IPIs on every dispatch
    // for tiny 4 KiB retirements; still drain whenever quiescent, >= 16 MiB pending, or every 32 seals.
    if (pub_shared_addr_space && !force && oldest != UINT64_MAX
        && st->pending_reclaim_bytes < (16ULL << 20) && (st->publish_epoch & 31ULL) != 0) {
        return;
    }
    // 1. Drain deferred `pub_ded` ranges whose retire_epoch < oldest.
    if (st->pending_ded != NULL && st->pending_ded_count > 0) {
        size_t keep = 0;
        for (size_t i = 0; i < st->pending_ded_count; i++) {
            PubPendingDed d = st->pending_ded[i];
            if (!pub_shared_addr_space || d.retire_epoch < oldest) {
                pub_release_pages_raw(d.start, d.len);
                if (st->pending_reclaim_bytes >= d.len) st->pending_reclaim_bytes -= d.len;
                else st->pending_reclaim_bytes = 0;
            } else {
                st->pending_ded[keep++] = d;
            }
        }
        st->pending_ded_count = keep;
    }
    // 2. Drain sealed `pub_eph` pages with live == 0 and retire_epoch < oldest.
    if (st->eph_page_live != NULL && st->eph_page_released != NULL) {
        size_t sealed_pgs = (size_t)((st->pub_eph_sealed - pub_eph_base) >> 12);
        if (sealed_pgs > st->eph_page_cap) sealed_pgs = st->eph_page_cap;
        size_t next_pending = sealed_pgs;
        size_t run_start = 0;
        bool in_run = false;
        for (size_t pg = st->eph_pending_from_pg; pg < sealed_pgs; pg++) {
            if (st->eph_page_live[pg] == 0 && !st->eph_page_released[pg]) {
                uint64_t rep = st->eph_page_retire_epoch != NULL ? st->eph_page_retire_epoch[pg] : 0;
                if (!pub_shared_addr_space || rep < oldest) {
                    st->eph_page_released[pg] = 1;
                    if (!in_run) { run_start = pg; in_run = true; }
                    if (st->pending_reclaim_bytes >= 4096ULL) st->pending_reclaim_bytes -= 4096ULL;
                    else st->pending_reclaim_bytes = 0;
                } else {
                    if (in_run) {
                        pub_release_pages_raw(pub_eph_base + ((uintptr_t)run_start << 12),
                                              (pg - run_start) << 12);
                        in_run = false;
                    }
                    if (pg < next_pending) next_pending = pg;
                }
            } else if (in_run) {
                pub_release_pages_raw(pub_eph_base + ((uintptr_t)run_start << 12),
                                      (pg - run_start) << 12);
                in_run = false;
            }
        }
        if (in_run) {
            pub_release_pages_raw(pub_eph_base + ((uintptr_t)run_start << 12),
                                  (sealed_pgs - run_start) << 12);
        }
        st->eph_pending_from_pg = next_pending;
        // Promote contiguous leading all-released prefix of `pub_eph` to `PROT_NONE` as one VMA
        // (zero VMA splitting, stale pointers SIGSEGV in zygote and future readers).
        size_t new_pn = st->eph_prot_none_pg;
        while (new_pn < sealed_pgs && st->eph_page_released[new_pn]) {
            new_pn++;
        }
        if (new_pn > st->eph_prot_none_pg) {
            if (!pub_pages_held || st->debug_ret_prot_none) {
                uintptr_t lo = pub_eph_base + ((uintptr_t)st->eph_prot_none_pg << 12);
                size_t len = (new_pn - st->eph_prot_none_pg) << 12;
                leap_ww_retire_range(lo, len);
                if (mprotect((void*)lo, len, PROT_NONE) != 0) {
                    fprintf(stderr, "leap: pub_eph mprotect(PROT_NONE, 0x%zx, %zu) failed: %s\n",
                            (size_t)lo, len, strerror(errno));
                    abort();
                }
            }
            st->eph_prot_none_pg = new_pn;
        }
    }
    // 3. Drain deferred bulk 2 MiB ranges (`pub_simp`, `pub_inst`, `pub_views`).
    if (st->pending_bulk_count > 0) {
        size_t keep = 0;
        for (size_t i = 0; i < st->pending_bulk_count; i++) {
            PubPendingBulk b = st->pending_bulk[i];
            if (!pub_shared_addr_space || b.retire_epoch < oldest) {
                size_t len = (size_t)(b.hi - b.lo);
                pub_release_pages_raw(b.lo, len);
                if (!pub_pages_held || st->debug_ret_prot_none) {
                    leap_ww_retire_range(b.lo, len);
                    if (mprotect((void*)b.lo, len, PROT_NONE) != 0) {
                        fprintf(stderr, "leap: pub bulk mprotect(PROT_NONE, 0x%zx, %zu) failed: %s\n",
                                (size_t)b.lo, len, strerror(errno));
                        abort();
                    }
                }
                uintptr_t* rel = b.kind == 0 ? &st->pub_simp_released_to
                    : (b.kind == 1 ? &st->pub_inst_released_to : &st->pub_views_released_to);
                if (b.hi > *rel) *rel = b.hi;
                if (st->pending_reclaim_bytes >= len) st->pending_reclaim_bytes -= len;
                else st->pending_reclaim_bytes = 0;
            } else {
                st->pending_bulk[keep++] = b;
            }
        }
        st->pending_bulk_count = keep;
    }
    // 4. In threads mode, batch-advise excess free chunks in `priv_arena` and `proc_arena` once >= 8 MiB accumulates.
    if (pub_shared_addr_space) {
        slab_advise_free_lists(priv_base, force);
        slab_advise_free_lists(proc_base, force);
    }
}

void leap_allocator_pub_drain_reclaimable(void) {
    if (priv_base == 0 || pub_base == 0) return;
    pub_drain_reclaimable((SlabState*)priv_base, true);
}

void leap_allocator_seal_publish_for_fork(void) {
    if (pub_base == 0 || priv_base == 0) return;
    SlabState* st = (SlabState*)priv_base;
    // Module threads have their own stacks; trimming the publisher's stack in threads mode only
    // fires cross-CPU TLB shootdown IPIs on every dispatch.
    if (!pub_pages_held) {
        leap_trim_unused_stack(st);
    }
    st->publish_epoch++;
    if (st->pub_cursor != st->pub_sealed) {
        uintptr_t aligned = (st->pub_cursor + 4095ULL) & ~4095ULL;
        if (aligned > pub_ded_base) aligned = pub_ded_base;
        st->pub_seal_slack_bytes += (aligned - st->pub_cursor);

        st->pub_cursor = aligned;
        st->pub_sealed = aligned;
        // Every 2 MiB chunk the seal completes in the dense region becomes a huge page, so that a
        // fork copies one page-table entry for it rather than 512. Because dedicated-page retirements
        // live in `[pub_ded_base, pub_end)`, every completed dense chunk collapses cleanly.
        const uintptr_t huge = 2ULL * 1024 * 1024;
        uintptr_t collapse_to = st->pub_sealed & ~(huge - 1ULL);
        for (uintptr_t chunk = st->pub_collapsed; chunk < collapse_to; chunk += huge) {
            (void)madvise((void*)chunk, huge, MADV_COLLAPSE);
        }
        if (collapse_to > st->pub_collapsed) st->pub_collapsed = collapse_to;
    }
    seal_sub_4k(&st->pub_ded_cursor, &st->pub_ded_committed, &st->pub_ded_sealed, pub_eph_base);
    seal_sub_4k(&st->pub_eph_cursor, &st->pub_eph_committed, &st->pub_eph_sealed, pub_simp_base);
    seal_sub_huge(&st->pub_simp_cursor, &st->pub_simp_committed, &st->pub_simp_sealed, &st->pub_simp_collapsed, pub_inst_base);
    seal_sub_huge(&st->pub_inst_cursor, &st->pub_inst_committed, &st->pub_inst_sealed, &st->pub_inst_collapsed, pub_views_base);
    seal_sub_huge(&st->pub_views_cursor, &st->pub_views_committed, &st->pub_views_sealed, &st->pub_views_collapsed, pub_end);
    pub_drain_reclaimable(st, false);
}

// Bulk release for 2 MiB-aligned huge-page sub-regions (`pub_simp`, `pub_inst`, `pub_views`):
// advances the cursor to the next 2 MiB boundary and releases `[lo, aligned_2m)` in whole 2 MiB
// units (`MADV_DONTNEED` + `PROT_NONE`) immediately in fork mode, or queues it for deferred
// epoch-gated release in shared-address-space mode (M2a).
static void pub_release_bulk_sub(
    SlabState* st, uintptr_t* cursor, uintptr_t* committed, uintptr_t* sealed,
    uintptr_t* collapsed, uintptr_t* pinned_to, uintptr_t* released_to, uintptr_t* queued_to,
    uintptr_t limit, uint8_t kind
) {
    if (!pub_shared_addr_space && st->pending_bulk_count > 0) {
        pub_drain_reclaimable(st, true);
    }
    const uintptr_t huge = 2ULL * 1024 * 1024;
    uintptr_t pin_2m = (*pinned_to + huge - 1ULL) & ~(huge - 1ULL);
    if (pin_2m > limit) pin_2m = limit;
    uintptr_t lo = *released_to > pin_2m ? *released_to : pin_2m;
    if (*queued_to > lo) lo = *queued_to;
    uintptr_t aligned = (*cursor + huge - 1ULL) & ~(huge - 1ULL);
    if (aligned > limit) aligned = limit;
    if (aligned <= lo) return;
    *cursor = aligned;
    if (*committed < aligned) *committed = aligned;
    if (*sealed < aligned) *sealed = aligned;
    if (*collapsed < aligned) *collapsed = aligned;
    size_t len = (size_t)(aligned - lo);
    if (pub_can_release_epoch(st->publish_epoch)) {
        pub_release_pages_raw(lo, len);
        if (!pub_pages_held || st->debug_ret_prot_none) {
            leap_ww_retire_range(lo, len);
            if (mprotect((void*)lo, len, PROT_NONE) != 0) {
                fprintf(stderr, "leap: pub bulk mprotect(PROT_NONE, 0x%zx, %zu) failed: %s\n",
                        (size_t)lo, len, strerror(errno));
                abort();
            }
        }
        *released_to = aligned;
        *queued_to = aligned;
    } else if (st->pending_bulk_count < 64) {
        st->pending_bulk[st->pending_bulk_count].lo = lo;
        st->pending_bulk[st->pending_bulk_count].hi = aligned;
        st->pending_bulk[st->pending_bulk_count].retire_epoch = st->publish_epoch;
        st->pending_bulk[st->pending_bulk_count].kind = kind;
        st->pending_bulk_count++;
        st->pending_reclaim_bytes += len;
        *queued_to = aligned;
    }
}

void leap_allocator_pub_release_simp(void) {
    if (priv_base == 0 || pub_simp_base == 0) return;
    SlabState* st = (SlabState*)priv_base;
    pub_release_bulk_sub(st, &st->pub_simp_cursor, &st->pub_simp_committed, &st->pub_simp_sealed,
                         &st->pub_simp_collapsed, &st->pub_simp_pinned_to, &st->pub_simp_released_to,
                         &st->pub_simp_queued_to, pub_inst_base, 0);
}

void leap_allocator_pub_release_inst(void) {
    if (priv_base == 0 || pub_inst_base == 0) return;
    SlabState* st = (SlabState*)priv_base;
    pub_release_bulk_sub(st, &st->pub_inst_cursor, &st->pub_inst_committed, &st->pub_inst_sealed,
                         &st->pub_inst_collapsed, &st->pub_inst_pinned_to, &st->pub_inst_released_to,
                         &st->pub_inst_queued_to, pub_views_base, 1);
}

void leap_allocator_pub_release_views(void) {
    if (priv_base == 0 || pub_views_base == 0) return;
    SlabState* st = (SlabState*)priv_base;
    pub_release_bulk_sub(st, &st->pub_views_cursor, &st->pub_views_committed, &st->pub_views_sealed,
                         &st->pub_views_collapsed, &st->pub_views_pinned_to, &st->pub_views_released_to,
                         &st->pub_views_queued_to, pub_end, 2);
}

// Pin current prefixes of bulk-reclaimable sub-regions (`pub_simp`, `pub_inst`, `pub_views`) when
// a zygote `CtxRef::Kept` clones `Info` for the lifetime of the process, without advancing cursors
// (zero virtual/physical alignment waste across repeated kept contexts).
void leap_allocator_pub_pin_bulk_regions(void) {
    if (priv_base == 0 || pub_simp_base == 0) return;
    SlabState* st = (SlabState*)priv_base;
    st->pub_bulk_pins++;
    if (st->pub_simp_cursor > st->pub_simp_pinned_to) st->pub_simp_pinned_to = st->pub_simp_cursor;
    if (st->pub_inst_cursor > st->pub_inst_pinned_to) st->pub_inst_pinned_to = st->pub_inst_cursor;
    if (st->pub_views_cursor > st->pub_views_pinned_to) st->pub_views_pinned_to = st->pub_views_cursor;
}

uint64_t leap_allocator_publish_epoch(void) {
    if (priv_base == 0) return 0;
    return ((SlabState*)priv_base)->publish_epoch;
}

uintptr_t leap_allocator_pub_base(void) { return pub_base; }
uintptr_t leap_allocator_pub_ded_base(void) { return pub_ded_base; }
size_t leap_allocator_pub_size(void) { return pub_end - pub_base; }

size_t leap_allocator_pub_used(void) {
    if (priv_base == 0 || pub_base == 0) return 0;
    SlabState* st = (SlabState*)priv_base;
    return (st->pub_cursor - pub_base)
         + (st->pub_ded_cursor - pub_ded_base)
         + (st->pub_eph_cursor - pub_eph_base)
         + (st->pub_simp_cursor - pub_simp_base)
         + (st->pub_inst_cursor - pub_inst_base)
         + (st->pub_views_cursor - pub_views_base);
}

size_t leap_allocator_pub_payload(void) {
    if (priv_base == 0 || pub_base == 0) return 0;
    return ((SlabState*)priv_base)->pub_payload_bytes;
}

size_t leap_allocator_pub_seal_slack(void) {
    if (priv_base == 0 || pub_base == 0) return 0;
    return ((SlabState*)priv_base)->pub_seal_slack_bytes;
}

size_t leap_allocator_pub_released(void) {
    if (priv_base == 0 || pub_base == 0) return 0;
    return ((SlabState*)priv_base)->pub_released_bytes;
}

typedef struct {
    size_t dense_used;
    size_t ded_used;
    size_t ded_released;
    size_t eph_used;
    size_t eph_live;
    size_t eph_released;
    size_t simp_used;
    size_t simp_released;
    size_t inst_used;
    size_t inst_released;
    size_t views_used;
    size_t views_released;
    size_t bulk_pins;
    size_t priv_small_live;
    size_t priv_small_chunks_bytes;
    size_t priv_large_bytes;
    size_t priv_large_by_owner[16];
} PubRegionStats;

void leap_allocator_pub_region_stats(PubRegionStats* out) {
    if (out == NULL) return;
    memset(out, 0, sizeof(*out));
    if (priv_base == 0 || pub_base == 0) return;
    SlabState* st = (SlabState*)priv_base;
    out->dense_used = st->pub_cursor - pub_base;
    out->ded_used = st->pub_ded_cursor - pub_ded_base;
    out->ded_released = st->pub_ded_released_bytes;
    out->eph_used = st->pub_eph_cursor - pub_eph_base;
    out->eph_live = st->pub_eph_live_bytes;
    out->eph_released = st->pub_eph_released_bytes;
    out->simp_used = st->pub_simp_cursor - pub_simp_base;
    out->simp_released = st->pub_simp_released_bytes;
    out->inst_used = st->pub_inst_cursor - pub_inst_base;
    out->inst_released = st->pub_inst_released_bytes;
    out->views_used = st->pub_views_cursor - pub_views_base;
    out->views_released = st->pub_views_released_bytes;
    out->bulk_pins = st->pub_bulk_pins;
    size_t start_idx = SLAB_STATE_BYTES >> 16;
    size_t end_idx = (st->cursor - priv_base) >> 16;
    for (size_t idx = start_idx; idx < end_idx; ) {
        uint8_t tag = st->chunk_tag[idx];
        if (tag < SLAB_NUM_SMALL) {
            out->priv_small_chunks_bytes += SLAB_CHUNK_BYTES;
            out->priv_small_live += (size_t)st->chunk_meta[idx].live * SLAB_SMALL_SIZES[tag];
            idx++;
        } else if (tag >= SLAB_LARGE_TAG && tag < SLAB_LARGE_TAG + SLAB_NUM_LARGE) {
            size_t chunks = 1ULL << (tag - SLAB_LARGE_TAG);
            size_t bytes = chunks << 16;
            out->priv_large_bytes += bytes;
            out->priv_large_by_owner[st->chunk_meta[idx].owner & 0xFu] += bytes;
            idx += chunks;
        } else {
            idx++;
        }
    }
}

size_t leap_allocator_priv_used(void) {
    if (priv_base == 0) return 0;
    return ((SlabState*)priv_base)->cursor - priv_base;
}

uintptr_t leap_allocator_pub_sealed(void) {
    if (priv_base == 0) return pub_base;
    return ((SlabState*)priv_base)->pub_sealed;
}

uintptr_t leap_allocator_pub_ded_sealed(void) {
    if (priv_base == 0) return pub_ded_base;
    return ((SlabState*)priv_base)->pub_ded_sealed;
}

size_t leap_allocator_register_append_region(uintptr_t start, uintptr_t end) {
    if (priv_base == 0 || end <= start) return 0;
    (void)madvise((void*)start, end - start, MADV_NOHUGEPAGE);
    SlabState* st = (SlabState*)priv_base;
    for (size_t i = 0; i < st->append_region_count; i++) {
        if (st->append_regions[i].start == 0 && st->append_regions[i].end == 0) {
            st->append_regions[i].start = start;
            st->append_regions[i].sealed_end = start;
            st->append_regions[i].end = end;
            return i + 1;
        }
    }
    if (st->append_region_count >= LEAP_MAX_APPEND_REGIONS) {
        fprintf(stderr, "leap: append_regions overflow (%u)\n", LEAP_MAX_APPEND_REGIONS);
        abort();
    }
    size_t idx = st->append_region_count++;
    st->append_regions[idx].start = start;
    st->append_regions[idx].sealed_end = start;
    st->append_regions[idx].end = end;
    return idx + 1;
}

void leap_allocator_advance_append_region(size_t handle, uintptr_t new_sealed_end) {
    if (priv_base == 0 || handle == 0) return;
    SlabState* st = (SlabState*)priv_base;
    size_t idx = handle - 1;
    if (idx >= st->append_region_count) return;
    AppendRegion* r = &st->append_regions[idx];
    if (new_sealed_end > r->sealed_end && new_sealed_end <= r->end) {
        r->sealed_end = new_sealed_end;
    }
}

void leap_allocator_unregister_append_region(size_t handle) {
    if (priv_base == 0 || handle == 0) return;
    SlabState* st = (SlabState*)priv_base;
    size_t idx = handle - 1;
    if (idx >= st->append_region_count) return;
    st->append_regions[idx].start = 0;
    st->append_regions[idx].sealed_end = 0;
    st->append_regions[idx].end = 0;
}

bool leap_allocator_overlaps_append_region(uintptr_t start, uintptr_t end) {
    if (priv_base == 0 || end <= start) return false;
    SlabState* st = (SlabState*)priv_base;
    for (size_t i = 0; i < st->append_region_count; i++) {
        AppendRegion r = st->append_regions[i];
        if (r.end > r.start && start < r.end && end > r.start) {
            return true;
        }
    }
    return false;
}

size_t leap_allocator_pub_unsealed_tails(uintptr_t* out_lo, uintptr_t* out_hi, size_t max) {
    if (priv_base == 0 || pub_base == 0 || out_lo == NULL || out_hi == NULL || max == 0) return 0;
    SlabState* st = (SlabState*)priv_base;
    size_t n = 0;
    uintptr_t los[6] = { st->pub_sealed, st->pub_ded_sealed, st->pub_eph_sealed, st->pub_simp_sealed, st->pub_inst_sealed, st->pub_views_sealed };
    uintptr_t his[6] = { pub_ded_base,   pub_eph_base,       pub_simp_base,      pub_inst_base,       pub_views_base,      pub_end };
    for (int i = 0; i < 6 && n < max; i++) {
        if (his[i] > los[i]) {
            out_lo[n] = los[i];
            out_hi[n] = his[i];
            n++;
        }
    }
    for (size_t i = 0; i < st->append_region_count && n < max; i++) {
        AppendRegion r = st->append_regions[i];
        if (r.end > r.sealed_end && r.end > r.start) {
            out_lo[n] = r.sealed_end;
            out_hi[n] = r.end;
            n++;
        }
    }
    return n;
}

uint8_t leap_allocator_mode(void) { return tls_mode; }
bool leap_allocator_in_publish(void) { return tls_mode >= 2 && tls_mode <= 7; }
uintptr_t leap_allocator_private_start(void) { return priv_base; }
uintptr_t leap_allocator_private_end(void) { return priv_end; }

// Return any auxiliary `MADV_DONTFORK` metadata mappings owned by the allocator (`ded_allocs`,
// `eph_allocs`, `eph_page_live`, `eph_page_released`, `census_log`, `census_rel`) so `write_watch`
// excludes them before arming `PROT_READ` across `fork()`.
size_t leap_allocator_dontfork_meta_ranges(uintptr_t* out_lo, uintptr_t* out_hi, size_t max) {
    if (priv_base == 0 || out_lo == NULL || out_hi == NULL || max == 0) return 0;
    SlabState* st = (SlabState*)priv_base;
    size_t n = 0;
    if (st->ded_allocs != NULL && st->ded_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->ded_allocs;
        out_lo[n] = lo;
        out_hi[n] = lo + st->ded_cap * sizeof(PubDedAlloc);
        n++;
    }
    if (st->eph_allocs != NULL && st->eph_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->eph_allocs;
        out_lo[n] = lo;
        out_hi[n] = lo + st->eph_cap * sizeof(PubEphAlloc);
        n++;
    }
    if (st->eph_page_live != NULL && st->eph_page_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->eph_page_live;
        out_lo[n] = lo;
        out_hi[n] = lo + st->eph_page_cap * sizeof(uint16_t);
        n++;
    }
    if (st->eph_page_released != NULL && st->eph_page_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->eph_page_released;
        out_lo[n] = lo;
        out_hi[n] = lo + st->eph_page_cap * sizeof(uint8_t);
        n++;
    }
    if (st->eph_page_retire_epoch != NULL && st->eph_page_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->eph_page_retire_epoch;
        out_lo[n] = lo;
        out_hi[n] = lo + st->eph_page_cap * sizeof(uint64_t);
        n++;
    }
    if (st->pending_ded != NULL && st->pending_ded_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->pending_ded;
        out_lo[n] = lo;
        out_hi[n] = lo + st->pending_ded_cap * sizeof(PubPendingDed);
        n++;
    }
    if (st->census_log != NULL && st->census_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->census_log;
        out_lo[n] = lo;
        out_hi[n] = lo + st->census_cap * sizeof(CensusAlloc);
        n++;
    }
    if (st->census_rel != NULL && st->census_rel_cap > 0 && n < max) {
        uintptr_t lo = (uintptr_t)st->census_rel;
        out_lo[n] = lo;
        out_hi[n] = lo + st->census_rel_cap * sizeof(CensusRelRange);
        n++;
    }
    return n;
}

void leap_allocator_set_zygote_default_private(void) {
    if (priv_base != 0 && tls_arena_base == 0) tls_mode = 1;
}

void leap_allocator_set_zygote_default_shared(void) {
    tls_mode = 0;
}

uint8_t leap_allocator_swap_private(void) {
    uint8_t prev = tls_mode;
    if (priv_base != 0 && tls_arena_base == 0) tls_mode = 1;
    return prev;
}

// Inside a scoped reclaimable publish sub-region (`4..=7`), inner `enter_zygote_shared()`
// inherits the enclosing sub-region so nested `Shared` / `AppendVec` / `FrozenMap` / `discr::Trie`
// allocations stay inside the reclaimable region rather than leaking into `pub_dense`.
uint8_t leap_allocator_swap_shared(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0 && tls_arena_base == 0 && !(prev >= 3 && prev <= 7)) tls_mode = 2;
    return prev;
}

uint8_t leap_allocator_swap_dense(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0 && tls_arena_base == 0) tls_mode = 2;
    return prev;
}

uint8_t leap_allocator_swap_dedicated_pages(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0 && tls_arena_base == 0 && !(prev >= 5 && prev <= 7)) tls_mode = 3;
    return prev;
}

uint8_t leap_allocator_swap_ephemeral(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0 && tls_arena_base == 0 && !(prev >= 5 && prev <= 7)) tls_mode = 4;
    return prev;
}

uint8_t leap_allocator_swap_simp(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0 && tls_arena_base == 0) tls_mode = 5;
    return prev;
}

uint8_t leap_allocator_swap_inst(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0 && tls_arena_base == 0) tls_mode = 6;
    return prev;
}

uint8_t leap_allocator_swap_views(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0 && tls_arena_base == 0) tls_mode = 7;
    return prev;
}

void leap_allocator_set_shared_addr_space(bool on) {
    pub_shared_addr_space = on ? 1 : 0;
    if (on && priv_base != 0) {
        pub_ensure_deferred_meta((SlabState*)priv_base);
    }
}

void leap_allocator_set_oldest_reader_epoch(uint64_t epoch) {
    __atomic_store_n(&pub_oldest_reader_epoch, epoch, __ATOMIC_RELEASE);
}

uint64_t leap_allocator_oldest_reader_epoch(void) {
    return pub_load_oldest_reader_epoch();
}

void leap_allocator_restore_mode(uint8_t prev) {
    tls_mode = prev;
}

void leap_allocator_before_fork(void) {}
void leap_allocator_after_fork_parent(void) {}

// In a forked child lane:
//   1. Reserve the pre-fork zygote-private `MADV_DONTFORK` VA range as `PROT_NONE` so no lane
//      mapping can reuse those addresses and any stale pointer faults immediately.
//   2. Create a fresh post-fork `lane_arena` (`SlabState`) for all lane allocations so neither the
//      main lane thread nor any spawned background thread (`Tracker`, `Task`) writes a single byte
//      into inherited mimalloc arenas or `_mi_page_map`.
void leap_allocator_after_fork(void) {
    uintptr_t old_priv_base = priv_base;
    uintptr_t old_priv_end = priv_end;
    priv_base = 0;
    priv_end = 0;
    pub_pages_held = false;
    proc_base = 0;
    proc_end = 0;
    tls_proc_heap_depth = 0;
    tls_mode = 0;
    if (old_priv_base != 0 && old_priv_end > old_priv_base) {
        size_t span = old_priv_end - old_priv_base;
        void* r = mmap((void*)old_priv_base, span, PROT_NONE,
                       MAP_PRIVATE | MAP_ANONYMOUS | MAP_FIXED_NOREPLACE | MAP_NORESERVE, -1, 0);
        if (r != (void*)old_priv_base) {
            fprintf(stderr, "leap: failed to reserve PROT_NONE guard over old priv_arena [%p..%p) (got %p)\n",
                    (void*)old_priv_base, (void*)old_priv_end, r);
            abort();
        }
    }
    static const size_t lane_sizes[] = {
        8ULL * 1024 * 1024 * 1024,
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    if (!slab_arena_init(lane_sizes, sizeof(lane_sizes) / sizeof(lane_sizes[0]), false, &lane_base, &lane_end)) {
        fprintf(stderr, "leap: failed to initialize post-fork lane arena\n");
        abort();
    }
}

void leap_allocator_join_fresh_heap(void) {
    if (priv_base != 0) {
        __atomic_store_n(&((SlabState*)priv_base)->multi_threaded, 1, __ATOMIC_RELEASE);
        tls_mode = 1;
    }
    if (lane_base != 0) {
        __atomic_store_n(&((SlabState*)lane_base)->multi_threaded, 1, __ATOMIC_RELEASE);
    }
}

// A module's arena: reserved, not committed.
bool leap_allocator_module_arena_new(uintptr_t* out_base, uintptr_t* out_end) {
    static const size_t sizes[] = {
        8ULL * 1024 * 1024 * 1024,
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
    };
    return slab_arena_init(sizes, sizeof(sizes) / sizeof(sizes[0]), false, out_base, out_end);
}

// The calling thread allocates from the module arena `[base, end)` until it leaves it.
void leap_allocator_module_arena_enter(uintptr_t base, uintptr_t end) {
    if (tls_arena_base != 0) {
        fprintf(stderr, "leap: a thread enters a module arena while in one\n");
        abort();
    }
    tls_arena_base = base;
    tls_arena_end = end;
    tls_last_arena_base = base;
    tls_last_arena_end = end;
    tls_mode = 0;
}

void leap_allocator_module_arena_set_mt(uintptr_t base) {
    if (base != 0) {
        __atomic_store_n(&((SlabState*)base)->multi_threaded, 1, __ATOMIC_RELEASE);
    }
}

void leap_allocator_module_arena_leave(void) {
    tls_arena_base = 0;
    tls_arena_end = 0;
}

// Reset a module arena no thread is in any more for reuse by the next module:
// keeps a 16 MiB warm data prefix to avoid `mmap`/`munmap` TLB shootdowns and minor page faults,
// and releases any excess pages beyond 16 MiB via `MADV_DONTNEED`.
void leap_allocator_module_arena_reset(uintptr_t base, uintptr_t end) {
    SlabState* st = (SlabState*)base;
    uintptr_t old_cursor = st->cursor;
    uintptr_t data_start = base + SLAB_STATE_BYTES;
    size_t end_idx = old_cursor > data_start
        ? (size_t)(((old_cursor - base) + SLAB_CHUNK_MASK) >> 16)
        : 48u;
    if (end_idx > SLAB_MAX_CHUNKS) end_idx = SLAB_MAX_CHUNKS;
    pthread_mutex_destroy(&st->lock);
    memset(st, 0, offsetof(SlabState, chunk_tag));
    if (end_idx > 48u) {
        memset(&st->chunk_tag[48], 0, end_idx - 48u);
        memset(&st->chunk_meta[48], 0, (end_idx - 48u) * sizeof(SmallChunkMeta));
    }
    pthread_mutex_init(&st->lock, NULL);
    st->cursor = data_start;
    uintptr_t warm_end = data_start + (1ULL << 20);
    if (old_cursor > warm_end) {
        uintptr_t hi = old_cursor > end ? end : old_cursor;
        (void)madvise((void*)warm_end, hi - warm_end, MADV_DONTNEED);
    }
}

// Unmap a module arena no thread is in any more.
void leap_allocator_module_arena_destroy(uintptr_t base, uintptr_t end) {
    if (munmap((void*)base, end - base) != 0) {
        fprintf(stderr, "leap: unmapping a module arena failed\n");
        abort();
    }
}

static void ensure_proc_arena(void) {
    if (__atomic_load_n(&proc_base, __ATOMIC_ACQUIRE) != 0) return;
    pthread_mutex_lock(&proc_init_lock);
    if (proc_base == 0) {
        static const size_t sizes[] = {
            2ULL * 1024 * 1024 * 1024,
            1ULL * 1024 * 1024 * 1024,
            512ULL * 1024 * 1024,
        };
        uintptr_t lo = 0, hi = 0;
        if (!slab_arena_init(sizes, sizeof(sizes) / sizeof(sizes[0]), false, &lo, &hi)) {
            fprintf(stderr, "leap: failed to initialize process-shared arena\n");
            abort();
        }
        // `proc_arena` is shared concurrently across the publisher and all module threads.
        ((SlabState*)lo)->multi_threaded = 1;
        __atomic_store_n(&proc_end, hi, __ATOMIC_RELEASE);
        __atomic_store_n(&proc_base, lo, __ATOMIC_RELEASE);
    }
    pthread_mutex_unlock(&proc_init_lock);
}

bool leap_allocator_proc_heap_enter(void) {
    // Fork builds and forked lanes do not use `proc_arena`; keep the guard a no-op there
    // so lanes never allocate or free into inherited zygote pages.
    if (!pub_pages_held && tls_arena_base == 0) return false;
    if (pub_pages_held && priv_base != 0) ensure_proc_arena();
    tls_proc_heap_depth++;
    return true;
}

void leap_allocator_proc_heap_leave(void) {
    if (tls_proc_heap_depth > 0) tls_proc_heap_depth--;
}

uintptr_t leap_allocator_module_arena_base(void) { return tls_arena_base; }

size_t leap_allocator_module_arena_used(uintptr_t base) {
    return ((SlabState*)base)->cursor - base;
}

// A module thread freeing what is not its own: a pointer of the publisher's private arena is a stale one.
// Reports where, with the stack (Rust), and aborts.
void leap_allocator_module_free_foreign_report(uintptr_t addr);

static void module_free_foreign(uintptr_t a) {
    if (priv_base != 0 && a >= priv_base && a < priv_end) {
        leap_allocator_module_free_foreign_report(a);
    }
}

static size_t slab_usable_size(uintptr_t base, uintptr_t end, uintptr_t addr) {
    if (base == 0 || addr < base + SLAB_STATE_BYTES || addr >= end) return 0;
    SlabState* st = (SlabState*)base;
    size_t idx = (addr - base) >> 16;
    uint8_t tag = st->chunk_tag[idx];
    if (tag < SLAB_NUM_SMALL) return SLAB_SMALL_SIZES[tag];
    if (tag >= SLAB_LARGE_TAG && tag < SLAB_LARGE_TAG + SLAB_NUM_LARGE) {
        return (1ULL << (tag - SLAB_LARGE_TAG)) << 16;
    }
    return 0;
}

void leap_allocator_collect_default_heap(bool force) {
    if (priv_base != 0 || lane_base != 0) return;
    mi_collect(force);
}

// Standard C allocator override: delegates to mimalloc before `freeze_base()`, to
// `priv_arena`/`pub_arena` inside a frozen zygote, and exclusively to `lane_arena` inside every
// forked lane so glibc (`setenv`, `pthread_create`, `fopen`, `dlopen`) and C FFI code write zero
// bytes to inherited mimalloc arenas, `_mi_page_map`, or `[heap]`.
void* malloc(size_t size) {
    if (__builtin_expect(tls_proc_heap_depth > 0, 0)) {
        return proc_base != 0 ? slab_alloc(proc_base, proc_end, "process", size, 16) : mi_malloc(size);
    }
    uintptr_t mb = tls_arena_base;
    if (__builtin_expect(mb != 0, 0)) {
        if (__builtin_expect(size <= 256, 1)) {
            void* p = slab_alloc_small_fast(mb, SLAB_CLASS_LUT16[(size + 7) >> 3]);
            if (__builtin_expect(p != NULL, 1)) return p;
        }
        return slab_alloc(mb, tls_arena_end, "module", size, 16);
    }
    uintptr_t lb = lane_base;
    if (__builtin_expect(lb != 0, 1)) {
        if (__builtin_expect(size <= 256, 1)) {
            void* p = slab_alloc_small_fast(lb, SLAB_CLASS_LUT16[(size + 7) >> 3]);
            if (__builtin_expect(p != NULL, 1)) return p;
        }
        return slab_alloc(lb, lane_end, "lane", size, 16);
    }
    if (priv_base != 0) {
        if (tls_mode >= 2 && tls_mode <= 7 && pub_base != 0) return leap_allocator_pub_alloc(size, 16);
        return slab_alloc(priv_base, priv_end, "zygote private", size, 16);
    }
    return mi_malloc(size);
}

void* calloc(size_t nmemb, size_t size) {
    if (nmemb != 0 && size > SIZE_MAX / nmemb) return NULL;
    size_t total = nmemb * size;
    if (tls_proc_heap_depth > 0) return proc_base != 0 ? slab_zalloc(proc_base, proc_end, "process", total, 16) : mi_calloc(nmemb, size);
    if (tls_arena_base != 0) return slab_zalloc(tls_arena_base, tls_arena_end, "module", total, 16);
    if (lane_base != 0) return slab_zalloc(lane_base, lane_end, "lane", total, 16);
    if (priv_base != 0) {
        if (tls_mode >= 2 && tls_mode <= 7 && pub_base != 0) {
            void* p = leap_allocator_pub_alloc(total, 16);
            if (p != NULL && total > 0) memset(p, 0, total);
            return p;
        }
        return slab_zalloc(priv_base, priv_end, "zygote private", total, 16);
    }
    return mi_calloc(nmemb, size);
}

// Retire a `pub_eph` or `pub_ded` buffer freed by `free`/`realloc` ONLY when it was allocated in
// the current unsealed epoch (`>= sealed`). Sealed pages from earlier epochs and all `pub_dense`
// allocations are untouched so `'static` aliases can never suffer UAF, while same-epoch `HashMap`/
// `Vec` growth reallocations no longer leak ghost `eph_page_live` counts or unretired `pub_ded` pages.
static inline void pub_retire_unsealed(SlabState* st, uintptr_t a) {
    if (a >= st->pub_eph_sealed && a < pub_simp_base) {
        pub_eph_retire(st, a);
    } else if (a >= st->pub_ded_sealed && a < pub_eph_base) {
        PubDedAlloc* e = pub_find_dedicated(st, a);
        if (e != NULL && !e->released) {
            e->released = 1;
            if (!pub_shared_addr_space) {
                leap_allocator_pub_release_pages(e->start, e->page_len);
            } else {
                // Allocated after the last seal: no reader thread can observe it. Queue for
                // batch reclamation (epoch 0 < any reader epoch) to avoid per-realloc TLB IPIs.
                pub_ensure_deferred_meta(st);
                if (st->pending_ded_count < st->pending_ded_cap) {
                    st->pending_ded[st->pending_ded_count].start = e->start;
                    st->pending_ded[st->pending_ded_count].len = e->page_len;
                    st->pending_ded[st->pending_ded_count].retire_epoch = 0;
                    st->pending_ded_count++;
                    st->pending_reclaim_bytes += e->page_len;
                }
            }
        }
    }
}

void free(void* ptr) {
    if (__builtin_expect(ptr == NULL, 0)) return;
    uintptr_t a = (uintptr_t)ptr;
    uintptr_t mb = tls_arena_base;
    if (__builtin_expect(mb != 0, 0)) {
        if (__builtin_expect(a >= mb + SLAB_STATE_BYTES && a < tls_arena_end, 1)) {
            if (__builtin_expect(slab_free_small_fast(mb, a), 1)) return;
            slab_free(mb, tls_arena_end, a);
        } else if (proc_base != 0 && a >= proc_base && a < proc_end) {
            slab_free(proc_base, proc_end, a);
        } else {
            module_free_foreign(a);
        }
        return;
    }
    if (__builtin_expect(proc_base != 0 && a >= proc_base && a < proc_end, 0)) {
        slab_free(proc_base, proc_end, a);
        return;
    }
    uintptr_t lb = lane_base;
    if (__builtin_expect(lb != 0, 1)) {
        if (__builtin_expect(a >= lb + SLAB_STATE_BYTES && a < lane_end, 1)) {
            if (__builtin_expect(slab_free_small_fast(lb, a), 1)) return;
            slab_free(lb, lane_end, a);
        }
        return;
    }
    if (priv_base != 0) {
        if (a >= priv_base && a < priv_end) {
            slab_free(priv_base, priv_end, a);
        } else if (pub_base != 0) {
            pub_retire_unsealed((SlabState*)priv_base, a);
        }
        return;
    }
    if (tls_last_arena_base != 0 && a >= tls_last_arena_base && a < tls_last_arena_end) return;
    if (pub_base != 0 && a >= pub_base && a < pub_end) return;
    mi_free(ptr);
}

void cfree(void* ptr) {
    free(ptr);
}

size_t malloc_usable_size(void* ptr) {
    if (ptr == NULL) return 0;
    uintptr_t a = (uintptr_t)ptr;
    if (proc_base != 0 && a >= proc_base && a < proc_end) {
        return slab_usable_size(proc_base, proc_end, a);
    }
    if (tls_arena_base != 0 && a >= tls_arena_base && a < tls_arena_end) {
        return slab_usable_size(tls_arena_base, tls_arena_end, a);
    }
    if (lane_base != 0 && a >= lane_base && a < lane_end) {
        return slab_usable_size(lane_base, lane_end, a);
    }
    if (priv_base != 0 && a >= priv_base && a < priv_end) {
        return slab_usable_size(priv_base, priv_end, a);
    }
    if (pub_base != 0 && a >= pub_base && a < pub_end) {
        if ((a & 4095ULL) == 0) return 0;
        return ((const size_t*)a)[-1];
    }
    return mi_usable_size(ptr);
}

void* realloc(void* ptr, size_t new_size) {
    if (ptr == NULL) return malloc(new_size);
    if (new_size == 0) {
        free(ptr);
        return NULL;
    }
    if (__builtin_expect(tls_proc_heap_depth > 0, 0)) {
        if (proc_base != 0) {
            size_t old_size = malloc_usable_size(ptr);
            return slab_realloc(proc_base, proc_end, "process", ptr, old_size, new_size, 16);
        }
        return mi_realloc(ptr, new_size);
    }
    uintptr_t mb = tls_arena_base;
    if (__builtin_expect(mb != 0, 0)) {
        uintptr_t a = (uintptr_t)ptr;
        if (__builtin_expect(a >= mb + SLAB_STATE_BYTES && a < tls_arena_end, 1)) {
            SlabState* st = (SlabState*)mb;
            uint8_t tag = st->chunk_tag[(a - mb) >> 16];
            size_t cap = 0;
            if (tag < SLAB_NUM_SMALL) {
                cap = SLAB_SMALL_SIZES[tag];
            } else if (tag >= SLAB_LARGE_TAG && tag < SLAB_LARGE_TAG + SLAB_NUM_LARGE) {
                cap = (1ULL << (tag - SLAB_LARGE_TAG)) << 16;
            }
            if (__builtin_expect(new_size <= cap, 1)) {
                return ptr;
            }
            void* out = (new_size <= 256) ? slab_alloc_small_fast(mb, SLAB_CLASS_LUT16[(new_size + 7) >> 3]) : NULL;
            if (out == NULL) out = slab_alloc(mb, tls_arena_end, "module", new_size, 16);
            if (cap > 0) memcpy(out, ptr, cap);
            if (!slab_free_small_fast(mb, a)) slab_free(mb, tls_arena_end, a);
            return out;
        }
        if (!(proc_base != 0 && a >= proc_base && a < proc_end)) module_free_foreign(a);
        size_t old_size = malloc_usable_size(ptr);
        return slab_realloc(mb, tls_arena_end, "module", ptr, old_size, new_size, 16);
    }
    uintptr_t lb = lane_base;
    if (__builtin_expect(lb != 0, 1)) {
        uintptr_t a = (uintptr_t)ptr;
        if (__builtin_expect(a >= lb + SLAB_STATE_BYTES && a < lane_end, 1)) {
            SlabState* st = (SlabState*)lb;
            uint8_t tag = st->chunk_tag[(a - lb) >> 16];
            size_t cap = 0;
            if (tag < SLAB_NUM_SMALL) {
                cap = SLAB_SMALL_SIZES[tag];
            } else if (tag >= SLAB_LARGE_TAG && tag < SLAB_LARGE_TAG + SLAB_NUM_LARGE) {
                cap = (1ULL << (tag - SLAB_LARGE_TAG)) << 16;
            }
            if (__builtin_expect(new_size <= cap, 1)) {
                return ptr;
            }
            void* out = (new_size <= 256) ? slab_alloc_small_fast(lb, SLAB_CLASS_LUT16[(new_size + 7) >> 3]) : NULL;
            if (out == NULL) out = slab_alloc(lb, lane_end, "lane", new_size, 16);
            if (cap > 0) memcpy(out, ptr, cap);
            if (!slab_free_small_fast(lb, a)) slab_free(lb, lane_end, a);
            return out;
        }
        size_t old_size = malloc_usable_size(ptr);
        return slab_realloc(lb, lane_end, "lane", ptr, old_size, new_size, 16);
    }
    if (priv_base != 0) {
        size_t old_size = malloc_usable_size(ptr);
        if (tls_mode >= 2 && tls_mode <= 7 && pub_base != 0) {
            void* out = leap_allocator_pub_alloc(new_size, 16);
            size_t copy = old_size < new_size ? old_size : new_size;
            if (copy > 0) memcpy(out, ptr, copy);
            uintptr_t a = (uintptr_t)ptr;
            if (a >= priv_base && a < priv_end) {
                slab_free(priv_base, priv_end, a);
            } else {
                pub_retire_unsealed((SlabState*)priv_base, a);
            }
            return out;
        }
        return slab_realloc(priv_base, priv_end, "zygote private", ptr, old_size, new_size, 16);
    }
    return mi_realloc(ptr, new_size);
}

void* reallocarray(void* ptr, size_t nmemb, size_t size) {
    if (nmemb != 0 && size > SIZE_MAX / nmemb) {
        errno = ENOMEM;
        return NULL;
    }
    return realloc(ptr, nmemb * size);
}

int posix_memalign(void** memptr, size_t alignment, size_t size) {
    if (alignment < sizeof(void*) || (alignment & (alignment - 1)) != 0) return EINVAL;
    if (tls_proc_heap_depth > 0) {
        if (proc_base != 0) {
            *memptr = slab_alloc(proc_base, proc_end, "process", size, alignment);
            return 0;
        }
        return mi_posix_memalign(memptr, alignment, size);
    }
    if (tls_arena_base != 0) {
        *memptr = slab_alloc(tls_arena_base, tls_arena_end, "module", size, alignment);
        return 0;
    }
    if (lane_base != 0) {
        *memptr = slab_alloc(lane_base, lane_end, "lane", size, alignment);
        return 0;
    }
    if (priv_base != 0) {
        if (tls_mode >= 2 && tls_mode <= 7 && pub_base != 0) {
            *memptr = leap_allocator_pub_alloc(size, alignment);
            return 0;
        }
        *memptr = slab_alloc(priv_base, priv_end, "zygote private", size, alignment);
        return 0;
    }
    return mi_posix_memalign(memptr, alignment, size);
}

void* aligned_alloc(size_t alignment, size_t size) {
    if (alignment == 0 || (alignment & (alignment - 1)) != 0) return NULL;
    if (tls_proc_heap_depth > 0) return proc_base != 0 ? slab_alloc(proc_base, proc_end, "process", size, alignment) : mi_aligned_alloc(alignment, size);
    if (tls_arena_base != 0) return slab_alloc(tls_arena_base, tls_arena_end, "module", size, alignment);
    if (lane_base != 0) return slab_alloc(lane_base, lane_end, "lane", size, alignment);
    if (priv_base != 0) {
        if (tls_mode >= 2 && tls_mode <= 7 && pub_base != 0) return leap_allocator_pub_alloc(size, alignment);
        return slab_alloc(priv_base, priv_end, "zygote private", size, alignment);
    }
    return mi_aligned_alloc(alignment, size);
}

void* memalign(size_t alignment, size_t size) {
    return aligned_alloc(alignment, size);
}

void* valloc(size_t size) {
    return aligned_alloc(4096, size);
}

void* pvalloc(size_t size) {
    size_t rounded = (size + 4095ULL) & ~4095ULL;
    return aligned_alloc(4096, rounded == 0 ? 4096 : rounded);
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

typedef struct {
    void (*entry)(uintptr_t);
    uintptr_t arg;
} leap_raw_thread_args_t;

static void* leap_raw_thread_start(void* p) {
    leap_raw_thread_args_t args = *(leap_raw_thread_args_t*)p;
    free(p);
    args.entry(args.arg);
    return NULL;
}

// Spawn a raw pthread without Rust std's `Thread::new::thread_start` (which registers/unregisters
// guard pages in a pre-freeze global `GUARD_PAGE_RANGES` Vec in `[anon:mimalloc]`).
// Returns a non-zero handle on success (pthread_t when joinable, 1 when detached), or 0 on error.
uintptr_t leap_allocator_spawn_raw_thread(void (*entry)(uintptr_t), uintptr_t arg, size_t stack_size, bool detached) {
    if (priv_base != 0) {
        __atomic_store_n(&((SlabState*)priv_base)->multi_threaded, 1, __ATOMIC_RELEASE);
    }
    if (lane_base != 0) {
        __atomic_store_n(&((SlabState*)lane_base)->multi_threaded, 1, __ATOMIC_RELEASE);
    }
    leap_raw_thread_args_t* p = (leap_raw_thread_args_t*)malloc(sizeof(*p));
    if (!p) return 0;
    p->entry = entry;
    p->arg = arg;
    pthread_attr_t attr;
    if (pthread_attr_init(&attr) != 0) {
        free(p);
        return 0;
    }
    if (stack_size > 0) {
        size_t min_sz = 16384;
#ifdef PTHREAD_STACK_MIN
        if ((size_t)PTHREAD_STACK_MIN > min_sz) min_sz = (size_t)PTHREAD_STACK_MIN;
#endif
        if (stack_size < min_sz) stack_size = min_sz;
        (void)pthread_attr_setstacksize(&attr, stack_size);
    }
    if (detached) {
        (void)pthread_attr_setdetachstate(&attr, PTHREAD_CREATE_DETACHED);
    }
    pthread_t tid = 0;
    int rc = pthread_create(&tid, &attr, leap_raw_thread_start, p);
    pthread_attr_destroy(&attr);
    if (rc != 0) {
        free(p);
        return 0;
    }
    return detached ? (uintptr_t)1 : (uintptr_t)tid;
}

void leap_allocator_join_raw_thread(uintptr_t handle) {
    if (handle == 0) return;
    (void)pthread_join((pthread_t)handle, NULL);
}

void leap_allocator_test_write_u64(uintptr_t addr, uint64_t val) {
    *(volatile uint64_t*)addr = val;
}

uint64_t leap_allocator_test_read_u64(uintptr_t addr) {
    return *(const volatile uint64_t*)addr;
}

// ---------------------------------------------------------------------------
// Zygote byte census (`LEAP_PUB_CENSUS`, plan.md §4):
// Accounts for publish-arena address space vs resident pages, root reachability,
// live/mixed/dead whole 4 KiB pages, per-owner attribution, active-lane retention,
// and cgroup reconciliation. Zero overhead when `LEAP_PUB_CENSUS` is unset.
// ---------------------------------------------------------------------------

uint16_t leap_allocator_pub_swap_owner(uint8_t owner) {
    if (priv_base == 0) return 0;
    SlabState* st = (SlabState*)priv_base;
    uint16_t prev = st->pub_owner;
    st->pub_owner = (uint16_t)((prev & 0xFF00u) | (uint16_t)owner);
    return prev;
}

uint16_t leap_allocator_pub_or_kind(uint8_t kind_flag) {
    if (priv_base == 0) return 0;
    SlabState* st = (SlabState*)priv_base;
    uint16_t prev = st->pub_owner;
    st->pub_owner = (uint16_t)(prev | ((uint16_t)kind_flag << 8));
    return prev;
}

void leap_allocator_pub_restore_owner(uint16_t prev) {
    if (priv_base == 0) return;
    ((SlabState*)priv_base)->pub_owner = prev;
}

static size_t census_mincore_bytes(uintptr_t start, uintptr_t end) {
    if (end <= start) return 0;
    uintptr_t lo = start & ~4095ULL;
    uintptr_t hi = (end + 4095ULL) & ~4095ULL;
    unsigned char vec[1024];
    size_t res = 0;
    for (uintptr_t p = lo; p < hi; p += 1024ULL * 4096ULL) {
        size_t chunk = (hi - p) > (1024ULL * 4096ULL) ? (1024ULL * 4096ULL) : (hi - p);
        size_t npg = chunk >> 12;
        if (mincore((void*)p, chunk, vec) == 0) {
            for (size_t i = 0; i < npg; i++) {
                if (vec[i] & 1u) res += 4096ULL;
            }
        }
    }
    return res;
}

typedef struct {
    uint64_t rss;
    uint64_t pss;
    uint64_t anon;
    uint64_t priv_dirty;
    uint64_t shared_clean;
    uint64_t shared_dirty;
} SmapsRollup;

static bool read_smaps_rollup(const char* path, SmapsRollup* out) {
    memset(out, 0, sizeof(*out));
    FILE* f = fopen(path, "r");
    if (!f) return false;
    char line[256];
    while (fgets(line, sizeof(line), f)) {
        unsigned long long v = 0;
        if (sscanf(line, "Rss: %llu kB", &v) == 1) out->rss = v * 1024ULL;
        else if (sscanf(line, "Pss: %llu kB", &v) == 1) out->pss = v * 1024ULL;
        else if (sscanf(line, "Anonymous: %llu kB", &v) == 1) out->anon = v * 1024ULL;
        else if (sscanf(line, "Private_Dirty: %llu kB", &v) == 1) out->priv_dirty = v * 1024ULL;
        else if (sscanf(line, "Shared_Clean: %llu kB", &v) == 1) out->shared_clean = v * 1024ULL;
        else if (sscanf(line, "Shared_Dirty: %llu kB", &v) == 1) out->shared_dirty = v * 1024ULL;
    }
    fclose(f);
    return true;
}

typedef struct {
    uint64_t anon;
    uint64_t file;
    uint64_t shmem;
    uint64_t kernel;
    uint64_t slab;
} CgroupStat;

static bool read_cgroup_stat(CgroupStat* out) {
    memset(out, 0, sizeof(*out));
    FILE* cf = fopen("/proc/self/cgroup", "r");
    if (!cf) return false;
    char line[512];
    char rel[512] = "";
    while (fgets(line, sizeof(line), cf)) {
        char* p = strchr(line, ':');
        if (!p) continue;
        p = strchr(p + 1, ':');
        if (!p) continue;
        p++;
        size_t len = strlen(p);
        while (len > 0 && (p[len - 1] == '\n' || p[len - 1] == '\r')) p[--len] = '\0';
        snprintf(rel, sizeof(rel), "%s", p);
        break;
    }
    fclose(cf);
    if (rel[0] == '\0') return false;
    char path[640];
    snprintf(path, sizeof(path), "/sys/fs/cgroup%s/memory.stat", rel);
    FILE* f = fopen(path, "r");
    if (!f) return false;
    while (fgets(line, sizeof(line), f)) {
        unsigned long long v = 0;
        if (sscanf(line, "anon %llu", &v) == 1) out->anon = v;
        else if (sscanf(line, "file %llu", &v) == 1) out->file = v;
        else if (sscanf(line, "shmem %llu", &v) == 1) out->shmem = v;
        else if (sscanf(line, "kernel %llu", &v) == 1) out->kernel = v;
        else if (sscanf(line, "slab %llu", &v) == 1) out->slab = v;
    }
    fclose(f);
    return true;
}

static int census_alloc_cmp(const void* a, const void* b) {
    uint32_t oa = ((const CensusAlloc*)a)->off_div8;
    uint32_t ob = ((const CensusAlloc*)b)->off_div8;
    return (oa > ob) - (oa < ob);
}

typedef struct {
    uintptr_t lo[6];
    uintptr_t cur[6];
    uintptr_t com[6];
    size_t pg_off[6];
    size_t n_pg[6];
    size_t total_pages;
} CensusRegions;

static inline bool census_in_pub(uintptr_t addr, const CensusRegions* rg) {
    for (int i = 0; i < 6; i++) {
        if (addr >= rg->lo[i] && addr < rg->cur[i]) return true;
    }
    return false;
}

static inline int64_t census_page_idx(uintptr_t addr, const CensusRegions* rg) {
    for (int i = 0; i < 6; i++) {
        if (addr >= rg->lo[i] && addr < rg->cur[i]) {
            return (int64_t)(rg->pg_off[i] + ((addr - rg->lo[i]) >> 12));
        }
    }
    return -1;
}

static inline uintptr_t census_page_addr(size_t pg, const CensusRegions* rg) {
    for (int i = 0; i < 6; i++) {
        if (pg >= rg->pg_off[i] && pg < rg->pg_off[i] + rg->n_pg[i]) {
            return rg->lo[i] + ((pg - rg->pg_off[i]) << 12);
        }
    }
    return pub_base;
}

static int64_t census_find_alloc(const CensusAlloc* arr, size_t n, uintptr_t addr) {
    if (n == 0 || addr < pub_base) return -1;
    uint64_t off_div8 = (uint64_t)(addr - pub_base) >> 3;
    if (off_div8 > UINT32_MAX) return -1;
    size_t lo = 0, hi = n;
    while (lo < hi) {
        size_t mid = lo + ((hi - lo) >> 1);
        if ((uint64_t)arr[mid].off_div8 <= off_div8) {
            lo = mid + 1;
        } else {
            hi = mid;
        }
    }
    if (lo == 0) return -1;
    size_t idx = lo - 1;
    uintptr_t p = pub_base + ((uintptr_t)arr[idx].off_div8 << 3);
    if (addr >= p && addr < p + (uintptr_t)arr[idx].size) {
        return (int64_t)idx;
    }
    return -1;
}

static void census_scan_range(uintptr_t lo, uintptr_t hi, const CensusRegions* rg,
                              const CensusAlloc* arr, size_t n,
                              const uint8_t* pg_rel, size_t n_pages,
                              uint8_t* live, uint32_t* queue, size_t* qtail,
                              uint8_t mark_val, uint64_t* scanned_res_bytes, uint64_t* hits) {
    if (hi <= lo) return;
    uintptr_t p_lo = lo & ~4095ULL;
    uintptr_t p_hi = (hi + 4095ULL) & ~4095ULL;
    unsigned char vec[1024];
    for (uintptr_t base = p_lo; base < p_hi; base += 1024ULL * 4096ULL) {
        size_t chunk = (p_hi - base) > (1024ULL * 4096ULL) ? (1024ULL * 4096ULL) : (p_hi - base);
        size_t npg = chunk >> 12;
        if (mincore((void*)base, chunk, vec) != 0) continue;
        for (size_t i = 0; i < npg; i++) {
            if (!(vec[i] & 1u)) continue;
            uintptr_t pg_start = base + (i << 12);
            uintptr_t pg_end = pg_start + 4096ULL;
            if (pg_start < lo) pg_start = lo;
            if (pg_end > hi) pg_end = hi;
            uintptr_t w = (pg_start + 7ULL) & ~7ULL;
            uintptr_t w_end = pg_end & ~7ULL;
            if (w_end > w) *scanned_res_bytes += (uint64_t)(w_end - w);
            for (; w < w_end; w += 8) {
                uintptr_t val = *(const uintptr_t*)w;
                if (census_in_pub(val, rg)) {
                    int64_t idx = census_find_alloc(arr, n, val);
                    if (idx >= 0 && live[idx] == 0) {
                        uintptr_t ap = pub_base + ((uintptr_t)arr[idx].off_div8 << 3);
                        int64_t apg = census_page_idx(ap, rg);
                        if (apg >= 0 && (size_t)apg < n_pages && pg_rel[apg]) continue;
                        live[idx] = mark_val;
                        queue[(*qtail)++] = (uint32_t)idx;
                        (*hits)++;
                    }
                }
            }
        }
    }
}

void leap_allocator_pub_census_run(
    const char* out_path,
    const char* phase,
    uint64_t installed,
    uint64_t forks,
    const int32_t* active_pids,
    size_t n_active_pids,
    bool do_reachability
) {
    if (out_path == NULL || pub_base == 0 || priv_base == 0) return;
    uint8_t saved_mode = tls_mode;
    tls_mode = 1; // Keep all diagnostic stdio/scratch off pub_arena.
    SlabState* st = (SlabState*)priv_base;

    CensusRegions rg;
    rg.lo[0] = pub_base;       rg.cur[0] = st->pub_cursor;       rg.com[0] = st->pub_committed;
    rg.lo[1] = pub_ded_base;   rg.cur[1] = st->pub_ded_cursor;   rg.com[1] = st->pub_ded_committed;
    rg.lo[2] = pub_eph_base;   rg.cur[2] = st->pub_eph_cursor;   rg.com[2] = st->pub_eph_committed;
    rg.lo[3] = pub_simp_base;  rg.cur[3] = st->pub_simp_cursor;  rg.com[3] = st->pub_simp_committed;
    rg.lo[4] = pub_inst_base;  rg.cur[4] = st->pub_inst_cursor;  rg.com[4] = st->pub_inst_committed;
    rg.lo[5] = pub_views_base; rg.cur[5] = st->pub_views_cursor; rg.com[5] = st->pub_views_committed;
    size_t cursor_bytes = 0, committed_bytes = 0, pub_res_bytes = 0;
    rg.total_pages = 0;
    for (int i = 0; i < 6; i++) {
        size_t cb = (size_t)(rg.cur[i] - rg.lo[i]);
        cursor_bytes += cb;
        committed_bytes += (size_t)(rg.com[i] - rg.lo[i]);
        pub_res_bytes += census_mincore_bytes(rg.lo[i], rg.com[i]);
        rg.pg_off[i] = rg.total_pages;
        rg.n_pg[i] = (cb + 4095ULL) >> 12;
        rg.total_pages += rg.n_pg[i];
    }
    size_t payload_bytes = st->pub_payload_bytes;
    size_t seal_slack_bytes = st->pub_seal_slack_bytes;
    size_t hdr_align_bytes = cursor_bytes > (payload_bytes + seal_slack_bytes)
                                 ? (cursor_bytes - payload_bytes - seal_slack_bytes)
                                 : 0;
    size_t released_bytes = st->pub_released_bytes;
    size_t priv_cur_bytes = (size_t)(st->cursor - priv_base);
    size_t priv_res_bytes = census_mincore_bytes(priv_base, st->cursor);
    size_t census_diag_res = 0;
    if (st->census_log) {
        census_diag_res += census_mincore_bytes((uintptr_t)st->census_log,
            (uintptr_t)st->census_log + st->census_count * sizeof(CensusAlloc));
    }
    if (st->census_rel) {
        census_diag_res += census_mincore_bytes((uintptr_t)st->census_rel,
            (uintptr_t)st->census_rel + st->census_rel_count * sizeof(CensusRelRange));
    }

    SmapsRollup zroll;
    read_smaps_rollup("/proc/self/smaps_rollup", &zroll);
    CgroupStat cg;
    read_cgroup_stat(&cg);

    // Group zygote /proc/self/smaps by mapping category.
    // 0=pub, 1=priv, 2=census_diag, 3=base_anon, 4=dso_data, 5=stacks, 6=file_mapped, 7=other
    uint64_t cat_rss[8] = {0}, cat_pss[8] = {0}, cat_anon[8] = {0};
    uintptr_t log_lo = (uintptr_t)st->census_log;
    uintptr_t log_hi = log_lo + (st->census_log ? st->census_cap * sizeof(CensusAlloc) : 0);
    uintptr_t rel_lo = (uintptr_t)st->census_rel;
    uintptr_t rel_hi = rel_lo + (st->census_rel ? st->census_rel_cap * sizeof(CensusRelRange) : 0);
    {
        FILE* sf = fopen("/proc/self/smaps", "r");
        if (sf) {
            char line[512];
            int cat = 7;
            while (fgets(line, sizeof(line), sf)) {
                unsigned long long a = 0, b = 0;
                char perms[8] = "";
                char pathbuf[256] = "";
                int matched = sscanf(line, "%llx-%llx %7s %*s %*s %*s %255[^\n]", &a, &b, perms, pathbuf);
                if (matched >= 3 && strchr(line, '-') && line[0] != ' ' && line[0] != '\t' &&
                    ((line[0] >= '0' && line[0] <= '9') || (line[0] >= 'a' && line[0] <= 'f'))) {
                    uintptr_t lo = (uintptr_t)a, hi = (uintptr_t)b;
                    char* name = pathbuf;
                    while (*name == ' ' || *name == '\t') name++;
                    if (lo >= pub_base && hi <= pub_end) cat = 0;
                    else if (lo >= priv_base && hi <= priv_end) cat = 1;
                    else if ((log_lo && lo >= log_lo && hi <= log_hi) || (rel_lo && lo >= rel_lo && hi <= rel_hi)) cat = 2;
                    else if (strncmp(name, "[stack", 6) == 0 || (st->stack_lo && lo == st->stack_lo && hi == st->stack_hi)) cat = 5;
                    else if (name[0] == '\0' || strcmp(name, "[heap]") == 0 || strstr(name, "mimalloc") != NULL) cat = 3;
                    else if (strchr(perms, 'w') && (strstr(name, "leap-elab") || strstr(name, ".so") || strstr(name, "ld-linux"))) cat = 4;
                    else if (name[0] == '/') cat = 6;
                    else cat = 7;
                    continue;
                }
                unsigned long long v = 0;
                if (sscanf(line, "Rss: %llu kB", &v) == 1) cat_rss[cat] += v * 1024ULL;
                else if (sscanf(line, "Pss: %llu kB", &v) == 1) cat_pss[cat] += v * 1024ULL;
                else if (sscanf(line, "Anonymous: %llu kB", &v) == 1) cat_anon[cat] += v * 1024ULL;
            }
            fclose(sf);
        }
    }

    // Active lanes smaps_rollup + retired pub_arena ranges held by lanes.
    size_t live_lanes = 0;
    uint64_t l_rss = 0, l_pss = 0, l_anon = 0, l_pd = 0, l_sc = 0, l_sd = 0, l_ret_rss = 0, l_ret_pss = 0;
    for (size_t i = 0; i < n_active_pids; i++) {
        char pbuf[128];
        SmapsRollup lr;
        snprintf(pbuf, sizeof(pbuf), "/proc/%d/smaps_rollup", active_pids[i]);
        if (!read_smaps_rollup(pbuf, &lr)) continue;
        live_lanes++;
        l_rss += lr.rss; l_pss += lr.pss; l_anon += lr.anon;
        l_pd += lr.priv_dirty; l_sc += lr.shared_clean; l_sd += lr.shared_dirty;
        if (st->census_rel_count > 0 && st->census_rel) {
            snprintf(pbuf, sizeof(pbuf), "/proc/%d/smaps", active_pids[i]);
            FILE* lf = fopen(pbuf, "r");
            if (lf) {
                char line[512];
                bool in_ret = false;
                while (fgets(line, sizeof(line), lf)) {
                    unsigned long long a = 0, b = 0;
                    if (sscanf(line, "%llx-%llx ", &a, &b) == 2 && strchr(line, '-')) {
                        in_ret = false;
                        uintptr_t lo = (uintptr_t)a, hi = (uintptr_t)b;
                        if (lo < pub_end && hi > pub_base) {
                            for (size_t r = 0; r < st->census_rel_count; r++) {
                                if (lo < st->census_rel[r].end && hi > st->census_rel[r].start) {
                                    in_ret = true;
                                    break;
                                }
                            }
                        }
                        continue;
                    }
                    if (!in_ret) continue;
                    unsigned long long v = 0;
                    if (sscanf(line, "Rss: %llu kB", &v) == 1) l_ret_rss += v * 1024ULL;
                    else if (sscanf(line, "Pss: %llu kB", &v) == 1) l_ret_pss += v * 1024ULL;
                }
                fclose(lf);
            }
        }
    }

    // Optional reachability + 4 KiB page classification + per-owner census.
    bool did_reach = false;
    uint64_t root_regions = 0, root_res_bytes = 0, root_hits = 0, priv_hits = 0;
    uint64_t live_allocs = 0, live_bytes = 0, priv_only_allocs = 0, priv_only_bytes = 0;
    uint64_t dead_allocs = 0, dead_bytes = 0;
    uint64_t n_pages = (uint64_t)rg.total_pages;
    uint64_t pg_cnt_live_only = 0, pg_cnt_mixed = 0, pg_cnt_dead_whole = 0, pg_cnt_slack_only = 0, pg_cnt_released = 0;
    uint64_t pg_res_live_only = 0, pg_res_mixed = 0, pg_res_dead_whole = 0, pg_res_slack_only = 0;
    uint64_t mixed_live_bytes = 0, mixed_dead_bytes = 0, dead_whole_bytes = 0;

    // Per (owner 0..15, kind_bucket 0..4: 0=direct, 1=thaw, 2=epoch, 3=clone, 4=pages)
    enum { MAX_OWNERS = 16, MAX_KINDS = 5 };
    uint64_t ow_allocs[MAX_OWNERS][MAX_KINDS];
    uint64_t ow_live[MAX_OWNERS][MAX_KINDS];
    uint64_t ow_priv[MAX_OWNERS][MAX_KINDS];
    uint64_t ow_dead[MAX_OWNERS][MAX_KINDS];
    uint64_t ow_dead_whole[MAX_OWNERS][MAX_KINDS];
    uint64_t ow_dead_mixed[MAX_OWNERS][MAX_KINDS];
    memset(ow_allocs, 0, sizeof(ow_allocs));
    memset(ow_live, 0, sizeof(ow_live));
    memset(ow_priv, 0, sizeof(ow_priv));
    memset(ow_dead, 0, sizeof(ow_dead));
    memset(ow_dead_whole, 0, sizeof(ow_dead_whole));
    memset(ow_dead_mixed, 0, sizeof(ow_dead_mixed));

    if (do_reachability && st->census_enabled && st->census_log && n_pages > 0) {
        leap_trim_unused_stack(st);
        volatile char sp_anchor = 0;
        uintptr_t cur_sp = (uintptr_t)&sp_anchor;
        size_t n = st->census_count;
        size_t live_sz = n > 0 ? n : 1;
        size_t q_sz = (n > 0 ? n : 1) * sizeof(uint32_t);
        size_t pg_u16_sz = (size_t)n_pages * sizeof(uint16_t);
        size_t pg_u8_sz = (size_t)n_pages;

        uint8_t* live = (uint8_t*)mmap(NULL, live_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint32_t* queue = (uint32_t*)mmap(NULL, q_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint16_t* pg_live = (uint16_t*)mmap(NULL, pg_u16_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint16_t* pg_dead = (uint16_t*)mmap(NULL, pg_u16_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint8_t* pg_rel = (uint8_t*)mmap(NULL, pg_u8_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);
        uint8_t* pg_res = (uint8_t*)mmap(NULL, pg_u8_sz, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANONYMOUS, -1, 0);

        if (live != MAP_FAILED && queue != MAP_FAILED && pg_live != MAP_FAILED &&
            pg_dead != MAP_FAILED && pg_rel != MAP_FAILED && pg_res != MAP_FAILED) {
            did_reach = true;
            if (n > 1) {
                qsort(st->census_log, n, sizeof(CensusAlloc), census_alloc_cmp);
            }
            // Mark released pages.
            for (size_t r = 0; r < st->census_rel_count; r++) {
                uintptr_t rs = st->census_rel[r].start;
                uintptr_t re = st->census_rel[r].end;
                for (uintptr_t p = rs; p < re; p += 4096ULL) {
                    int64_t pg = census_page_idx(p, &rg);
                    if (pg >= 0 && (size_t)pg < n_pages) pg_rel[pg] = 1;
                }
            }
            // Capture per-page residency across all 6 sub-regions.
            for (int r = 0; r < 6; r++) {
                for (size_t pg = 0; pg < rg.n_pg[r]; pg += 1024) {
                    size_t cnt = (rg.n_pg[r] - pg) > 1024 ? 1024 : (rg.n_pg[r] - pg);
                    uintptr_t addr = rg.lo[r] + (pg << 12);
                    if (addr < rg.com[r]) {
                        size_t max_pg = (size_t)((rg.com[r] - addr) >> 12);
                        if (cnt > max_pg) cnt = max_pg;
                        if (cnt > 0) (void)mincore((void*)addr, cnt << 12, pg_res + rg.pg_off[r] + pg);
                    }
                }
            }

            // Phase 1: Scan all lane-visible readable mappings in /proc/self/maps.
            size_t qhead = 0, qtail = 0;
            uintptr_t meta_lo[8], meta_hi[8];
            size_t meta_n = leap_allocator_dontfork_meta_ranges(meta_lo, meta_hi, 8);
            uintptr_t tmp_lo[6] = {
                (uintptr_t)live, (uintptr_t)queue, (uintptr_t)pg_live,
                (uintptr_t)pg_dead, (uintptr_t)pg_rel, (uintptr_t)pg_res
            };
            uintptr_t tmp_hi[6] = {
                (uintptr_t)live + live_sz, (uintptr_t)queue + q_sz, (uintptr_t)pg_live + pg_u16_sz,
                (uintptr_t)pg_dead + pg_u16_sz, (uintptr_t)pg_rel + pg_u8_sz, (uintptr_t)pg_res + pg_u8_sz
            };
            FILE* mf = fopen("/proc/self/maps", "r");
            if (mf) {
                char line[512];
                while (fgets(line, sizeof(line), mf)) {
                    unsigned long long a = 0, b = 0;
                    char perms[8] = "";
                    char pathbuf[256] = "";
                    int matched = sscanf(line, "%llx-%llx %7s %*s %*s %*s %255[^\n]", &a, &b, perms, pathbuf);
                    if (matched < 3 || perms[0] != 'r') continue;
                    uintptr_t lo = (uintptr_t)a, hi = (uintptr_t)b;
                    char* name = pathbuf;
                    while (*name == ' ' || *name == '\t') name++;
                    // Exclude pub_arena, priv_arena, allocator dontfork metadata, scratch mmaps, code, and RO file-backed mappings.
                    if (lo < pub_end && hi > pub_base) continue;
                    if (lo < priv_end && hi > priv_base) continue;
                    bool is_meta = false;
                    for (size_t m = 0; m < meta_n; m++) {
                        if (lo < meta_hi[m] && hi > meta_lo[m]) { is_meta = true; break; }
                    }
                    if (is_meta) continue;
                    bool is_tmp = false;
                    for (int t = 0; t < 6; t++) {
                        if (lo < tmp_hi[t] && hi > tmp_lo[t]) { is_tmp = true; break; }
                    }
                    if (is_tmp) continue;
                    if (perms[2] == 'x') continue;
                    if (perms[1] != 'w' && name[0] == '/') continue;
                    if (strcmp(name, "[vvar]") == 0 || strcmp(name, "[vdso]") == 0 || strcmp(name, "[vsyscall]") == 0) continue;
                    if (cur_sp >= lo && cur_sp < hi) lo = cur_sp;
                    root_regions++;
                    census_scan_range(lo, hi, &rg, st->census_log, n, pg_rel, n_pages,
                                      live, queue, &qtail, 1, &root_res_bytes, &root_hits);
                }
                fclose(mf);
            }

            // Phase 2: BFS transitive closure through pub_arena allocations.
            while (qhead < qtail) {
                uint32_t idx = queue[qhead++];
                uintptr_t p = pub_base + ((uintptr_t)st->census_log[idx].off_div8 << 3);
                size_t sz = (size_t)st->census_log[idx].size;
                uintptr_t w = (p + 7ULL) & ~7ULL;
                uintptr_t w_end = (p + sz) & ~7ULL;
                for (; w < w_end; w += 8) {
                    int64_t wpg = census_page_idx(w, &rg);
                    if (wpg < 0 || (size_t)wpg >= n_pages || pg_rel[wpg]) continue;
                    uintptr_t val = *(const uintptr_t*)w;
                    if (census_in_pub(val, &rg)) {
                        int64_t child = census_find_alloc(st->census_log, n, val);
                        if (child >= 0 && live[child] == 0) {
                            uintptr_t cp = pub_base + ((uintptr_t)st->census_log[child].off_div8 << 3);
                            int64_t cpg = census_page_idx(cp, &rg);
                            if (cpg >= 0 && (size_t)cpg < n_pages && pg_rel[cpg]) continue;
                            live[child] = 1;
                            queue[qtail++] = (uint32_t)child;
                        }
                    }
                }
            }

            // Phase 3: Cross-check priv_arena roots for pub_arena allocations reachable ONLY from priv_arena.
            size_t pqhead = qtail;
            uint64_t priv_scanned = 0;
            census_scan_range(priv_base + SLAB_STATE_BYTES, st->cursor, &rg,
                              st->census_log, n, pg_rel, n_pages, live, queue, &qtail, 2, &priv_scanned, &priv_hits);
            while (pqhead < qtail) {
                uint32_t idx = queue[pqhead++];
                uintptr_t p = pub_base + ((uintptr_t)st->census_log[idx].off_div8 << 3);
                size_t sz = (size_t)st->census_log[idx].size;
                uintptr_t w = (p + 7ULL) & ~7ULL;
                uintptr_t w_end = (p + sz) & ~7ULL;
                for (; w < w_end; w += 8) {
                    int64_t wpg = census_page_idx(w, &rg);
                    if (wpg < 0 || (size_t)wpg >= n_pages || pg_rel[wpg]) continue;
                    uintptr_t val = *(const uintptr_t*)w;
                    if (census_in_pub(val, &rg)) {
                        int64_t child = census_find_alloc(st->census_log, n, val);
                        if (child >= 0 && live[child] == 0) {
                            uintptr_t cp = pub_base + ((uintptr_t)st->census_log[child].off_div8 << 3);
                            int64_t cpg = census_page_idx(cp, &rg);
                            if (cpg >= 0 && (size_t)cpg < n_pages && pg_rel[cpg]) continue;
                            live[child] = 2;
                            queue[qtail++] = (uint32_t)child;
                        }
                    }
                }
            }

            // Phase 4: Accumulate per-page live/dead byte overlaps.
            for (size_t i = 0; i < n; i++) {
                uintptr_t p = pub_base + ((uintptr_t)st->census_log[i].off_div8 << 3);
                size_t sz = (size_t)st->census_log[i].size;
                uint8_t lv = live[i];
                if (lv == 1) { live_allocs++; live_bytes += sz; }
                else if (lv == 2) { priv_only_allocs++; priv_only_bytes += sz; }
                else { dead_allocs++; dead_bytes += sz; }
                uintptr_t end_p = p + sz;
                int64_t first_pg = census_page_idx(p, &rg);
                int64_t last_pg = census_page_idx(end_p - 1, &rg);
                if (first_pg < 0 || last_pg < 0) continue;
                for (size_t pg = (size_t)first_pg; pg <= (size_t)last_pg && pg < n_pages; pg++) {
                    uintptr_t ps = census_page_addr(pg, &rg);
                    uintptr_t pe = ps + 4096ULL;
                    uintptr_t ol = p > ps ? p : ps;
                    uintptr_t oh = end_p < pe ? end_p : pe;
                    uint16_t ob = (uint16_t)(oh - ol);
                    if (lv == 1) {
                        uint32_t sum = (uint32_t)pg_live[pg] + ob;
                        pg_live[pg] = sum > 4096u ? 4096u : (uint16_t)sum;
                    } else {
                        uint32_t sum = (uint32_t)pg_dead[pg] + ob;
                        pg_dead[pg] = sum > 4096u ? 4096u : (uint16_t)sum;
                    }
                }
            }

            // Classify every 4 KiB page.
            for (size_t pg = 0; pg < n_pages; pg++) {
                bool res = (pg_res[pg] & 1u) != 0;
                if (pg_rel[pg]) {
                    pg_cnt_released++;
                } else if (pg_live[pg] > 0 && pg_dead[pg] == 0) {
                    pg_cnt_live_only++;
                    if (res) pg_res_live_only++;
                } else if (pg_live[pg] > 0 && pg_dead[pg] > 0) {
                    pg_cnt_mixed++;
                    if (res) pg_res_mixed++;
                    mixed_live_bytes += pg_live[pg];
                    mixed_dead_bytes += pg_dead[pg];
                } else if (pg_live[pg] == 0 && pg_dead[pg] > 0) {
                    pg_cnt_dead_whole++;
                    if (res) pg_res_dead_whole++;
                    dead_whole_bytes += pg_dead[pg];
                } else {
                    pg_cnt_slack_only++;
                    if (res) pg_res_slack_only++;
                }
            }

            // Per-(owner, kind) attribution including dead-on-dead-whole-pages vs dead-on-mixed-pages.
            for (size_t i = 0; i < n; i++) {
                uint16_t ow_raw = st->census_log[i].owner;
                unsigned ow = (unsigned)(ow_raw & 0xFFu);
                if (ow >= MAX_OWNERS) ow = 0;
                unsigned kf = (unsigned)(ow_raw >> 8);
                unsigned kb = 0;
                if (kf & 0x08u) kb = 4;
                else if (kf & 0x02u) kb = 2;
                else if (kf & 0x04u) kb = 3;
                else if (kf & 0x01u) kb = 1;
                uintptr_t p = pub_base + ((uintptr_t)st->census_log[i].off_div8 << 3);
                size_t sz = (size_t)st->census_log[i].size;
                uint8_t lv = live[i];
                ow_allocs[ow][kb]++;
                if (lv == 1) {
                    ow_live[ow][kb] += sz;
                } else {
                    if (lv == 2) ow_priv[ow][kb] += sz;
                    else ow_dead[ow][kb] += sz;
                    uintptr_t end_p = p + sz;
                    int64_t first_pg = census_page_idx(p, &rg);
                    int64_t last_pg = census_page_idx(end_p - 1, &rg);
                    if (first_pg < 0 || last_pg < 0) continue;
                    for (size_t pg = (size_t)first_pg; pg <= (size_t)last_pg && pg < n_pages; pg++) {
                        uintptr_t ps = census_page_addr(pg, &rg);
                        uintptr_t pe = ps + 4096ULL;
                        uintptr_t ol = p > ps ? p : ps;
                        uintptr_t oh = end_p < pe ? end_p : pe;
                        uint64_t ob = (uint64_t)(oh - ol);
                        if (pg_live[pg] == 0) ow_dead_whole[ow][kb] += ob;
                        else ow_dead_mixed[ow][kb] += ob;
                    }
                }
            }
        }
        if (live != MAP_FAILED) (void)munmap(live, live_sz);
        if (queue != MAP_FAILED) (void)munmap(queue, q_sz);
        if (pg_live != MAP_FAILED) (void)munmap(pg_live, pg_u16_sz);
        if (pg_dead != MAP_FAILED) (void)munmap(pg_dead, pg_u16_sz);
        if (pg_rel != MAP_FAILED) (void)munmap(pg_rel, pg_u8_sz);
        if (pg_res != MAP_FAILED) (void)munmap(pg_res, pg_u8_sz);
    }

    static const char* const OWNER_NAMES[16] = {
        "unknown", "freeze_base", "restore_enter", "restore_entries",
        "restore_consts", "restore_kernel", "restore_records", "restore_warm",
        "compile_module", "info_prepare", "absorb_learned", "fork_seal",
        "owner12", "owner13", "owner14", "owner15"
    };
    static const char* const KIND_NAMES[5] = {
        "direct", "shared_thaw", "shared_epoch", "shared_clone", "pages"
    };

    FILE* out = fopen(out_path, "a");
    if (out) {
        fprintf(out,
            "{\"phase\":\"%s\",\"installed\":%llu,\"forks\":%llu,\"epoch\":%llu,"
            "\"pub\":{\"cursor\":%zu,\"committed\":%zu,\"payload\":%zu,\"hdrAlignWaste\":%zu,"
            "\"sealSlack\":%zu,\"released\":%zu,\"resident\":%zu,\"allocs\":%zu,\"overflow\":%s},"
            "\"priv\":{\"cursor\":%zu,\"resident\":%zu},\"censusDiagResident\":%zu,"
            "\"zygoteRollup\":{\"rss\":%llu,\"pss\":%llu,\"anon\":%llu,\"privDirty\":%llu,\"sharedClean\":%llu,\"sharedDirty\":%llu},"
            "\"cgroup\":{\"anon\":%llu,\"file\":%llu,\"shmem\":%llu,\"kernel\":%llu,\"slab\":%llu},"
            "\"smapsAnon\":{\"pub\":%llu,\"priv\":%llu,\"censusDiag\":%llu,\"baseAnon\":%llu,\"dsoData\":%llu,\"stacks\":%llu,\"fileMapped\":%llu,\"other\":%llu},"
            "\"smapsRss\":{\"pub\":%llu,\"priv\":%llu,\"censusDiag\":%llu,\"baseAnon\":%llu,\"dsoData\":%llu,\"stacks\":%llu,\"fileMapped\":%llu,\"other\":%llu},"
            "\"activeLanes\":{\"count\":%zu,\"rss\":%llu,\"pss\":%llu,\"anon\":%llu,\"privDirty\":%llu,\"sharedClean\":%llu,\"sharedDirty\":%llu,\"retiredRss\":%llu,\"retiredPss\":%llu}",
            phase ? phase : "",
            (unsigned long long)installed, (unsigned long long)forks, (unsigned long long)st->publish_epoch,
            cursor_bytes, committed_bytes, payload_bytes, hdr_align_bytes,
            seal_slack_bytes, released_bytes, pub_res_bytes, st->census_count,
            st->census_overflow ? "true" : "false",
            priv_cur_bytes, priv_res_bytes, census_diag_res,
            (unsigned long long)zroll.rss, (unsigned long long)zroll.pss, (unsigned long long)zroll.anon,
            (unsigned long long)zroll.priv_dirty, (unsigned long long)zroll.shared_clean, (unsigned long long)zroll.shared_dirty,
            (unsigned long long)cg.anon, (unsigned long long)cg.file, (unsigned long long)cg.shmem,
            (unsigned long long)cg.kernel, (unsigned long long)cg.slab,
            (unsigned long long)cat_anon[0], (unsigned long long)cat_anon[1], (unsigned long long)cat_anon[2],
            (unsigned long long)cat_anon[3], (unsigned long long)cat_anon[4], (unsigned long long)cat_anon[5],
            (unsigned long long)cat_anon[6], (unsigned long long)cat_anon[7],
            (unsigned long long)cat_rss[0], (unsigned long long)cat_rss[1], (unsigned long long)cat_rss[2],
            (unsigned long long)cat_rss[3], (unsigned long long)cat_rss[4], (unsigned long long)cat_rss[5],
            (unsigned long long)cat_rss[6], (unsigned long long)cat_rss[7],
            live_lanes, (unsigned long long)l_rss, (unsigned long long)l_pss, (unsigned long long)l_anon,
            (unsigned long long)l_pd, (unsigned long long)l_sc, (unsigned long long)l_sd,
            (unsigned long long)l_ret_rss, (unsigned long long)l_ret_pss);
        if (did_reach) {
            fprintf(out,
                ",\"reachability\":{\"rootRegions\":%llu,\"rootResidentBytes\":%llu,\"rootHits\":%llu,\"privHits\":%llu,"
                "\"liveAllocs\":%llu,\"liveBytes\":%llu,\"privOnlyAllocs\":%llu,\"privOnlyBytes\":%llu,"
                "\"deadAllocs\":%llu,\"deadBytes\":%llu,"
                "\"pages\":{\"total\":%llu,\"liveOnly\":%llu,\"liveOnlyRes\":%llu,\"mixed\":%llu,\"mixedRes\":%llu,"
                "\"mixedLiveBytes\":%llu,\"mixedDeadBytes\":%llu,\"deadWhole\":%llu,\"deadWholeRes\":%llu,"
                "\"deadWholeBytes\":%llu,\"slackOnly\":%llu,\"slackOnlyRes\":%llu,\"released\":%llu},"
                "\"byOwner\":[",
                (unsigned long long)root_regions, (unsigned long long)root_res_bytes,
                (unsigned long long)root_hits, (unsigned long long)priv_hits,
                (unsigned long long)live_allocs, (unsigned long long)live_bytes,
                (unsigned long long)priv_only_allocs, (unsigned long long)priv_only_bytes,
                (unsigned long long)dead_allocs, (unsigned long long)dead_bytes,
                (unsigned long long)n_pages, (unsigned long long)pg_cnt_live_only, (unsigned long long)pg_res_live_only,
                (unsigned long long)pg_cnt_mixed, (unsigned long long)pg_res_mixed,
                (unsigned long long)mixed_live_bytes, (unsigned long long)mixed_dead_bytes,
                (unsigned long long)pg_cnt_dead_whole, (unsigned long long)pg_res_dead_whole,
                (unsigned long long)dead_whole_bytes, (unsigned long long)pg_cnt_slack_only,
                (unsigned long long)pg_res_slack_only, (unsigned long long)pg_cnt_released);
            bool first = true;
            for (unsigned ow = 0; ow < 16; ow++) {
                for (unsigned kb = 0; kb < 5; kb++) {
                    if (ow_allocs[ow][kb] == 0) continue;
                    fprintf(out, "%s{\"owner\":\"%s\",\"kind\":\"%s\",\"allocs\":%llu,\"live\":%llu,\"privOnly\":%llu,\"dead\":%llu,\"deadOnDeadPages\":%llu,\"deadOnMixedPages\":%llu}",
                        first ? "" : ",",
                        OWNER_NAMES[ow], KIND_NAMES[kb],
                        (unsigned long long)ow_allocs[ow][kb],
                        (unsigned long long)ow_live[ow][kb],
                        (unsigned long long)ow_priv[ow][kb],
                        (unsigned long long)ow_dead[ow][kb],
                        (unsigned long long)ow_dead_whole[ow][kb],
                        (unsigned long long)ow_dead_mixed[ow][kb]);
                    first = false;
                }
            }
            fprintf(out, "]}");
        }
        fprintf(out, "}\n");
        fclose(out);
    }
    tls_mode = saved_mode;
}

// Conservative scan of a sealed dispatch record's own bytes in every build: any aligned word inside the
// publisher's private range `[priv_base, priv_end)` aborts rather than silently reading live publisher data.
void leap_allocator_check_no_private_words(const void* ptr, size_t len) {
    if (priv_base == 0 || priv_end <= priv_base || ptr == NULL) return;
    size_t words = len / sizeof(uintptr_t);
    const uintptr_t* p = (const uintptr_t*)ptr;
    for (size_t i = 0; i < words; i++) {
        uintptr_t w;
        memcpy(&w, p + i, sizeof(uintptr_t));
        if (w >= priv_base && w < priv_end) {
            fprintf(stderr, "leap: dispatch record contains publisher-private word 0x%lx at byte offset %zu (priv 0x%lx..0x%lx)\n",
                (unsigned long)w, i * sizeof(uintptr_t), (unsigned long)priv_base, (unsigned long)priv_end);
            abort();
        }
    }
}
