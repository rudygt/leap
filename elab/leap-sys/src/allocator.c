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

#ifndef MAP_FIXED_NOREPLACE
#define MAP_FIXED_NOREPLACE 0x100000
#endif

#ifndef MADV_COLLAPSE
#define MADV_COLLAPSE 25
#endif

extern void leap_ww_retire_range(uintptr_t start, size_t len);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

// Self-contained 64 KiB-chunk slab allocator shared by:
//   - `priv_arena`: zygote-private `MADV_DONTFORK` arena (4 GiB)
//   - `lane_arena`: fresh post-fork arena created in every forked lane (8 GiB)
// All metadata (lock, cursors, freelists, and 1-byte-per-64-KiB chunk tag table) lives inside the
// arena's own header pages so neither the zygote nor any forked lane ever writes to inherited
// mimalloc arenas or `_mi_page_map`.
#define SLAB_CHUNK_BYTES   65536ULL
#define SLAB_CHUNK_MASK    (SLAB_CHUNK_BYTES - 1ULL)
#define SLAB_NUM_SMALL     21
#define SLAB_NUM_LARGE     18  // 2^0 .. 2^17 chunks (64 KiB .. 8 GiB)
#define SLAB_LARGE_TAG     32u
#define SLAB_MAX_CHUNKS    131072u  // 8 GiB / 64 KiB
#define SLAB_STATE_BYTES   (3ULL * SLAB_CHUNK_BYTES)  // 192 KiB

static const size_t SLAB_SMALL_SIZES[SLAB_NUM_SMALL] = {
    16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768,
    1024, 1536, 2048, 3072, 4096, 6144, 8192, 12288, 16384
};

typedef struct {
    pthread_mutex_t lock;
    uintptr_t cursor;
    void* small_free[SLAB_NUM_SMALL];
    void* large_free[SLAB_NUM_LARGE];
    // Publish-arena cursors (used only on `priv_base` so zygote publishes never dirty `.bss`).
    uintptr_t pub_cursor;
    uintptr_t pub_committed;
    uintptr_t pub_sealed;
    uintptr_t pub_epoch_start;
    uintptr_t pub_collapsed;
    uint64_t publish_epoch;
    size_t pub_payload_bytes;
    size_t pub_seal_slack_bytes;
    size_t pub_released_bytes;
    uintptr_t stack_lo;
    uintptr_t stack_hi;
    uint8_t chunk_tag[SLAB_MAX_CHUNKS];
} SlabState;

_Static_assert(sizeof(SlabState) <= SLAB_STATE_BYTES, "SlabState exceeds SLAB_STATE_BYTES");

static uintptr_t priv_base = 0;
static uintptr_t priv_end = 0;
static uintptr_t lane_base = 0;
static uintptr_t lane_end = 0;
static uintptr_t pub_base = 0;
static uintptr_t pub_end = 0;

// Thread-local allocation routing mode inside a frozen zygote:
//   0 = mimalloc (default before freeze)
//   1 = `priv_arena` (`MADV_DONTFORK` zygote-private)
//   2 = `pub_arena` (append-only page-aligned publish arena)
// Previous mode is saved in each Rust `ZygoteHeapGuard(u8)` on the call stack (unlimited nesting).
static _Thread_local uint8_t tls_mode = 0;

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
    pthread_mutex_lock(&st->lock);

    if (req <= 16384 && align <= 16384) {
        uint32_t c = 0;
        while (c < SLAB_NUM_SMALL &&
               (SLAB_SMALL_SIZES[c] < req || (SLAB_SMALL_SIZES[c] & (align - 1)) != 0)) {
            c++;
        }
        if (c < SLAB_NUM_SMALL) {
            void* p = st->small_free[c];
            if (p != NULL) {
                st->small_free[c] = *(void**)p;
                pthread_mutex_unlock(&st->lock);
                return p;
            }
            if (st->cursor + SLAB_CHUNK_BYTES > end) {
                pthread_mutex_unlock(&st->lock);
                fprintf(stderr, "leap: %s arena exhausted (small alloc %zu, used %zu MiB)\n",
                        name, size, (size_t)((st->cursor - base) >> 20));
                abort();
            }
            uintptr_t slab_addr = st->cursor;
            st->cursor += SLAB_CHUNK_BYTES;
            size_t idx = (slab_addr - base) >> 16;
            st->chunk_tag[idx] = (uint8_t)c;
            size_t bsize = SLAB_SMALL_SIZES[c];
            void* ret = (void*)slab_addr;
            void* head = NULL;
            for (size_t off = bsize; off + bsize <= SLAB_CHUNK_BYTES; off += bsize) {
                void* slot = (void*)(slab_addr + off);
                *(void**)slot = head;
                head = slot;
            }
            st->small_free[c] = head;
            pthread_mutex_unlock(&st->lock);
            return ret;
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
        pthread_mutex_unlock(&st->lock);
        fprintf(stderr, "leap: %s alloc exceeds maximum block size (%zu)\n", name, size);
        abort();
    }
    uintptr_t slab_addr = 0;
    if (align <= SLAB_CHUNK_BYTES && st->large_free[bucket] != NULL) {
        void* popped = st->large_free[bucket];
        st->large_free[bucket] = *(void**)popped;
        slab_addr = (uintptr_t)popped;
    } else {
        size_t total = cap_chunks << 16;
        uintptr_t aligned = st->cursor;
        if (align > SLAB_CHUNK_BYTES) {
            uintptr_t amask = align - 1;
            aligned = (aligned + amask) & ~amask;
        }
        if (aligned + total > end || aligned + total < aligned) {
            pthread_mutex_unlock(&st->lock);
            fprintf(stderr, "leap: %s arena exhausted (large alloc %zu, align %zu, used %zu MiB)\n",
                    name, size, align, (size_t)((st->cursor - base) >> 20));
            abort();
        }
        slab_addr = aligned;
        st->cursor = aligned + total;
    }
    size_t idx = (slab_addr - base) >> 16;
    st->chunk_tag[idx] = (uint8_t)(SLAB_LARGE_TAG + bucket);
    pthread_mutex_unlock(&st->lock);
    return (void*)slab_addr;
}

static void* slab_zalloc(uintptr_t base, uintptr_t end, const char* name, size_t size, size_t align) {
    void* p = slab_alloc(base, end, name, size, align);
    if (p != NULL && size > 0) {
        memset(p, 0, size);
    }
    return p;
}

static void slab_free(uintptr_t base, uintptr_t end, uintptr_t addr) {
    if (base == 0 || addr < base + SLAB_STATE_BYTES || addr >= end) return;
    SlabState* st = (SlabState*)base;
    size_t idx = (addr - base) >> 16;
    uint8_t tag = st->chunk_tag[idx];
    pthread_mutex_lock(&st->lock);
    if (tag < SLAB_NUM_SMALL) {
        *(void**)addr = st->small_free[tag];
        st->small_free[tag] = (void*)addr;
    } else if (tag >= SLAB_LARGE_TAG && tag < SLAB_LARGE_TAG + SLAB_NUM_LARGE) {
        uint32_t bucket = tag - SLAB_LARGE_TAG;
        uintptr_t slab_addr = base + (idx << 16);
        size_t total = (1ULL << bucket) << 16;
        if (total > 4096) {
            (void)madvise((void*)(slab_addr + 4096), total - 4096, MADV_DONTNEED);
        }
        *(void**)slab_addr = st->large_free[bucket];
        st->large_free[bucket] = (void*)slab_addr;
    }
    pthread_mutex_unlock(&st->lock);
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
        4ULL * 1024 * 1024 * 1024,
        2ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    (void)slab_arena_init(sizes, sizeof(sizes) / sizeof(sizes[0]), true, &priv_base, &priv_end);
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

void* leap_allocator_lane_alloc(size_t size, size_t align) {
    return slab_alloc(lane_base, lane_end, "lane", size, align);
}

void* leap_allocator_lane_zalloc(size_t size, size_t align) {
    return slab_zalloc(lane_base, lane_end, "lane", size, align);
}

void leap_allocator_lane_free(uintptr_t addr) {
    slab_free(lane_base, lane_end, addr);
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
            SlabState* st = (SlabState*)priv_base;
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
    SlabState* st = (SlabState*)priv_base;
    if (align < 8) align = 8;
    if (size == 0) size = 1;
    uintptr_t mask = align - 1;
    uintptr_t p;
    bool store_hdr = align < 4096ULL;
    if (store_hdr) {
        // Store exact allocation size immediately before `p` so `malloc_usable_size`/`realloc`
        // work for `pub_arena` allocations under `std::alloc::System`, while ensuring `(p & 4095) != 0`
        // and `p - sizeof(size_t) >= st->pub_cursor >= st->pub_sealed` (never touching a sealed page).
        p = (st->pub_cursor + sizeof(size_t) + mask) & ~mask;
        if ((p & 4095ULL) == 0) {
            p += (align > sizeof(size_t) ? align : 16ULL);
        }
    } else {
        p = (st->pub_cursor + mask) & ~mask;
    }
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
    if (store_hdr) {
        ((size_t*)p)[-1] = size;
    }
    st->pub_cursor = next;
    st->pub_payload_bytes += size;
    {
        static int pub_big_trace = -1;
        if (pub_big_trace < 0) {
            pub_big_trace = getenv("LEAP_PUB_TRACE") != NULL ? 1 : 0;
        }
        if (pub_big_trace) {
            static size_t next_sample = (16ULL << 20);
            static int in_pub_big = 0;
            size_t used_now = (size_t)(st->pub_cursor - pub_base);
            if (!in_pub_big && used_now >= next_sample) {
                in_pub_big = 1;
                uint8_t saved_mode = tls_mode;
                tls_mode = 1;
                if (next_sample == (16ULL << 20)) {
                    fprintf(stderr, "[pub-big-base] pub_alloc=%p\n", (void*)&leap_allocator_pub_alloc);
                }
                while (next_sample <= used_now) {
                    next_sample += (16ULL << 20);
                }
                void* fp = __builtin_frame_address(0);
                uintptr_t pcs[10] = {0};
                int n = 0;
                uintptr_t sp_lo = (uintptr_t)&fp;
                uintptr_t sp_hi = sp_lo + (16ULL << 20);
                while (fp != NULL && n < 10) {
                    uintptr_t f = (uintptr_t)fp;
                    if (f < sp_lo || f + 16 > sp_hi || (f & 7) != 0) break;
                    uintptr_t ret = ((uintptr_t*)f)[1];
                    uintptr_t prev = ((uintptr_t*)f)[0];
                    if (ret == 0) break;
                    pcs[n++] = ret;
                    if (prev <= f) break;
                    fp = (void*)prev;
                }
                fprintf(stderr, "[pub-big] size=%zu align=%zu used=%zu pcs=%#zx,%#zx,%#zx,%#zx,%#zx,%#zx,%#zx,%#zx\n",
                        size, align, used_now >> 20, pcs[0], pcs[1], pcs[2], pcs[3], pcs[4], pcs[5], pcs[6], pcs[7]);
                tls_mode = saved_mode;
                in_pub_big = 0;
            }
        }
    }
    return (void*)p;
}

// Memory rule 1: allocate dedicated whole 4 KiB pages inside `pub_arena` that can later be
// released with `leap_allocator_pub_release_pages` once unreachable from every zygote root.
void* leap_allocator_pub_alloc_pages(size_t size) {
    if (size == 0) size = 4096;
    size_t page_len = (size + 4095ULL) & ~4095ULL;
    return leap_allocator_pub_alloc(page_len, 4096ULL);
}

// Memory rule 1: release unreachable whole dedicated pages in `pub_arena` back to the OS via
// `MADV_DONTNEED` + `PROT_NONE`, retiring them from write-watch tracking first. Existing forked
// lanes retain their own page-table mappings of the old physical pages until they exit.
void leap_allocator_pub_release_pages(uintptr_t addr, size_t size) {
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
    leap_ww_retire_range(addr, page_len);
    if (madvise((void*)addr, page_len, MADV_DONTNEED) != 0) {
        fprintf(stderr, "leap: pub_release_pages madvise(MADV_DONTNEED, 0x%zx, %zu) failed: %s\n",
                (size_t)addr, page_len, strerror(errno));
        abort();
    }
    if (mprotect((void*)addr, page_len, PROT_NONE) != 0) {
        fprintf(stderr, "leap: pub_release_pages mprotect(PROT_NONE, 0x%zx, %zu) failed: %s\n",
                (size_t)addr, page_len, strerror(errno));
        abort();
    }
    ((SlabState*)priv_base)->pub_released_bytes += page_len;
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

void leap_allocator_seal_publish_for_fork(void) {
    if (pub_base == 0 || priv_base == 0) return;
    SlabState* st = (SlabState*)priv_base;
    leap_trim_unused_stack(st);
    st->publish_epoch++;
    if (st->pub_cursor == st->pub_sealed) return;
    uintptr_t aligned = (st->pub_cursor + 4095ULL) & ~4095ULL;
    if (aligned > pub_end) aligned = pub_end;
    st->pub_seal_slack_bytes += (aligned - st->pub_cursor);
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
    return ((SlabState*)priv_base)->publish_epoch;
}

uintptr_t leap_allocator_pub_base(void) { return pub_base; }
size_t leap_allocator_pub_size(void) { return pub_end - pub_base; }

size_t leap_allocator_pub_used(void) {
    if (priv_base == 0 || pub_base == 0) return 0;
    return ((SlabState*)priv_base)->pub_cursor - pub_base;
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

size_t leap_allocator_priv_used(void) {
    if (priv_base == 0) return 0;
    return ((SlabState*)priv_base)->cursor - priv_base;
}

uintptr_t leap_allocator_pub_sealed(void) {
    if (priv_base == 0) return pub_base;
    return ((SlabState*)priv_base)->pub_sealed;
}

uint8_t leap_allocator_mode(void) { return tls_mode; }
bool leap_allocator_in_publish(void) { return tls_mode == 2; }
uintptr_t leap_allocator_private_start(void) { return priv_base; }
uintptr_t leap_allocator_private_end(void) { return priv_end; }

void leap_allocator_set_zygote_default_private(void) {
    if (priv_base != 0) tls_mode = 1;
}

void leap_allocator_set_zygote_default_shared(void) {
    tls_mode = 0;
}

uint8_t leap_allocator_swap_private(void) {
    uint8_t prev = tls_mode;
    if (priv_base != 0) tls_mode = 1;
    return prev;
}

uint8_t leap_allocator_swap_shared(void) {
    uint8_t prev = tls_mode;
    if (pub_base != 0) tls_mode = 2;
    return prev;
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
        tls_mode = 1;
    }
    // In a forked lane, all threads already route through `WatchedMiMalloc` -> `lane_arena`.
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
    if (lane_base != 0) return slab_alloc(lane_base, lane_end, "lane", size, 16);
    if (priv_base != 0) {
        if (tls_mode == 2 && pub_base != 0) return leap_allocator_pub_alloc(size, 16);
        return slab_alloc(priv_base, priv_end, "zygote private", size, 16);
    }
    return mi_malloc(size);
}

void* calloc(size_t nmemb, size_t size) {
    if (nmemb != 0 && size > SIZE_MAX / nmemb) return NULL;
    size_t total = nmemb * size;
    if (lane_base != 0) return slab_zalloc(lane_base, lane_end, "lane", total, 16);
    if (priv_base != 0) {
        if (tls_mode == 2 && pub_base != 0) {
            void* p = leap_allocator_pub_alloc(total, 16);
            if (p != NULL && total > 0) memset(p, 0, total);
            return p;
        }
        return slab_zalloc(priv_base, priv_end, "zygote private", total, 16);
    }
    return mi_calloc(nmemb, size);
}

void free(void* ptr) {
    if (ptr == NULL) return;
    uintptr_t a = (uintptr_t)ptr;
    if (lane_base != 0) {
        if (a >= lane_base && a < lane_end) slab_free(lane_base, lane_end, a);
        return;
    }
    if (priv_base != 0) {
        if (a >= priv_base && a < priv_end) slab_free(priv_base, priv_end, a);
        return;
    }
    if (pub_base != 0 && a >= pub_base && a < pub_end) return;
    mi_free(ptr);
}

void cfree(void* ptr) {
    free(ptr);
}

size_t malloc_usable_size(void* ptr) {
    if (ptr == NULL) return 0;
    uintptr_t a = (uintptr_t)ptr;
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
    if (lane_base != 0) {
        size_t old_size = malloc_usable_size(ptr);
        return slab_realloc(lane_base, lane_end, "lane", ptr, old_size, new_size, 16);
    }
    if (priv_base != 0) {
        size_t old_size = malloc_usable_size(ptr);
        if (tls_mode == 2 && pub_base != 0) {
            void* out = leap_allocator_pub_alloc(new_size, 16);
            size_t copy = old_size < new_size ? old_size : new_size;
            if (copy > 0) memcpy(out, ptr, copy);
            uintptr_t a = (uintptr_t)ptr;
            if (a >= priv_base && a < priv_end) slab_free(priv_base, priv_end, a);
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
    if (lane_base != 0) {
        *memptr = slab_alloc(lane_base, lane_end, "lane", size, alignment);
        return 0;
    }
    if (priv_base != 0) {
        if (tls_mode == 2 && pub_base != 0) {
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
    if (lane_base != 0) return slab_alloc(lane_base, lane_end, "lane", size, alignment);
    if (priv_base != 0) {
        if (tls_mode == 2 && pub_base != 0) return leap_allocator_pub_alloc(size, alignment);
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
