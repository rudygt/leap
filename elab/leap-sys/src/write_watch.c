#define _GNU_SOURCE
#include <dlfcn.h>
#include <errno.h>
#include <pthread.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/syscall.h>
#include <ucontext.h>
#include <unistd.h>

#define WW_PAGE_SIZE 4096ULL
#define WW_MAX_RANGES 16384u
#define WW_MAX_ENTRIES 131072u
#define WW_MAX_REARM_PAGES 8192u
#define WW_MAX_FRAMES 14u
#define WW_ARCH_GET_FS 0x1003

extern size_t leap_allocator_static_tls_bytes(void);

typedef struct {
    uintptr_t start;
    uintptr_t end;
    uint8_t kind;
    uint8_t _pad[7];
} WwRange;

typedef struct {
    uintptr_t page;
    uint16_t offset_in_page;
    uint8_t kind;
    uint8_t nframes;
    uint8_t phase;
    uint8_t _pad[3];
    uintptr_t frames[WW_MAX_FRAMES];
} WwFaultEntry;

typedef struct {
    uint64_t attempt_id;
    uintptr_t base_addr;
    uintptr_t text_start;
    uintptr_t text_end;
    size_t nranges;
    size_t watched_bytes;
    size_t total_faults;
    size_t recorded;
    size_t overflow_unprotects;
    size_t unexpected_efaults;
    bool rearm_overflow;
} WwSummary;

typedef struct {
    bool active;
    bool zygote_active;
    uint8_t phase;
    bool logged_init;
    bool reported;
    bool rearm_overflow;
    bool use_base;
    uint64_t attempt_id;
    uint64_t next_attempt_id;
    uintptr_t base_addr;
    uintptr_t text_start;
    uintptr_t text_end;
    uintptr_t stack_low;
    uintptr_t stack_high;
    size_t nranges;
    size_t watched_bytes;
    size_t base_nranges;
    size_t base_watched_bytes;
    uintptr_t prev_pub_sealed;
    size_t total_faults;
    size_t recorded;
    size_t overflow_unprotects;
    size_t unexpected_efaults;
    size_t rearm_count;
    uintptr_t rearm_pages[WW_MAX_REARM_PAGES];
    WwRange ranges[WW_MAX_RANGES];
    WwRange base_ranges[WW_MAX_RANGES];
    WwFaultEntry entries[WW_MAX_ENTRIES];
} WatchState;

static WatchState* ww_state_ptr = NULL;
static uintptr_t ww_main_alt_lo = 0;
static uintptr_t ww_main_alt_hi = 0;
static uintptr_t ww_main_fs_base = 0;
static size_t ww_static_tls_bytes = 0;

static size_t ww_state_alloc_len(void) {
    return (sizeof(WatchState) + WW_PAGE_SIZE - 1ULL) & ~(WW_PAGE_SIZE - 1ULL);
}

static uintptr_t ww_current_fs_base(void) {
    uintptr_t fs = 0;
    (void)syscall(SYS_arch_prctl, WW_ARCH_GET_FS, &fs);
    return fs;
}

static bool ww_current_alt_stack(uintptr_t* lo, uintptr_t* hi) {
    stack_t old;
    memset(&old, 0, sizeof(old));
    if (sigaltstack(NULL, &old) == 0 && old.ss_sp != NULL && old.ss_size > 0) {
        *lo = (uintptr_t)old.ss_sp;
        *hi = *lo + old.ss_size;
        return true;
    }
    return false;
}

static void ww_main_stack_bounds(uintptr_t* lo, uintptr_t* hi) {
    pthread_attr_t attr;
    memset(&attr, 0, sizeof(attr));
    if (pthread_getattr_np(pthread_self(), &attr) != 0) {
        *lo = 0;
        *hi = 0;
        return;
    }
    void* low = NULL;
    size_t size = 0;
    (void)pthread_attr_getstack(&attr, &low, &size);
    (void)pthread_attr_destroy(&attr);
    *lo = (uintptr_t)low;
    *hi = *lo + size;
}

static void ww_mprotect_checked(uintptr_t start, size_t len, int prot, const char* ctx) {
    if (len == 0) return;
    if (mprotect((void*)start, len, prot) != 0) {
        int e = errno;
        fprintf(stderr, "write_watch: mprotect(%s, 0x%zx..0x%zx, prot=%d) failed: %s\n",
                ctx, (size_t)start, (size_t)(start + len), prot, strerror(e));
        abort();
    }
}

static const WwRange* ww_active_ranges(const WatchState* st, size_t* out_len) {
    if (__atomic_load_n(&st->use_base, __ATOMIC_ACQUIRE)) {
        *out_len = st->base_nranges;
        return st->base_ranges;
    }
    *out_len = st->nranges;
    return st->ranges;
}

static void ww_set_prot_ranges(const WatchState* st, int prot, const char* ctx) {
    size_t n = 0;
    const WwRange* r = ww_active_ranges(st, &n);
    for (size_t i = 0; i < n; i++) {
        if (r[i].end > r[i].start) {
            ww_mprotect_checked(r[i].start, r[i].end - r[i].start, prot, ctx);
        }
    }
}

void leap_ww_register_current_thread(void) {
    uintptr_t alo = 0, ahi = 0;
    if (ww_current_alt_stack(&alo, &ahi)) {
        __atomic_store_n(&ww_main_alt_lo, alo, __ATOMIC_RELEASE);
        __atomic_store_n(&ww_main_alt_hi, ahi, __ATOMIC_RELEASE);
    }
    uintptr_t fs = ww_current_fs_base();
    if (fs != 0) {
        __atomic_store_n(&ww_main_fs_base, fs, __ATOMIC_RELEASE);
    }
    if (__atomic_load_n(&ww_static_tls_bytes, __ATOMIC_ACQUIRE) == 0) {
        __atomic_store_n(&ww_static_tls_bytes, leap_allocator_static_tls_bytes(), __ATOMIC_RELEASE);
    }
}

void leap_ww_init_state(uintptr_t text_start, uintptr_t text_end) {
    if (__atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE) != NULL) return;
    size_t len = ww_state_alloc_len();
    void* raw = mmap(NULL, len, PROT_READ | PROT_WRITE,
                     MAP_PRIVATE | MAP_ANONYMOUS | MAP_NORESERVE, -1, 0);
    if (raw == MAP_FAILED) {
        fprintf(stderr, "write_watch: mmap WatchState (%zu bytes) failed: %s\n", len, strerror(errno));
        abort();
    }
    WatchState* st = (WatchState*)raw;
    Dl_info info;
    memset(&info, 0, sizeof(info));
    if (dladdr((const void*)&leap_ww_init_state, &info) != 0) {
        st->base_addr = (uintptr_t)info.dli_fbase;
    }
    st->text_start = text_start;
    st->text_end = text_end;
    ww_main_stack_bounds(&st->stack_low, &st->stack_high);
    st->next_attempt_id = 1;
    __atomic_store_n(&ww_state_ptr, st, __ATOMIC_RELEASE);
}

uint64_t leap_ww_next_attempt_id(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return 0;
    return __atomic_fetch_add(&st->next_attempt_id, 1, __ATOMIC_RELAXED);
}

size_t leap_ww_collect_thread_exclusions(uintptr_t* out_lo, uintptr_t* out_hi, size_t max) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return 0;
    size_t n = 0;
    #define PUSH_EX(lo_v, hi_v) do { \
        uintptr_t _l = (lo_v), _h = (hi_v); \
        if (_h > _l && n < max) { out_lo[n] = _l; out_hi[n] = _h; n++; } \
    } while (0)

    uintptr_t slo = (uintptr_t)st;
    PUSH_EX(slo, slo + ww_state_alloc_len());
    if (st->stack_high > st->stack_low) {
        PUSH_EX(st->stack_low, st->stack_high);
    }
    uintptr_t sp_page = ((uintptr_t)&slo) & ~(WW_PAGE_SIZE - 1ULL);
    PUSH_EX(sp_page, sp_page + WW_PAGE_SIZE);

    uintptr_t alo = 0, ahi = 0;
    if (ww_current_alt_stack(&alo, &ahi)) {
        PUSH_EX(alo, ahi);
    }
    uintptr_t malo = __atomic_load_n(&ww_main_alt_lo, __ATOMIC_ACQUIRE);
    uintptr_t mahi = __atomic_load_n(&ww_main_alt_hi, __ATOMIC_ACQUIRE);
    if (mahi > malo) {
        PUSH_EX(malo, mahi);
    }

    size_t tls_below = __atomic_load_n(&ww_static_tls_bytes, __ATOMIC_ACQUIRE);
    if (tls_below == 0) {
        tls_below = leap_allocator_static_tls_bytes();
        __atomic_store_n(&ww_static_tls_bytes, tls_below, __ATOMIC_RELEASE);
    }
    uintptr_t fs_list[2] = { ww_current_fs_base(), __atomic_load_n(&ww_main_fs_base, __ATOMIC_ACQUIRE) };
    for (int i = 0; i < 2; i++) {
        uintptr_t fs = fs_list[i];
        if (fs != 0) {
            uintptr_t lo = fs > tls_below ? fs - tls_below : 0;
            PUSH_EX(lo, fs + WW_PAGE_SIZE);
        }
    }
    #undef PUSH_EX
    return n;
}

bool leap_ww_is_active(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    return st != NULL && __atomic_load_n(&st->active, __ATOMIC_ACQUIRE);
}

size_t leap_ww_nranges(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    return st != NULL ? st->nranges : 0;
}

size_t leap_ww_base_nranges(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    return st != NULL ? st->base_nranges : 0;
}

bool leap_ww_claim_logged_init(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return false;
    return !__atomic_exchange_n(&st->logged_init, true, __ATOMIC_RELAXED);
}

size_t leap_ww_copy_ranges(WwRange* out, size_t max) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return 0;
    size_t n = st->nranges < max ? st->nranges : max;
    if (n > 0) memcpy(out, st->ranges, n * sizeof(WwRange));
    return n;
}

void leap_ww_set_base_ranges(const WwRange* ranges, size_t count, size_t watched_bytes) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    if (count > WW_MAX_RANGES) {
        fprintf(stderr, "write_watch: %zu base ranges exceed MAX_RANGES (%u); aborting\n",
                count, WW_MAX_RANGES);
        abort();
    }
    if (count > 0) memcpy(st->base_ranges, ranges, count * sizeof(WwRange));
    st->base_nranges = count;
    st->base_watched_bytes = watched_bytes;
}

void leap_ww_rearm_zygote_dirty(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL || !__atomic_load_n(&st->active, __ATOMIC_ACQUIRE)) return;
    size_t dirty = __atomic_exchange_n(&st->rearm_count, 0, __ATOMIC_ACQ_REL);
    if (dirty > WW_MAX_REARM_PAGES) dirty = WW_MAX_REARM_PAGES;
    for (size_t i = 0; i < dirty; i++) {
        uintptr_t page = st->rearm_pages[i];
        if (page != 0) {
            ww_mprotect_checked(page, WW_PAGE_SIZE, PROT_READ, "zygote-rearm-before-fork");
        }
    }
}

void leap_ww_arm_zygote_base_if_inactive(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    if (!__atomic_load_n(&st->active, __ATOMIC_ACQUIRE)) {
        __atomic_store_n(&st->use_base, true, __ATOMIC_RELEASE);
        __atomic_store_n(&st->active, true, __ATOMIC_RELEASE);
        ww_set_prot_ranges(st, PROT_READ, "zygote-base-rearm");
        __atomic_store_n(&st->zygote_active, true, __ATOMIC_RELEASE);
    }
}

void leap_ww_install_ranges_and_arm(
    const WwRange* merged, size_t merged_count, size_t watched_bytes,
    uintptr_t cur_pub_sealed, bool watch_zygote, bool use_base,
    const WwRange* newly_found, size_t newly_count
) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    if (merged_count > WW_MAX_RANGES) {
        fprintf(stderr, "write_watch: %zu watched ranges exceed MAX_RANGES (%u); aborting\n",
                merged_count, WW_MAX_RANGES);
        abort();
    }
    bool already_active = __atomic_load_n(&st->active, __ATOMIC_ACQUIRE);
    if (merged_count > 0) memcpy(st->ranges, merged, merged_count * sizeof(WwRange));
    st->nranges = merged_count;
    st->watched_bytes = watched_bytes;
    st->prev_pub_sealed = cur_pub_sealed;

    if (st->base_nranges == 0) {
        if (merged_count > 0) memcpy(st->base_ranges, merged, merged_count * sizeof(WwRange));
        st->base_nranges = merged_count;
        st->base_watched_bytes = watched_bytes;
    }

    if (watch_zygote) {
        __atomic_store_n(&st->use_base, use_base, __ATOMIC_RELEASE);
        __atomic_store_n(&st->active, true, __ATOMIC_RELEASE);
        if (already_active) {
            for (size_t i = 0; i < newly_count; i++) {
                if (newly_found[i].end > newly_found[i].start) {
                    ww_mprotect_checked(newly_found[i].start,
                                        newly_found[i].end - newly_found[i].start,
                                        PROT_READ, "zygote-incremental-arm");
                }
            }
        } else {
            ww_set_prot_ranges(st, PROT_READ, "zygote-arm");
        }
        __atomic_store_n(&st->zygote_active, true, __ATOMIC_RELEASE);
    }
}

static void ww_remove_interval(WwRange* arr, size_t* count_io, size_t* bytes_io,
                               uintptr_t lo, uintptr_t hi) {
    size_t n = *count_io;
    size_t out = 0;
    size_t removed = 0;
    for (size_t i = 0; i < n; i++) {
        WwRange r = arr[i];
        if (r.end <= lo || r.start >= hi) {
            arr[out++] = r;
            continue;
        }
        uintptr_t cut_lo = r.start > lo ? r.start : lo;
        uintptr_t cut_hi = r.end < hi ? r.end : hi;
        if (cut_hi > cut_lo) removed += (cut_hi - cut_lo);
        if (r.start < lo && r.end > hi) {
            if (n + 1 > WW_MAX_RANGES) {
                fprintf(stderr, "write_watch: retire split exceeds MAX_RANGES (%u)\n", WW_MAX_RANGES);
                abort();
            }
            // Shift tail right by 1 to preserve sorted order.
            memmove(&arr[i + 2], &arr[i + 1], (n - i - 1) * sizeof(WwRange));
            arr[out++] = (WwRange){ r.start, lo, r.kind, {0} };
            arr[i + 1] = (WwRange){ hi, r.end, r.kind, {0} };
            n++;
        } else if (r.start < lo) {
            arr[out++] = (WwRange){ r.start, lo, r.kind, {0} };
        } else if (r.end > hi) {
            arr[out++] = (WwRange){ hi, r.end, r.kind, {0} };
        }
    }
    *count_io = out;
    if (removed >= *bytes_io) *bytes_io = 0;
    else *bytes_io -= removed;
}

// Memory rule 1: retire a released `pub_arena` page range from watch tracking and rearming
// immediately before `MADV_DONTNEED` + `PROT_NONE`.
void leap_ww_retire_range(uintptr_t start, size_t len) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL || len == 0) return;
    uintptr_t lo = start & ~(WW_PAGE_SIZE - 1ULL);
    uintptr_t hi = (start + len + WW_PAGE_SIZE - 1ULL) & ~(WW_PAGE_SIZE - 1ULL);
    ww_remove_interval(st->ranges, &st->nranges, &st->watched_bytes, lo, hi);
    ww_remove_interval(st->base_ranges, &st->base_nranges, &st->base_watched_bytes, lo, hi);
    size_t rc = __atomic_load_n(&st->rearm_count, __ATOMIC_ACQUIRE);
    if (rc > WW_MAX_REARM_PAGES) rc = WW_MAX_REARM_PAGES;
    for (size_t i = 0; i < rc; i++) {
        uintptr_t p = st->rearm_pages[i];
        if (p >= lo && p < hi) st->rearm_pages[i] = 0;
    }
}

void leap_ww_on_fork_child_early(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    __atomic_store_n(&st->zygote_active, false, __ATOMIC_RELEASE);
    __atomic_store_n(&st->reported, false, __ATOMIC_RELEASE);
    __atomic_store_n(&st->rearm_overflow, false, __ATOMIC_RELEASE);
    __atomic_store_n(&st->phase, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&st->total_faults, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&st->recorded, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&st->overflow_unprotects, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&st->unexpected_efaults, 0, __ATOMIC_RELAXED);
    __atomic_store_n(&st->rearm_count, 0, __ATOMIC_RELAXED);
}

void leap_ww_in_child_reset(uint64_t attempt_id, bool watch_lane) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    __atomic_store_n(&st->zygote_active, false, __ATOMIC_RELEASE);
    st->attempt_id = attempt_id;
    if (!watch_lane) {
        if (__atomic_exchange_n(&st->active, false, __ATOMIC_ACQ_REL)) {
            ww_set_prot_ranges(st, PROT_READ | PROT_WRITE, "child-unprotect");
        }
    }
}

void leap_ww_arm_lane(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    __atomic_store_n(&st->use_base, false, __ATOMIC_RELEASE);
    __atomic_store_n(&st->active, true, __ATOMIC_RELEASE);
    ww_set_prot_ranges(st, PROT_READ, "lane-arm");
}

void leap_ww_arm_zygote(bool use_base) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    if (!__atomic_load_n(&st->active, __ATOMIC_ACQUIRE)) {
        __atomic_store_n(&st->use_base, use_base, __ATOMIC_RELEASE);
        __atomic_store_n(&st->active, true, __ATOMIC_RELEASE);
        ww_set_prot_ranges(st, PROT_READ, "zygote-arm-after-fork");
    }
    __atomic_store_n(&st->zygote_active, true, __ATOMIC_RELEASE);
}

void leap_ww_disarm(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    __atomic_store_n(&st->zygote_active, false, __ATOMIC_RELEASE);
    if (__atomic_exchange_n(&st->active, false, __ATOMIC_ACQ_REL)) {
        ww_set_prot_ranges(st, PROT_READ | PROT_WRITE, "disarm");
    }
}

void leap_ww_set_phase(uint8_t phase) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    uint8_t prev = __atomic_exchange_n(&st->phase, phase, __ATOMIC_ACQ_REL);
    if (prev == 0 && phase == 1
        && __atomic_load_n(&st->active, __ATOMIC_ACQUIRE)
        && !__atomic_load_n(&st->zygote_active, __ATOMIC_ACQUIRE)) {
        size_t count = __atomic_exchange_n(&st->rearm_count, 0, __ATOMIC_ACQ_REL);
        if (count > WW_MAX_REARM_PAGES) count = WW_MAX_REARM_PAGES;
        for (size_t i = 0; i < count; i++) {
            uintptr_t page = st->rearm_pages[i];
            if (page != 0) {
                ww_mprotect_checked(page, WW_PAGE_SIZE, PROT_READ, "lane-phase1-rearm");
            }
        }
    }
}

void leap_ww_note_unexpected_efault(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return;
    __atomic_fetch_add(&st->unexpected_efaults, 1, __ATOMIC_RELAXED);
}

bool leap_ww_handle_segv(uintptr_t addr, const void* context) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL || !__atomic_load_n(&st->active, __ATOMIC_ACQUIRE)) return false;

    const ucontext_t* uc = (const ucontext_t*)context;
    uintptr_t err = (uintptr_t)uc->uc_mcontext.gregs[REG_ERR];
    if ((err & 2ULL) == 0) return false;

    size_t nranges = 0;
    const WwRange* ranges = ww_active_ranges(st, &nranges);
    size_t lo = 0, hi = nranges;
    bool found = false;
    WwRange range = {0, 0, 0, {0}};
    while (lo < hi) {
        size_t mid = lo + (hi - lo) / 2;
        WwRange r = ranges[mid];
        if (addr < r.start) {
            hi = mid;
        } else if (addr >= r.end) {
            lo = mid + 1;
        } else {
            range = r;
            found = true;
            break;
        }
    }
    if (!found) return false;

    uintptr_t page = addr & ~(WW_PAGE_SIZE - 1ULL);
    int rw = PROT_READ | PROT_WRITE;
    int rc = mprotect((void*)page, WW_PAGE_SIZE, rw);
    uint8_t phase = __atomic_load_n(&st->phase, __ATOMIC_RELAXED);
    if (rc == 0) {
        if (phase == 0 || __atomic_load_n(&st->zygote_active, __ATOMIC_RELAXED)) {
            size_t rslot = __atomic_fetch_add(&st->rearm_count, 1, __ATOMIC_RELAXED);
            if (rslot < WW_MAX_REARM_PAGES) {
                st->rearm_pages[rslot] = page;
            } else {
                __atomic_store_n(&st->rearm_overflow, true, __ATOMIC_RELEASE);
            }
        }
    } else {
        __atomic_fetch_add(&st->overflow_unprotects, 1, __ATOMIC_RELAXED);
        bool ok = false;
        static const size_t spans[2] = { 64ULL * 1024, 2ULL * 1024 * 1024 };
        for (int i = 0; i < 2; i++) {
            size_t span = spans[i];
            uintptr_t s = page & ~(span - 1ULL);
            if (s < range.start) s = range.start;
            uintptr_t e = s + span;
            if (e < s || e > range.end) e = range.end;
            if (e > s && mprotect((void*)s, e - s, rw) == 0) {
                ok = true;
                break;
            }
        }
        if (!ok) {
            (void)mprotect((void*)range.start, range.end - range.start, rw);
        }
    }

    uintptr_t rip = (uintptr_t)uc->uc_mcontext.gregs[REG_RIP];
    uintptr_t rbp = (uintptr_t)uc->uc_mcontext.gregs[REG_RBP];
    uintptr_t rsp = (uintptr_t)uc->uc_mcontext.gregs[REG_RSP];

    uintptr_t frames[WW_MAX_FRAMES];
    memset(frames, 0, sizeof(frames));
    frames[0] = rip;
    size_t nframes = 1;

    if (st->stack_high > st->stack_low && rsp >= st->stack_low && rsp < st->stack_high) {
        uintptr_t cur = rbp;
        while (nframes < WW_MAX_FRAMES && cur >= rsp && cur + 16ULL <= st->stack_high && (cur & 7ULL) == 0) {
            const uintptr_t* p = (const uintptr_t*)cur;
            uintptr_t next_rbp = p[0];
            uintptr_t ret_ip = p[1];
            if (ret_ip == 0) break;
            frames[nframes++] = ret_ip;
            if (next_rbp <= cur) break;
            cur = next_rbp;
        }
        if (nframes < 6 && st->text_end > st->text_start) {
            uintptr_t sp = (rsp + 7ULL) & ~7ULL;
            uintptr_t limit = sp + 2048ULL;
            if (limit < sp || limit > st->stack_high) limit = st->stack_high;
            while (sp + 8ULL <= limit && nframes < WW_MAX_FRAMES) {
                uintptr_t w = *(const uintptr_t*)sp;
                if (w >= st->text_start && w < st->text_end) {
                    frames[nframes++] = w;
                }
                sp += 8ULL;
            }
        }
    }

    __atomic_fetch_add(&st->total_faults, 1, __ATOMIC_RELAXED);
    size_t slot = __atomic_fetch_add(&st->recorded, 1, __ATOMIC_RELAXED);
    if (slot < WW_MAX_ENTRIES) {
        WwFaultEntry* e = &st->entries[slot];
        e->page = page;
        e->offset_in_page = (uint16_t)(addr & (WW_PAGE_SIZE - 1ULL));
        e->kind = range.kind;
        e->nframes = (uint8_t)nframes;
        e->phase = phase;
        memcpy(e->frames, frames, sizeof(frames));
    }
    return true;
}

bool leap_ww_finish_snapshot(WwSummary* out) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return false;
    if (__atomic_exchange_n(&st->reported, true, __ATOMIC_ACQ_REL)) return false;
    leap_ww_disarm();
    out->attempt_id = st->attempt_id;
    out->base_addr = st->base_addr;
    out->text_start = st->text_start;
    out->text_end = st->text_end;
    out->nranges = st->nranges;
    out->watched_bytes = st->watched_bytes;
    out->total_faults = __atomic_load_n(&st->total_faults, __ATOMIC_RELAXED);
    size_t rec = __atomic_load_n(&st->recorded, __ATOMIC_RELAXED);
    out->recorded = rec < WW_MAX_ENTRIES ? rec : WW_MAX_ENTRIES;
    out->overflow_unprotects = __atomic_load_n(&st->overflow_unprotects, __ATOMIC_RELAXED);
    out->unexpected_efaults = __atomic_load_n(&st->unexpected_efaults, __ATOMIC_RELAXED);
    out->rearm_overflow = __atomic_load_n(&st->rearm_overflow, __ATOMIC_ACQUIRE);
    return true;
}

bool leap_ww_get_entry(size_t idx, WwFaultEntry* out) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL || idx >= WW_MAX_ENTRIES) return false;
    *out = st->entries[idx];
    return true;
}

size_t leap_ww_format_dladdr(uintptr_t ip, char* buf, size_t cap) {
    if (buf == NULL || cap == 0) return 0;
    Dl_info info;
    memset(&info, 0, sizeof(info));
    if (dladdr((const void*)ip, &info) == 0 || info.dli_fname == NULL) return 0;
    const char* slash = strrchr(info.dli_fname, '/');
    const char* short_name = slash ? slash + 1 : info.dli_fname;
    uintptr_t fbase = (uintptr_t)info.dli_fbase;
    uintptr_t off = ip >= fbase ? ip - fbase : 0;
    int n = snprintf(buf, cap, "%s+0x%zx", short_name, (size_t)off);
    if (n <= 0) return 0;
    return (size_t)n >= cap ? cap - 1 : (size_t)n;
}

size_t leap_ww_total_faults(void) {
    WatchState* st = __atomic_load_n(&ww_state_ptr, __ATOMIC_ACQUIRE);
    if (st == NULL) return 0;
    return __atomic_load_n(&st->total_faults, __ATOMIC_ACQUIRE);
}

static void ww_test_segv_handler(int sig, siginfo_t* info, void* ctx) {
    uintptr_t addr = info != NULL ? (uintptr_t)info->si_addr : 0;
    if (leap_ww_handle_segv(addr, ctx)) {
        return;
    }
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_handler = SIG_DFL;
    sigemptyset(&sa.sa_mask);
    sigaction(sig, &sa, NULL);
    raise(sig);
}

void leap_ww_install_test_segv_handler(void) {
    struct sigaction sa;
    memset(&sa, 0, sizeof(sa));
    sa.sa_sigaction = ww_test_segv_handler;
    sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigemptyset(&sa.sa_mask);
    if (sigaction(SIGSEGV, &sa, NULL) != 0) {
        fprintf(stderr, "write_watch: sigaction(SIGSEGV) failed: %s\n", strerror(errno));
        abort();
    }
}
