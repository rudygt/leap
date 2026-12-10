#include <mimalloc.h>
#include <mimalloc/types.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

extern void _mi_theap_default_set(mi_theap_t* theap);
extern mi_theap_t* _mi_theap_default_safe(void);
extern mi_subproc_t* _mi_subproc_main(void);
extern mi_heap_t* _mi_subproc_heap_main(mi_subproc_t* subproc);
extern mi_threadid_t _mi_thread_id(void);
extern mi_theap_t* _mi_theap_create(mi_heap_t* heap, mi_tld_t* tld);
extern void* _mi_meta_zalloc(size_t size, mi_memid_t* pmemid);
extern void _mi_meta_free(void* p, size_t size, mi_memid_t memid);
extern _Atomic(mi_page_t**)* _mi_page_map;

// Matches the prefix of `mi_meta_page_t` in mimalloc v3 `arena-meta.c`.
typedef struct leap_mi_meta_page_prefix_s {
    void* next;
    mi_memid_t memid;
} leap_mi_meta_page_prefix_t;

static bool base_frozen = false;
static void* zygote_post_meta_page = NULL;

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

static void drain_active_meta_page(void) {
    for (int i = 0; i < 512; i++) {
        mi_memid_t memid;
        void* p = _mi_meta_zalloc(128, &memid);
        if (p == NULL || memid.memkind != MI_MEM_META) {
            break;
        }
        if (memid.mem.meta.block_index + memid.mem.meta.block_count >= 512) {
            break;
        }
    }
}

void leap_allocator_seal_meta(void) {
    if (base_frozen) {
        return;
    }
    drain_active_meta_page();
}

bool leap_allocator_base_frozen(void) {
    return base_frozen;
}

uintptr_t leap_allocator_page_map_base(void) {
    return (uintptr_t)_mi_page_map;
}

static bool is_fresh_os_meta_page(void* mp) {
    if (mp == NULL || mp == zygote_post_meta_page) {
        return false;
    }
    const leap_mi_meta_page_prefix_t* hdr = (const leap_mi_meta_page_prefix_t*)mp;
    return hdr->memid.memkind == MI_MEM_OS;
}

// Detach all previously opened arenas from `subproc_main` and `heap_main`, drain any inherited
// partially-filled meta-pages onto a fresh OS meta-page, and switch the calling thread onto a
// fresh `mi_tld_t` + `mi_theap_t` for `heap_main`.
//
// Staying in `subproc_main` / `heap_main` guarantees that every thread subsequently spawned in
// this process (e.g. `par::map`, `Tracker`, `IO.Task`, M2c worker threads) shares the same
// `heap_main` and `arena_pages[]`, so cross-thread frees never resolve `page->heap == NULL`
// against a mismatched subproc, while zero frozen arenas or inherited meta-pages are ever written.
static void detach_and_switch_main_theap(bool record_zygote_meta) {
    mi_subproc_t* sp = _mi_subproc_main();
    if (sp == NULL) {
        return;
    }
    mi_heap_t* h = _mi_subproc_heap_main(sp);
    if (h == NULL) {
        return;
    }

    // Clear all inherited arenas and abandoned-page indices in `.bss` (`subproc_main` & `heap_main`)
    // without touching any frozen arena or meta-page memory.
    size_t n = mi_atomic_load_relaxed(&sp->arena_count);
    for (size_t i = 0; i < n; i++) {
        mi_atomic_store_ptr_release(mi_arena_t, &sp->arenas[i], NULL);
        mi_atomic_store_ptr_release(mi_arena_pages_t, &h->arena_pages[i], NULL);
    }
    mi_atomic_store_release(&sp->arena_count, 0);
    for (size_t b = 0; b < MI_BIN_COUNT; b++) {
        mi_atomic_store_relaxed(&h->abandoned_count[b], 0);
    }
    h->os_abandoned_pages = NULL;
    // Unlink inherited frozen theaps from `h->theaps` (`.bss`) so `_mi_theap_create` does not
    // write `old_head->hprev` on a frozen meta-page.
    h->theaps = NULL;

    // Force `mi_meta_page_zalloc` to allocate fresh meta-pages from the OS instead of arenas while
    // bootstrapping the fresh TLD and theap.
    mi_option_set(mi_option_disallow_arena_alloc, 1);

    // Drain any inherited partially-filled meta-pages until `_mi_meta_zalloc` pushes a brand-new
    // OS-mapped meta-page at the head of the global meta-page list.
    void* fresh_meta_page = NULL;
    for (int i = 0; i < 4096; i++) {
        mi_memid_t memid;
        void* p = _mi_meta_zalloc(128, &memid);
        if (p == NULL) {
            break;
        }
        if (memid.memkind != MI_MEM_META) {
            _mi_meta_free(p, 128, memid);
            break;
        }
        if (is_fresh_os_meta_page(memid.mem.meta.meta_page)) {
            fresh_meta_page = memid.mem.meta.meta_page;
            _mi_meta_free(p, 128, memid);
            break;
        }
    }

    mi_memid_t tld_memid;
    mi_tld_t* new_tld = (mi_tld_t*)_mi_meta_zalloc(sizeof(mi_tld_t), &tld_memid);
    if (new_tld == NULL) {
        mi_option_set(mi_option_disallow_arena_alloc, 0);
        return;
    }
    new_tld->thread_id = _mi_thread_id();
    new_tld->thread_seq = mi_atomic_increment_relaxed(&sp->thread_total_count);
    new_tld->numa_node = 0;
    new_tld->subproc = sp;
    new_tld->theaps = NULL;
    new_tld->is_in_threadpool = false;
    new_tld->memid = tld_memid;
    mi_atomic_increment_relaxed(&sp->thread_count);

    mi_theap_t* t = _mi_theap_create(h, new_tld);
    if (t == NULL) {
        mi_option_set(mi_option_disallow_arena_alloc, 0);
        return;
    }
    _mi_theap_default_set(t);
    _mi_theap_default_set(t);

    if (record_zygote_meta) {
        zygote_post_meta_page = fresh_meta_page;
        base_frozen = true;
    }

    // Re-enable arena allocation so the post-freeze heap allocates 32 MiB arenas in `sp->arenas[]`.
    mi_option_set(mi_option_disallow_arena_alloc, 0);
}

void leap_allocator_after_fork(void) {
    // Restore 64 KiB purging in lanes to keep per-lane peak memory low.
    mi_option_set(mi_option_allow_thp, 1);
    detach_and_switch_main_theap(false);
}

void leap_allocator_zygote_after_first_fork(void) {
    if (base_frozen) {
        return;
    }
    // Keep 2 MiB THP granularity on purges in the zygote post-base heap so purges never split
    // huge pages and bloat page-table entries inherited across forks.
    mi_option_set(mi_option_allow_thp, 2);
    detach_and_switch_main_theap(true);
}

void leap_allocator_zygote_restore_after_lanes(void) {
    mi_option_set(mi_option_allow_thp, 1);
    base_frozen = false;
}

// Collect only the calling thread active heap once the base is frozen.
void leap_allocator_collect_default_heap(bool force) {
    if (!base_frozen) {
        mi_collect(force);
    } else {
        mi_theap_collect(mi_theap_get_default(), force);
    }
}
