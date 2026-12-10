#include <mimalloc.h>
#include <mimalloc/types.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

extern void _mi_theap_default_set(mi_theap_t* theap);
extern mi_theap_t* _mi_theap_default_safe(void);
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
static mi_theap_t* zygote_pre_theap = NULL;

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

static void switch_to_fresh_subproc(bool record_zygote_meta) {
    // Force `mi_meta_page_zalloc` to allocate fresh meta-pages from the OS instead of
    // `subproc_main` arenas while bootstrapping the new subproc and its TLD/theap.
    mi_option_set(mi_option_disallow_arena_alloc, 1);

    // Drain any inherited partially-filled meta-pages until `_mi_meta_zalloc` opens a brand-new
    // OS-mapped meta-page (`hdr->memid.memkind == MI_MEM_OS` and not the zygote page).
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

    mi_subproc_id_t sp_id = mi_subproc_new();
    mi_subproc_t* sp = (mi_subproc_t*)sp_id._mi_subproc_id;
    if (sp == NULL) {
        mi_option_set(mi_option_disallow_arena_alloc, 0);
        return;
    }

    // Allocate a brand-new `mi_tld_t` on the fresh OS meta-page so neither the zygote nor a
    // forked lane ever mutates `subproc_main` or an inherited `mi_tld_t`.
    mi_tld_t* old_tld = _mi_theap_default_safe()->tld;
    mi_memid_t tld_memid;
    mi_tld_t* new_tld = (mi_tld_t*)_mi_meta_zalloc(sizeof(mi_tld_t), &tld_memid);
    if (new_tld == NULL) {
        mi_option_set(mi_option_disallow_arena_alloc, 0);
        return;
    }
    new_tld->thread_id = old_tld->thread_id;
    new_tld->thread_seq = mi_atomic_increment_relaxed(&sp->thread_total_count);
    new_tld->numa_node = old_tld->numa_node;
    new_tld->subproc = sp;
    new_tld->theaps = NULL;
    new_tld->is_in_threadpool = old_tld->is_in_threadpool;
    new_tld->memid = tld_memid;
    mi_atomic_increment_relaxed(&sp->thread_count);

    mi_heap_t* h1 = mi_heap_new();
    if (h1 == NULL) {
        mi_option_set(mi_option_disallow_arena_alloc, 0);
        return;
    }
    mi_theap_t* t1 = mi_heap_theap(h1);
    if (t1 == NULL) {
        mi_option_set(mi_option_disallow_arena_alloc, 0);
        return;
    }
    h1->subproc = sp;
    t1->tld = new_tld;
    t1->tnext = NULL;
    t1->tprev = NULL;
    new_tld->theaps = t1;
    mi_atomic_store_ptr_release(mi_heap_t, &sp->heap_main, h1);
    _mi_theap_default_set(t1);
    _mi_theap_default_set(t1);

    // Allocate the permanent main heap `h2` under `new_tld`/`sp` so its theap and page queues live
    // entirely on the fresh post-fork OS meta-page and subproc.
    mi_heap_t* h2 = mi_heap_new();
    if (h2 != NULL) {
        mi_theap_t* t2 = mi_heap_theap(h2);
        if (t2 != NULL) {
            mi_atomic_store_ptr_release(mi_heap_t, &sp->heap_main, h2);
            _mi_theap_default_set(t2);
        }
    }

    if (record_zygote_meta) {
        zygote_post_meta_page = fresh_meta_page;
        base_frozen = true;
    }

    // Re-enable arena allocation so the new subproc allocates its own 32 MiB arenas in
    // `sp->arenas[]` instead of a separate `mmap` VMA per 64 KiB page.
    mi_option_set(mi_option_disallow_arena_alloc, 0);
}

void leap_allocator_after_fork(void) {
    switch_to_fresh_subproc(false);
}

void leap_allocator_zygote_after_first_fork(void) {
    if (base_frozen) {
        return;
    }
    zygote_pre_theap = _mi_theap_default_safe();
    switch_to_fresh_subproc(true);
}

void leap_allocator_zygote_restore_after_lanes(void) {
    if (zygote_pre_theap != NULL) {
        _mi_theap_default_set(zygote_pre_theap);
        zygote_pre_theap = NULL;
        base_frozen = false;
    }
}

// Collect only the calling thread active heap once the base is frozen, avoiding walking
// `subproc_main.arenas[]` (which hold the frozen base).
void leap_allocator_collect_default_heap(bool force) {
    if (!base_frozen) {
        mi_collect(force);
    } else {
        mi_theap_collect(mi_theap_get_default(), force);
    }
}
