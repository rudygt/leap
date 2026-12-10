#include <mimalloc.h>
#include <mimalloc/types.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

extern void _mi_theap_default_set(mi_theap_t* theap);
extern void* _mi_meta_zalloc(size_t size, mi_memid_t* pmemid);
extern void _mi_meta_free(void* p, size_t size, mi_memid_t memid);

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

// Drain the zygote's initial mimalloc meta-page once before the first fork (at most 64 KiB once
// per build) so forked lanes immediately allocate a fresh OS-mapped meta-page on their first
// `_mi_meta_zalloc` without writing to the zygote's initial meta-page.
void leap_allocator_seal_meta(void) {
    static bool sealed = false;
    if (sealed) {
        return;
    }
    sealed = true;
    drain_active_meta_page();
}

static void switch_to_fresh_subproc(bool record_zygote_meta) {
    mi_option_set(mi_option_disallow_arena_alloc, 1);

    // Ensure the head of `mi_meta_pages` is a fresh OS-mapped meta-page (not an inherited zygote
    // arena meta-page at `< 0x4000_0000_0000` and not the zygote's post-fork meta-page).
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
        if ((uintptr_t)memid.mem.meta.meta_page >= (uintptr_t)0x400000000000ULL
            && memid.mem.meta.meta_page != zygote_post_meta_page)
        {
            fresh_meta_page = memid.mem.meta.meta_page;
            _mi_meta_free(p, 128, memid);
            break;
        }
    }

    mi_subproc_id_t sp_id = mi_subproc_new();
    mi_subproc_t* sp = (mi_subproc_t*)sp_id._mi_subproc_id;
    mi_heap_t* h1 = mi_heap_new();
    if (sp == NULL || h1 == NULL) {
        return;
    }
    mi_theap_t* t1 = mi_heap_theap(h1);
    if (t1 == NULL) {
        return;
    }

    // Bootstrap `sp->heap_main`, `t1->tld->subproc`, and `__mi_theap_main` to `h1`/`t1`.
    // Updating `t1->tld->subproc` directly (instead of `mi_subproc_add_current_thread`) works both
    // from `subproc_main` and from a zygote that has already switched to a post-fork subproc, and
    // avoids writing to the parent's `subproc->thread_count`.
    h1->subproc = sp;
    mi_atomic_store_ptr_release(mi_heap_t, &sp->heap_main, h1);
    t1->tld->subproc = sp;
    t1->tld->thread_seq = mi_atomic_increment_relaxed(&sp->thread_total_count);
    mi_atomic_increment_relaxed(&sp->thread_count);
    _mi_theap_default_set(t1);
    _mi_theap_default_set(t1);

    // Allocate the permanent main heap `h2` from `t1` (fresh OS page) and make its `t2` (fresh
    // meta-page) both default and main theap.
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
        drain_active_meta_page();
    }
}

void leap_allocator_after_fork(void) {
    switch_to_fresh_subproc(false);
}

// Switch the zygote's default allocator to a fresh `mi_subproc_t` + `mi_heap_t` + `mi_theap_t`
// once right after the first fork so post-fork zygote allocations (including `fs::read` buffers,
// `pollfd`s, and newly installed modules) never carve from or write to the frozen base's arenas.
void leap_allocator_zygote_after_first_fork(void) {
    static bool switched = false;
    if (switched) {
        return;
    }
    switched = true;
    // Keep the zygote in `subproc_main` (so freeing a pre-fork allocation does not spin in
    // `_mi_arenas_page_unabandon`), while disallowing arena allocation and switching to a fresh
    // default heap/theap on OS-mapped pages so all post-fork allocations stay disjoint from the
    // frozen base.
    mi_option_set(mi_option_disallow_arena_alloc, 1);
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
        if ((uintptr_t)memid.mem.meta.meta_page >= (uintptr_t)0x400000000000ULL) {
            zygote_post_meta_page = memid.mem.meta.meta_page;
            _mi_meta_free(p, 128, memid);
            break;
        }
    }
    mi_heap_t* h = mi_heap_new();
    if (h != NULL) {
        mi_theap_t* t = mi_heap_theap(h);
        if (t != NULL) {
            _mi_theap_default_set(t);
            _mi_theap_default_set(t);
        }
    }
    drain_active_meta_page();
}

// Collect only the calling thread's current default heap (`mi_heap_collect`) without walking
// `subproc_main.arenas[]` (which belong to the frozen base).
void leap_allocator_collect_default_heap(bool force) {
    // Only collect when the zygote has not yet frozen the base; once post-base,
    // `subproc_main.arenas[]` hold the frozen base and must not be purged.
    if (zygote_post_meta_page == NULL) {
        mi_collect(force);
    }
}
