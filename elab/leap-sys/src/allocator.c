#include <mimalloc.h>
#include <mimalloc/types.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

extern void _mi_theap_default_set(mi_theap_t* theap);
extern void* _mi_meta_zalloc(size_t size, mi_memid_t* pmemid);
extern void _mi_meta_free(void* p, size_t size, mi_memid_t memid);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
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

void leap_allocator_after_fork(void) {
    // Disallow carving new pages from inherited zygote arenas so post-fork allocations and
    // internal allocator metadata come from fresh OS mappings with zero CoW faults on the zygote heap.
    mi_option_set(mi_option_disallow_arena_alloc, 1);

    // Ensure the head of `mi_meta_pages` is a fresh OS-mapped lane meta-page (not an inherited
    // zygote arena meta-page at `< 0x4000_0000_0000`). When the initial meta-page was sealed and
    // no later zygote thread opened another one, the first probe allocates a fresh OS meta-page
    // immediately (read-only scan of the sealed zygote page) and frees the probe block back to it.
    // If a zygote thread did open a later meta-page, draining it only in the child leaks 0 bytes
    // in the zygote and still guarantees `sp`, `t1`, and `t2` live on fresh lane OS pages.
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
            _mi_meta_free(p, 128, memid);
            break;
        }
    }

    // Give the lane its own `mi_subproc_t`, `mi_heap_t`, and `mi_theap_t` allocated entirely on
    // fresh lane OS pages/meta-pages so stats, page queues, and `mi_collect(true)` arena walks
    // never write to or scan inherited zygote mimalloc structures.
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

    // Bootstrap `sp->heap_main` and `__mi_theap_main` to `h1`/`t1` (calling `_mi_theap_default_set`
    // twice because the first call restores `__mi_theap_main` to `theap_old` when `theap_old` was
    // the previous main theap).
    h1->subproc = sp;
    mi_atomic_store_ptr_release(mi_heap_t, &sp->heap_main, h1);
    mi_subproc_add_current_thread(sp_id);
    _mi_theap_default_set(t1);
    _mi_theap_default_set(t1);

    // Allocate the lane's permanent main heap `h2` from `t1` (fresh lane OS page, not the zygote's
    // `heap_main`) and make its `t2` (fresh lane meta-page) both default and main theap.
    mi_heap_t* h2 = mi_heap_new();
    if (h2 != NULL) {
        mi_theap_t* t2 = mi_heap_theap(h2);
        if (t2 != NULL) {
            mi_atomic_store_ptr_release(mi_heap_t, &sp->heap_main, h2);
            _mi_theap_default_set(t2);
        }
    }
}
