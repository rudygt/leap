#include <mimalloc.h>

extern void _mi_theap_default_set(mi_theap_t* theap);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

void leap_allocator_after_fork(void) {
    // Disallow carving new pages from inherited zygote arenas so post-fork allocations and
    // internal allocator metadata come from fresh OS mappings with zero CoW faults on the zygote heap.
    mi_option_set(mi_option_disallow_arena_alloc, 1);
    mi_heap_t* h = mi_heap_new();
    if (h != NULL) {
        mi_theap_t* t = mi_heap_theap(h);
        if (t != NULL) {
            _mi_theap_default_set(t);
        }
    }
}
