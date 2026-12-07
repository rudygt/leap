#include <mimalloc.h>

extern void _mi_theap_default_set(mi_theap_t* theap);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

void leap_allocator_after_fork(void) {
    mi_arena_id_t arena = 0;
    mi_heap_t* h = NULL;
    static const size_t sizes[] = {
        8ULL * 1024 * 1024 * 1024,
        4ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        if (mi_reserve_os_memory_ex(sizes[i], false, false, true, &arena) == 0) {
            h = mi_heap_new_in_arena(arena);
            if (h != NULL) break;
        }
    }
    if (h == NULL) {
        h = mi_heap_new();
    }
    if (h != NULL) {
        mi_theap_t* t = mi_heap_theap(h);
        if (t != NULL) {
            _mi_theap_default_set(t);
        }
    }
}
