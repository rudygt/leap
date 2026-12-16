#include <mimalloc.h>

extern void _mi_theap_default_set(mi_theap_t* theap);

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

void leap_allocator_after_fork(void) {
    // A fresh heap owns its pages independently of the parent. Let mimalloc
    // acquire arenas as it grows: a heap bound to an exclusive arena cannot
    // satisfy a request outside that arena even when the OS has free memory.
    mi_heap_t* h = mi_heap_new();
    if (h != NULL) {
        mi_theap_t* t = mi_heap_theap(h);
        if (t != NULL) {
            _mi_theap_default_set(t);
        }
    }
}
