#include <mimalloc.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

extern void _mi_theap_default_set(mi_theap_t* theap);
extern void* _mi_page_map;

void leap_configure_build_allocator(void) {
    mi_option_set(mi_option_purge_delay, 1);
}

uintptr_t leap_allocator_page_map_base(void) {
    return (uintptr_t)_mi_page_map;
}

// The heap this process's threads allocate from once it left its first heap (`leap_allocator_fresh_heap`,
// `leap_allocator_after_fork`).
static mi_heap_t* fresh = NULL;
// The heap a zygote made for the children it forks (`leap_allocator_prepare_child_heap`).
static mi_heap_t* prepared = NULL;

// The prepared heap's arena, as addresses: none when the zygote prepared no heap in an arena of its own.
static uintptr_t prepared_start = 0;
static uintptr_t prepared_end = 0;

// A heap whose pages come from an arena of its own (`*arena`; none when no arena could be reserved): nothing allocated
// from it lands in a page or an arena that existed before.
static mi_heap_t* heap_in_own_arena(mi_arena_id_t* arena) {
    static const size_t sizes[] = {
        8ULL * 1024 * 1024 * 1024,
        4ULL * 1024 * 1024 * 1024,
        1ULL * 1024 * 1024 * 1024,
    };
    for (size_t i = 0; i < sizeof(sizes) / sizeof(sizes[0]); i++) {
        if (mi_reserve_os_memory_ex(sizes[i], false, false, true, arena) == 0) {
            mi_heap_t* h = mi_heap_new_in_arena(*arena);
            if (h != NULL) return h;
        }
    }
    *arena = 0;
    return mi_heap_new();
}

static void allocate_from(mi_heap_t* h) {
    mi_theap_t* t = mi_heap_theap(h);
    if (t != NULL) {
        fresh = h;
        _mi_theap_default_set(t);
    }
}

// The calling thread allocates from a heap of its own from here on, in an arena of its own, so that memory the process
// shares with another (the zygote's base with its lanes) is not written by allocation. Blocks allocated before stay
// valid, and freeing one writes its page as any free does.
void leap_allocator_fresh_heap(void) {
    mi_arena_id_t arena = 0;
    mi_heap_t* h = heap_in_own_arena(&arena);
    if (h != NULL) {
        allocate_from(h);
    }
}

// In a zygote, on the thread that forks, before its first fork: the heap its children allocate from, made here once
// with the tables mimalloc keeps per heap and arena (megabytes of them, zeroed on the heap's first allocation), which
// a child then inherits instead of making its own in memory it shares. The zygote never allocates from it again: each
// child has the arena's pages to itself.
void leap_allocator_prepare_child_heap(void) {
    mi_arena_id_t arena = 0;
    mi_heap_t* h = heap_in_own_arena(&arena);
    if (h != NULL && mi_heap_malloc(h, 64) != NULL) {
        prepared = h;
        if (arena != 0) {
            size_t size = 0;
            void* start = mi_arena_area(arena, &size);
            prepared_start = (uintptr_t)start;
            prepared_end = (uintptr_t)start + size;
        }
    }
}

uintptr_t leap_allocator_prepared_start(void) {
    return prepared_start;
}

uintptr_t leap_allocator_prepared_end(void) {
    return prepared_end;
}

// In a forked child: the calling thread allocates from the heap its parent prepared for it, or from a fresh heap of
// its own when the parent prepared none.
void leap_allocator_after_fork(void) {
    if (prepared != NULL) {
        mi_heap_t* h = prepared;
        prepared = NULL;
        allocate_from(h);
    } else {
        leap_allocator_fresh_heap();
    }
}

// A thread started after the process left its first heap, before it allocates: it allocates from the same heap, not
// from the process's first heap, whose arenas hold what the process shares.
void leap_allocator_join_fresh_heap(void) {
    if (fresh != NULL) {
        mi_theap_t* t = mi_heap_theap(fresh);
        if (t != NULL) {
            _mi_theap_default_set(t);
        }
    }
}

// Return the calling thread's freed pages of its current heap to the OS.
void leap_allocator_collect_default_heap(bool force) {
    mi_theap_collect(mi_theap_get_default(), force);
}
