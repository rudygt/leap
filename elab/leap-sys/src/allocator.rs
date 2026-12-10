//! Mimalloc tuning, a heap of its own for each tier of a lanes build, and page collection.

use std::sync::atomic::{AtomicBool, Ordering};

// SAFETY: these take no pointers and are defined by `allocator.c` and `libmimalloc-sys`.
unsafe extern "C" {
    safe fn leap_configure_build_allocator();
    safe fn leap_allocator_fresh_heap();
    safe fn leap_allocator_prepare_child_heap();
    safe fn leap_allocator_after_fork();
    safe fn leap_allocator_join_fresh_heap();
    safe fn mi_collect(force: bool);
    safe fn leap_allocator_collect_default_heap(force: bool);
    safe fn leap_allocator_page_map_base() -> usize;
    safe fn leap_allocator_prepared_start() -> usize;
    safe fn leap_allocator_prepared_end() -> usize;
}

static BASE_FROZEN: AtomicBool = AtomicBool::new(false);

/// Base address of mimalloc v3's 2 MiB top-level `_mi_page_map` directory.
pub fn page_map_base() -> usize {
    leap_allocator_page_map_base()
}

/// The arena of the heap this zygote prepared for its children ([`freeze_base`]), as its first address and the one
/// past its last: the memory a child allocates from, which no other process writes. Empty when there is none.
pub fn prepared_arena() -> (usize, usize) {
    (leap_allocator_prepared_start(), leap_allocator_prepared_end())
}

/// Whether this process is a zygote that froze its base ([`freeze_base`]).
pub fn base_frozen() -> bool {
    BASE_FROZEN.load(Ordering::Relaxed)
}

/// Tune mimalloc's purge delay for build, kernel, and LSP processes.
pub fn configure_build_allocator() {
    leap_configure_build_allocator();
}

/// In a forked child: the calling thread allocates from a heap in an arena of its own (the one its parent prepared,
/// [`freeze_base`], or a fresh one), so that what it allocates does not copy the pages it inherited.
pub fn after_fork() {
    leap_allocator_after_fork();
}

/// In the zygote, once, on the thread that forks its lanes, before the first fork: what it allocated so far is the
/// base its lanes share. It prepares the heap a lane allocates from, and itself allocates from a fresh heap in an
/// arena of its own from here on.
pub fn freeze_base() {
    assert!(!BASE_FROZEN.swap(true, Ordering::Relaxed), "the base is frozen once");
    leap_allocator_prepare_child_heap();
    leap_allocator_fresh_heap();
}

/// At the start of a thread of a forked child or of a zygote with a frozen base, before the thread allocates: it
/// allocates from the heap the process's forking thread does ([`after_fork`], [`freeze_base`]). In any other process
/// it changes nothing.
pub fn join_fresh_heap() {
    leap_allocator_join_fresh_heap();
}

/// Return freed allocator pages to the OS (`mi_collect`).
pub fn collect(force: bool) {
    mi_collect(force);
}

/// Return the calling thread's freed pages of its current heap to the OS.
pub fn collect_default_heap(force: bool) {
    leap_allocator_collect_default_heap(force);
}
