//! Mimalloc tuning, post-fork arena isolation, and page collection.

// SAFETY: `leap_configure_build_allocator`, `leap_allocator_after_fork`, and `mi_collect` take no pointers
// and are defined by `allocator.c` and `libmimalloc-sys`.
unsafe extern "C" {
    safe fn leap_configure_build_allocator();
    safe fn leap_allocator_seal_meta();
    safe fn leap_allocator_after_fork();
    safe fn leap_allocator_zygote_after_first_fork();
    safe fn mi_collect(force: bool);
    safe fn leap_allocator_collect_default_heap(force: bool);
    safe fn leap_allocator_base_frozen() -> bool;
    safe fn leap_allocator_page_map_base() -> usize;
    safe fn leap_allocator_zygote_restore_after_lanes();
}

/// Restore the zygote's original pre-freeze theap after all lanes have exited so pre-fork
/// driver locals can be dropped cleanly on teardown.
pub fn zygote_restore_after_lanes() {
    leap_allocator_zygote_restore_after_lanes();
}

/// Base address of mimalloc v3's 2 MiB top-level `_mi_page_map` directory.
pub fn page_map_base() -> usize {
    leap_allocator_page_map_base()
}

/// Whether the zygote has frozen its base and switched to its post-base allocator.
pub fn base_frozen() -> bool {
    leap_allocator_base_frozen()
}

/// Seal the zygote's active mimalloc meta-page before forking lanes so forked lanes allocate their
/// own subproc/heap/theap metadata on fresh OS pages rather than writing into the zygote's meta-page.
pub fn seal_meta_for_fork() {
    leap_allocator_seal_meta();
}

/// Tune mimalloc's purge delay for build, kernel, and LSP processes.
pub fn configure_build_allocator() {
    leap_configure_build_allocator();
}

/// Switch a forked child's default mimalloc heap to a fresh arena so post-fork allocations do not CoW-dirty
/// inherited slabs.
pub fn after_fork() {
    leap_allocator_after_fork();
}

/// Switch the zygote to a fresh subproc/heap once after its first fork so post-fork allocations
/// stay disjoint from the frozen base.
pub fn zygote_after_first_fork() {
    leap_allocator_zygote_after_first_fork();
}

/// Return freed allocator pages to the OS (`mi_collect`).
pub fn collect(force: bool) {
    mi_collect(force);
}

/// Collect only the current default heap without touching frozen base arenas.
pub fn collect_default_heap(force: bool) {
    leap_allocator_collect_default_heap(force);
}
