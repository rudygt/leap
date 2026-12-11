# M1 Published-Memory Reclamation

## Problem

In M1, the zygote publishes post-base state into a monotonic arena so forked lanes map it read-only without writes or reference-count updates. Putting short-lived replaceable generations (layer merges, epoch-copied directories, restaged discrimination tries, evicted view caches, and per-module view tables) into the same bump-allocated dense region as immortal append-only data causes two problems:

1. **Dead-mixed pinning:** small (`< 4 KiB`) retired allocations share 4 KiB / 2 MiB pages with immortal live data and can never be reclaimed.
2. **Unreclaimed bulk overlays:** restaged `Info::simp_data`, `Info::inst_trie`, evicted `Views::project_views`, and uncaptured `Exts` view tables (`order`, `project`, `visible`) stay resident after replacement.

## Sub-region Layout

The zygote's single `pub_arena` reservation (`PROT_NONE` `MAP_NORESERVE`, 2 MiB-aligned) is partitioned into six contiguous sub-regions:

1. **`pub_dense` (`[pub_base, pub_ded_base)`, 1/4, `MADV_HUGEPAGE` + 2 MiB collapse):** immortal append-only data (`MapVec` chunks, `Slab` chunks, `StrTable` full chunks and strings, `Names` nodes, `Info::added`, `Info::instances`, persistent `Obj`s). Never released or split.
2. **`pub_ded` (`[pub_ded_base, pub_eph_base)`, 3/8, 4 KiB `MADV_NOHUGEPAGE`, 256 KiB commit, per-alloc reclaim):** dedicated whole-page allocations `>= 4 KiB` (`enter_zygote_dedicated_pages`) for replaceable lookup tables (`PersistedIndex`, `Names`, `SealedMap`, `LaneMap`, `LayeredMap`, `FrozenMap`, `FrozenSet`, `ChunkedOverlay`, `Published`, `Persistent`), avoiding THP PMD splits on sub-2 MiB `MADV_DONTNEED` releases.
3. **`pub_eph` (`[pub_eph_base, pub_simp_base)`, 1/8, 4 KiB `MADV_NOHUGEPAGE`):** per-4 KiB-page live-counted ephemeral arena (`enter_zygote_ephemeral`, plus `< 4 KiB` fallback of `enter_zygote_dedicated_pages`) for uniquely-owned replaceable structures of any size (`PubChunks` dirs, `ZygoteStrs` open tails, `LaneMap`/`SealedMap`/`Names`/`Env`/`Persistent`/`Published`/`ir::Head`/`Functions` layer vectors and small tables, `NameBits` inline fixed-size blocks, and uncaptured `Exts` view tables).
4. **`pub_simp` (`[pub_simp_base, pub_inst_base)`, 1/16, `MADV_HUGEPAGE`, 2 MiB commit & release):** bulk-reclaimable region for `Info::simp_data` (cleared on `finish_async_restage_simp`).
5. **`pub_inst` (`[pub_inst_base, pub_views_base)`, 1/16, `MADV_HUGEPAGE`, 2 MiB commit & release):** bulk-reclaimable region for `Info::inst_trie` overlay (cleared on `finish_async_restage_inst`).
6. **`pub_views` (`[pub_views_base, pub_end)`, 1/8, `MADV_HUGEPAGE`, 2 MiB commit & release):** bulk-reclaimable region for `Views::project_views` checkpoints (cleared on `prepare_for_restore` when `project_views` fills; base dependency `views.bases` stay in `pub_dense`).

Inner `enter_zygote_shared()` calls inherit any active scoped reclaimable sub-region (`4..=7`) so nested `Shared`/`AppendVec`/`FrozenMap`/`discr::Trie` allocations stay inside the enclosing reclaimable sub-region; `enter_zygote_dense()` explicitly targets `pub_dense`.

All allocator metadata (`ded_allocs`, `eph_allocs`, `eph_page_live`, `eph_page_released`, `census_log`, `census_rel`) is eagerly allocated with `MADV_DONTFORK` (aborting on failure so no live allocation can ever escape the ledger) and returned by `leap_allocator_dontfork_meta_ranges` so `write_watch` excludes them before `fork()`. `leap_allocator_pub_unsealed_tails` excludes all six unsealed tails before `fork()`.

## Release Protocol and Safety Invariants

### Epoch-lease gate (M1 forks + M2a shared address space)
All physical reclamation and `PROT_NONE` poisoning pass through `pub_can_release_epoch(retire_epoch)`:
- Under forks (`pub_shared_addr_space == 0`), parent-only `MADV_DONTNEED` + `PROT_NONE` is immediately safe once unreachable from every zygote root: already-forked lanes keep their own CoW page-table mappings until exit, and `mprotect` in the parent does not alter children's `mm_struct`.
- Under shared-address-space readers (M2a, `pub_shared_addr_space == 1`), release waits until `retire_epoch < pub_oldest_reader_epoch`.

### Physical reclamation and `PROT_NONE` poisoning without VMA explosion
- **Bulk huge-page regions (`pub_simp`, `pub_inst`, `pub_views`):** on release, advance the cursor to the next 2 MiB boundary and release `[max(released_to, align_up_2m(pinned_to)), aligned_2m)` in whole 2 MiB units (`MADV_DONTNEED`, `leap_ww_retire_range`, then checked `mprotect(PROT_NONE)`), avoiding huge-page splitting. When unpinned, the retired prefix advances as one contiguous VMA; if a rare non-deferred kept context pins a later prefix after an earlier release, the pinned 2 MiB unit stays live as an island between poisoned ranges (so `[zygote-mem]` tracks both `pins` and `/proc/self/maps` VMA count `vmas`).
- **`pub_eph`:** each allocation records `{start, size, retired}` in a sorted `MADV_DONTFORK` array and increments `eph_page_live[pg]` (saturating at `0xFFFF` on overflow). Retirement is **explicit-only** via `retire_published_generation(ptr, len, true)` (never implicitly in `free()`/`realloc()`, preventing UAF on `'static` aliases). Once `eph_page_live[pg] == 0` and the page is sealed, `MADV_DONTNEED` reclaims physical RAM (coalescing runs in `seal_publish_for_fork()`), and the contiguous leading all-released prefix promotes monotonically to `PROT_NONE` as **one single VMA** after `leap_ww_retire_range`.

### Per-owner reachability guarantees
- **`CtxRef::Kept` deferred imported snapshots & pinning (`realize.rs::register_context`):** zygote-frozen `imported` contexts (`realize::initialize` → `freeze_context(imported = true)`) use `Info::clone_deferred_imported_view` (`deferred_imported = true`), omitting `simp_sets`/`simp_data`, `inst_trie`, and the 14 materialized view fields and reconstructing them lazily in `Meta::fork_realization` if a lane ever enters that context. Consequently they hold zero references into `pub_simp`/`pub_inst`/`pub_views` and do not pin bulk regions. Only rare non-deferred kept contexts (`imported = false`, `import_root_environment`, `run_in_command_scope`) call `pub_pin_bulk_regions()` (recording `pinned_to = cursor` without advancing cursors). Every kept context still calls `exts.mark_view_tables_captured()`. Nothing referenced by any kept context can ever be released.
- **`pub_simp`:** `Info::simp_data` is uniquely owned by `Info` outside kept contexts (`saved_simp` is empty; `forget_entered_simp()` clears `simp_entries`). `finish_async_restage_simp()` maps `simp-N.bin` in `pub_dense`, detaches `old_data`, calls `pub_release_simp()`, and replays `simp_restage_delta` (stored in `priv_arena`) into fresh `pub_simp` pages.
- **`pub_inst`:** `checkpoint.rs` clears `Meta::inst_trie` and `Meta::local.imports` (`clear_zygote_inst_trie_refs()`) before `finish_async_restage_inst()` maps `inst-N.bin` in `pub_dense`, calls `pub_release_inst()`, replays `inst_restage_delta` into fresh `pub_inst` pages, and calls `initialize_instance_view()` + `e.reset()`.
- **`pub_views`:** reset runs only in `Info::prepare_for_restore()` when `self.view == None` (never mid-`extend_view`, preserving the active project suffix). It restores `self` to base `layers[0]` in `pub_dense`, clears all `project_views` slots, and calls `pub_release_views()`.
- **Retired `Exts` view tables (`order`, `project`, `visible`):** allocated in `pub_ded`/`pub_eph`; `Exts::owned_view_table_ptrs` tracks the exact frozen pointer identity of each freshly published table and is cleared on `realize::View::capture`, `swap_extensions`, and `register_context`. `retire_view_tables()` (after clearing `module_idx_memo`, `project_ext_index`, `import_built`) releases a table only if its pointer matches `owned_view_table_ptrs`.
- **`pub_eph` owners:** strictly uniquely-owned (`!Clone`, never captured in `realize::View` or `Held`) structures: `PubChunks` dirs, `ZygoteStrs` open tails (full chunks copied to `pub_dense`), 3-tier published hash tables and boxes (`LaneMap`, `SealedMap`, `Names`, `ArtifactTable`, `Persistent`, `Published`, `ir::Head`, `PersistedIndex`, `EntryTable`, `Rt::pub_by_name`), `ChunkedOverlay` roots and leaves, `Functions` mutable tails, and `NameBits` inline fixed-size blocks (`NameBitRoot`/`NameBitMid`/`[u64; 64]`).

## Bounded-Tier Published Lookups

Because `pub_ded`/`pub_eph` reclaim superseded generations immediately, read-hot published indices no longer grow O(log N) layer chains or chase `Vec` / `RefCell` pointers on reads:
- **3 inline tiers (`[big, mid, small]`):** `SealedMap`, `LaneMap`, `Names::pub_maps`/`pub_str_maps`, `ArtifactTable::pub_by_hash`, `Persistent::pub_pages`, `Published::pub_nodes`, `ZYGOTE_HEAD_PUB_LAYERS`, `PersistedIndex::zygote_runs`, `EntryTable::pub_overrides`, and `Rt::pub_by_name` store at most three inline `Option<&'static T>` pointers (`small` absorbs epochs up to `SMALL_CAP`, `mid` merges up to `max(BASE, isqrt(big) * K)`, and `big` absorbs overflows). Replaced tables and boxes are retired immediately in `pub_ded`/`pub_eph`.
- **Flat 1-level radix (`ChunkedOverlay`):** `root[id >> 8] -> leaf[256]` (2 loads instead of 3), with old roots and leaves reclaimed in `pub_ded`/`pub_eph`.
- **`EntryTable` fast path:** `pub_own` and `zygote_own` check the direct slot first and skip override/overlay lookups whenever `!matches!(e, Entry::Slow)` and no non-slow override was installed.

## Verification
- `[zygote-mem]` reports per-region cursor, live-byte, and released-byte counters (`PubRegionStats`: `dense`, `ded`, `eph(live,rel)`, `simp`, `inst`, `views`), bulk pin count (`pins`), and `/proc/self/maps` VMA count (`vmas`).
- Unit tests in `leap-sys` verify per-page live counting, bulk 2 MiB release + `pub_pin_bulk_regions`, shared-address-space epoch gating (advancing `oldest_reader_epoch` with shared mode kept on), positive 6-region `write_watch` coverage (unsealed tails vs sealed pages in both publisher and lane), and that stale reads/writes to retired `PROT_NONE` pages terminate with `SIGSEGV` under active `write_watch` after rearm.
- `LEAP_WRITE_WATCH=all` + `LEAP_DEBUG_RET_PROT_NONE=1` (with `vm.max_map_count` raised) verifies zero stale reads and zero non-DSO writes across clean and warm builds.
