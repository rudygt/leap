//! The user's cache of module artifacts across `leap build`s (ideas/leap-build.md, "Caching by content"):
//! `~/.cache/leap/artifacts/`, a store as a build's is (files named by their artifact hash), and `~/.cache/leap/index/`,
//! one file per key, which names the artifact built for the key, the module's messages, which a build that takes
//! the artifact reports again, and the files its elaboration read (`include_str` and the like) with their BLAKE3, which
//! a lookup checks: the artifact is the key's only while they are unchanged. A module's key is BLAKE3 over its module key
//! and its direct imports' artifact hashes in header order; the module key is BLAKE3 over the build identity of the binary
//! that elaborates it (`LEAP_BUILD_ID`: its sources, LeapMeta's and the toolchain's, the artifact format among them), the
//! identity of the toolchain's set it is built over (its artifact's header names it, the same whether the build took the
//! rest of its imports from a dependency set or built them), the module's name, its source and its Lake settings (all its
//! effective options). `~/.cache/leap/modules/` has an empty file for each module key the cache has an entry under: a
//! module without one is built whatever its imports' artifacts are.
//! Artifacts and entries are written once, by rename, so concurrent builds need no lock.
use crate::artifact::Hash;
use crate::build::plan_cache::Stamp;
use lean_rt::prims::io::ObservedRead;
use rustc_hash::FxHashMap;
use std::path::{Path, PathBuf};
use std::sync::{Mutex, RwLock, atomic::{AtomicU64, Ordering}};

const STAMP_MAGIC: &[u8; 8] = b"LFSC0002";
const MAX_STAMP_ENTRIES: usize = 65_536;
const MAX_STAMP_WORKSPACES: usize = 16;
static STAMP_SEQ: AtomicU64 = AtomicU64::new(0);

#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, PartialEq, Eq)]
struct VerifiedFile {
    stat: Stamp,
    lstat: Stamp,
    hash: Hash,
}

#[derive(serde::Serialize, serde::Deserialize, Clone, Copy, PartialEq, Eq)]
struct StampEntry {
    path_hash: Hash,
    file: VerifiedFile,
}

fn path_stamp_key(path: &Path) -> Hash {
    *blake3::hash(path.as_os_str().as_encoded_bytes()).as_bytes()
}

/// Settled `(lstat, stat) -> blake3` verification cache persisted per workspace under
/// `~/.cache/leap/file-stamps/<ws_hash>.bin`. Keys are BLAKE3 hashes of paths stored in a single
/// sorted flat `Vec<StampEntry>` (zero per-entry heap allocations) so loading, binary search, and
/// releasing before `fork()` keep memory minimal. Only files already older than `plan_cache::RACY`
/// whose `(lstat, stat)` held unchanged across the read are ever persisted, so a warm repeat
/// edit validates unchanged `.olean`/`.ir`/`.trace` and read files via `lstat`+`stat` alone
/// while any edit, truncation, atomic replace, deletion, or symlink retargeting forces re-hashing.
struct FileStampStore {
    path: PathBuf,
    loaded: Vec<StampEntry>,
    dirty: Mutex<FxHashMap<Hash, VerifiedFile>>,
}

impl FileStampStore {
    fn open(stamps_dir: &Path, canon_ws: &Path) -> Self {
        let ws_hash = blake3::hash(canon_ws.as_os_str().as_encoded_bytes()).to_hex();
        let path = stamps_dir.join(format!("{}.bin", &ws_hash[..32]));
        let mut loaded: Vec<StampEntry> = std::fs::read(&path)
            .ok()
            .and_then(|bytes| bytes.strip_prefix(STAMP_MAGIC).and_then(|rest| bincode::deserialize::<Vec<StampEntry>>(rest).ok()))
            .map(|mut items| {
                items.truncate(MAX_STAMP_ENTRIES);
                items
            })
            .unwrap_or_default();
        if !loaded.is_sorted_by_key(|e| e.path_hash) {
            loaded.sort_unstable_by_key(|e| e.path_hash);
            loaded.dedup_by_key(|e| e.path_hash);
        }
        Self { path, loaded, dirty: Mutex::new(FxHashMap::default()) }
    }

    fn lookup_loaded(&self, key: &Hash) -> Option<VerifiedFile> {
        self.loaded
            .binary_search_by_key(key, |e| e.path_hash)
            .ok()
            .map(|idx| self.loaded[idx].file)
    }

    fn hash_blake3(&self, path: &Path, require_stable: bool) -> Option<Hash> {
        let (cur_lstat, cur_stat) = crate::build::plan_cache::file_stamps(path)?;
        let key = path_stamp_key(path);
        if let Some(rec) = self.lookup_loaded(&key)
            && rec.lstat == cur_lstat
            && rec.stat == cur_stat
        {
            return Some(rec.hash);
        }
        if let Ok(dirty) = self.dirty.lock()
            && let Some(rec) = dirty.get(&key)
            && rec.lstat == cur_lstat
            && rec.stat == cur_stat
        {
            return Some(rec.hash);
        }
        let before = crate::build::plan_cache::now();
        let bytes = std::fs::read(path).ok()?;
        let actual = *blake3::hash(&bytes).as_bytes();
        let stable = crate::build::plan_cache::file_stamps(path) == Some((cur_lstat, cur_stat));
        if require_stable && !stable {
            return None;
        }
        if cur_stat.settled(before)
            && cur_lstat.settled(before)
            && stable
            && let Ok(mut dirty) = self.dirty.lock()
            && dirty.len() < MAX_STAMP_ENTRIES
        {
            dirty.insert(key, VerifiedFile { stat: cur_stat, lstat: cur_lstat, hash: actual });
        }
        Some(actual)
    }

    fn verify_blake3(&self, path: &Path, expected_hex: &str) -> bool {
        let Ok(expected) = crate::artifact::of_hex(expected_hex) else { return false };
        self.hash_blake3(path, false) == Some(expected)
    }

    fn flush(&self) {
        let Ok(mut dirty_guard) = self.dirty.lock() else { return };
        if dirty_guard.is_empty() {
            return;
        }
        let dirty = std::mem::take(&mut *dirty_guard);
        drop(dirty_guard);
        let mut merged: Vec<StampEntry> = Vec::with_capacity((self.loaded.len() + dirty.len()).min(MAX_STAMP_ENTRIES));
        for (&path_hash, &file) in &dirty {
            if merged.len() >= MAX_STAMP_ENTRIES { break; }
            merged.push(StampEntry { path_hash, file });
        }
        for &entry in &self.loaded {
            if merged.len() >= MAX_STAMP_ENTRIES { break; }
            if !dirty.contains_key(&entry.path_hash) {
                merged.push(entry);
            }
        }
        merged.sort_unstable_by_key(|e| e.path_hash);
        let Some(dir) = self.path.parent() else { return };
        if std::fs::create_dir_all(dir).is_err() {
            return;
        }
        let Ok(body) = bincode::serialize(&merged) else { return };
        let mut out = Vec::with_capacity(STAMP_MAGIC.len() + body.len());
        out.extend_from_slice(STAMP_MAGIC);
        out.extend_from_slice(&body);
        let seq = STAMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let staging = self.path.with_extension(format!("bin.tmp-{}-{seq}", std::process::id()));
        if std::fs::write(&staging, &out).is_ok() {
            if std::fs::rename(&staging, &self.path).is_err() {
                let _ = std::fs::remove_file(&staging);
                return;
            }
        } else {
            let _ = std::fs::remove_file(&staging);
            return;
        }
        if let Ok(read_dir) = std::fs::read_dir(dir) {
            let mut others: Vec<(std::time::SystemTime, PathBuf)> = read_dir
                .filter_map(|e| e.ok())
                .map(|e| e.path())
                .filter(|p| p != &self.path && p.extension().is_some_and(|ext| ext == "bin"))
                .map(|p| (std::fs::metadata(&p).and_then(|m| m.modified()).unwrap_or(std::time::SystemTime::UNIX_EPOCH), p))
                .collect();
            if others.len() >= MAX_STAMP_WORKSPACES {
                others.sort_by(|a, b| b.0.cmp(&a.0));
                for (_, old) in others.into_iter().skip(MAX_STAMP_WORKSPACES.saturating_sub(1)) {
                    let _ = std::fs::remove_file(old);
                }
            }
        }
    }
}

pub(crate) struct UserCache {
    store: PathBuf,
    index: PathBuf,
    modules: PathBuf,
    stamps_dir: Option<PathBuf>,
    file_stamps: RwLock<Option<FileStampStore>>,
}

impl Drop for UserCache {
    fn drop(&mut self) {
        self.flush_and_release_stamps();
    }
}

/// Candidate entry read from an index file before validating its `stock_files` and `reads` hashes,
/// enabling `cached_prefix` to walk topological artifact hashes first and validate files in parallel.
pub(crate) struct CandidateEntry {
    pub(crate) artifact: Hash,
    messages: String,
    reads_json: Vec<serde_json::Value>,
    stock_files_json: Vec<(String, String)>,
    norm_src: PathBuf,
    path_dependent: bool,
    pub(crate) from_stand_in: bool,
    pub(crate) from_content_stand_in: bool,
    pub(crate) self_digests: Option<crate::build::interface::SelfDigests>,
}

/// Verified local stock `.trace`/`.olean*`/`.ir*` hashes and path-stripped trace messages for one module in the
/// current workspace, used to probe content-addressed stand-in entries across checkouts/worktrees.
pub(crate) struct LocalStockPayload {
    pub(crate) payload_digest: Hash,
    pub(crate) messages: String,
    /// `[trace, olean_parts..., ir_parts...]` with each file's current workspace path and BLAKE3 hash.
    pub(crate) stock_files: Vec<(PathBuf, Hash)>,
}

/// What the cache has for a module's key.
pub(crate) struct Entry {
    pub(crate) artifact: Hash,
    /// The module's messages, as its build wrote them (`M.messages`).
    pub(crate) messages: String,
    /// The existing files its elaboration read, which the lookup found unchanged.
    pub(crate) reads: Vec<PathBuf>,
    /// The absent paths its elaboration probed (`ENOENT`), which the lookup found still absent.
    pub(crate) missing_reads: Vec<PathBuf>,
    /// The stock `.trace`/`.olean*`/`.ir*` files a converted stand-in entry depends on (empty for source builds).
    pub(crate) stock_files: Vec<PathBuf>,
    /// Whether the module's elaboration observed or embedded its source path (scoped per source path).
    pub(crate) path_dependent: bool,
    /// Whether the entry depends on an absolute file outside the workspace/package tree (e.g. a toolchain binary):
    /// reusable across worktrees on the same machine, omitted from portable release dependency packs.
    pub(crate) has_external_abs: bool,
    /// Cached per-level interface digests (`pub`, `meta`, `all`) when recorded by the producer.
    pub(crate) self_digests: Option<crate::build::interface::SelfDigests>,
}

impl UserCache {
    pub(crate) fn open() -> UserCache {
        let root = crate::elab::lean_meta::cache_dir();
        let (store, index, modules, stamps_dir) = (root.join("artifacts"), root.join("index"), root.join("modules"), root.join("file-stamps"));
        for dir in [&store, &index, &modules] {
            std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
        }
        UserCache { store, index, modules, stamps_dir: Some(stamps_dir), file_stamps: RwLock::new(None) }
    }

    /// Preload the workspace's settled file-stamp cache before a parallel lookup batch.
    pub(crate) fn preload_stamps(&self, canon_ws: &Path) {
        if let Some(dir) = &self.stamps_dir
            && let Ok(guard) = self.file_stamps.read()
            && guard.is_none()
        {
            drop(guard);
            if let Ok(mut w) = self.file_stamps.write()
                && w.is_none()
            {
                *w = Some(FileStampStore::open(dir, canon_ws));
            }
        }
    }

    /// Persist any newly verified settled stamps and drop the in-memory stamp table (e.g. before `fork()`).
    pub(crate) fn flush_and_release_stamps(&self) {
        let store = self.file_stamps.write().ok().and_then(|mut w| w.take());
        if let Some(store) = store {
            store.flush();
        }
    }

    /// Whether the workspace file-stamp table is currently loaded in memory.
    pub(crate) fn stamps_loaded(&self) -> bool {
        self.file_stamps.read().is_ok_and(|g| g.is_some())
    }

    /// Cheap check whether the cache's index directory has at least one entry.
    pub(crate) fn has_index_entries(&self) -> bool {
        std::fs::read_dir(&self.index).ok().and_then(|mut it| it.next()).is_some()
    }

    fn hash_blake3_inner(&self, path: &Path, canon_ws: Option<&Path>, require_stable: bool) -> Option<Hash> {
        if let (Some(dir), Some(ws)) = (&self.stamps_dir, canon_ws) {
            if let Ok(guard) = self.file_stamps.read()
                && let Some(store) = guard.as_ref()
            {
                return store.hash_blake3(path, require_stable);
            }
            if let Ok(mut w) = self.file_stamps.write()
                && w.is_none()
            {
                *w = Some(FileStampStore::open(dir, ws));
            }
            if let Ok(guard) = self.file_stamps.read()
                && let Some(store) = guard.as_ref()
            {
                return store.hash_blake3(path, require_stable);
            }
        }
        if !std::fs::metadata(path).is_ok_and(|m| m.is_file()) {
            return None;
        }
        let before = if require_stable { crate::build::plan_cache::file_stamps(path) } else { None };
        if require_stable && before.is_none() {
            return None;
        }
        let bytes = std::fs::read(path).ok()?;
        if require_stable && crate::build::plan_cache::file_stamps(path) != before {
            return None;
        }
        Some(*blake3::hash(&bytes).as_bytes())
    }

    fn verify_blake3(&self, path: &Path, expected_hex: &str, canon_ws: Option<&Path>) -> bool {
        let Ok(expected) = crate::artifact::of_hex(expected_hex) else { return false };
        self.hash_blake3_inner(path, canon_ws, false) == Some(expected)
    }

    /// Read and hash a Lake-verified local stock `.olean` (its `.trace`, `.olean*`, and `.ir*` files) using the
    /// workspace's `FileStampStore`. Fails closed (`None`) if any file is missing, unreadable, or modified concurrently.
    pub(crate) fn local_stock_payload(&self, olean: &Path, canon_ws: &Path) -> Option<LocalStockPayload> {
        let abs_olean = if olean.is_absolute() { olean.to_path_buf() } else { canon_ws.join(olean) };
        let sf = crate::elab::lean_meta::StockFiles::of(&abs_olean).ok()?;
        let messages = sf.messages();
        let mut stock_files = Vec::with_capacity(1 + sf.olean.len() + sf.ir.len());
        let trace_hash = self.hash_blake3_inner(&sf.trace.0, Some(canon_ws), true)?;
        if trace_hash != sf.trace.1 {
            return None;
        }
        stock_files.push((sf.trace.0, trace_hash));
        for (path, _) in sf.olean.into_iter().chain(sf.ir) {
            let hash = self.hash_blake3_inner(&path, Some(canon_ws), true)?;
            stock_files.push((path, hash));
        }
        let payload_digest = stock_payload_digest(&stock_files, &messages)?;
        Some(LocalStockPayload { payload_digest, messages, stock_files })
    }

    /// The module key of module `module`, built over the toolchain's set `base` (its identity), with source `source` and
    /// Lake settings `settings`.
    pub(crate) fn module_key(base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        Self::module_key_of(env!("LEAP_BUILD_ID"), base, module, source, settings)
    }

    /// Like [`UserCache::module_key`], folding in `native_key` when the module belongs to or transitively imports a
    /// library with native link inputs. When `native_key` is `None` (pure-Lean modules), returns the exact same hash
    /// as [`UserCache::module_key`].
    pub(crate) fn module_key_with_natives(
        base: &Hash,
        module: &str,
        source: &[u8],
        settings: &str,
        native_key: Option<&str>,
    ) -> Hash {
        let mk = Self::module_key(base, module, source, settings);
        let Some(nk) = native_key else { return mk };
        let mut h = blake3::Hasher::new_derive_key("leap module cache v3: module+natives");
        h.update(&mk);
        h.update(&(nk.len() as u64).to_le_bytes());
        h.update(nk.as_bytes());
        *h.finalize().as_bytes()
    }

    /// [`UserCache::module_key`] as the binary of build identity `build` computes it.
    fn module_key_of(build: &str, base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("leap module cache v3: module");
        h.update(build.as_bytes());
        h.update(base);
        for part in [module.as_bytes(), source, settings.as_bytes()] {
            h.update(&(part.len() as u64).to_le_bytes());
            h.update(part);
        }
        *h.finalize().as_bytes()
    }

    /// The key of the module of module key `module` with direct imports' artifacts `imports`.
    pub(crate) fn key(module: &Hash, imports: &[Hash]) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("leap module cache v3");
        h.update(module);
        for import in imports {
            h.update(import);
        }
        *h.finalize().as_bytes()
    }

    /// The interface-keyed cache key of the module of module key `module`, module-system flag `is_module`, and
    /// visibility-projected `import_trace` (`build::interface::compute_import_and_trans`).
    pub(crate) fn interface_key(module: &Hash, is_module: bool, import_trace: &Hash) -> Hash {
        let mut h = blake3::Hasher::new_derive_key("leap module cache v3: iface");
        h.update(module);
        h.update(&[u8::from(is_module)]);
        h.update(import_trace);
        *h.finalize().as_bytes()
    }

    /// Whether the cache has an entry under a key of module key `module`.
    pub(crate) fn has_module(&self, module: &Hash) -> bool {
        self.modules.join(crate::artifact::hex(module)).exists()
    }

    /// The store, where each artifact is the file its hash names.
    pub(crate) fn store(&self) -> &Path {
        &self.store
    }

    /// Look up `key` for `source` in `workspace`: prefers Leap's own source-built entry (portable or
    /// source-path-scoped), and when `!leap_only` falls back to a workspace-, source-, and stock-file-scoped
    /// `.olean` conversion (`Origin::StandIn`) so unknown stock provenance never leaks across checkouts, distinct
    /// lexical symlinks, or rebuilt `.olean`s, while preserving same-checkout warm hits and `--no-olean` independence.
    pub(crate) fn lookup_in(&self, key: &Hash, source: &Path, workspace: &Path, leap_only: bool) -> Option<Entry> {
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        self.lookup_in_precomputed(key, &norm_src, &real_src, &canon_ws, leap_only)
    }

    /// Like [`UserCache::lookup_in`], reusing already-normalized/canonicalized workspace and source paths.
    pub(crate) fn lookup_in_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        leap_only: bool,
    ) -> Option<Entry> {
        if let Some(entry) = self.lookup_with_workspace_precomputed(key, norm_src, Some(real_src), Some(canon_ws))
            && (!leap_only || leap_built(self, &entry))
        {
            return Some(entry);
        }
        if leap_only {
            return None;
        }
        let skey = stand_in_key(key, canon_ws, norm_src, real_src);
        let (path, entry) = self.read_index(&skey)?;
        if entry.get("workspace").and_then(|v| v.as_str()) != Some(canon_ws.to_string_lossy().as_ref()) {
            return None;
        }
        let stock_files_json = entry.get("stock_files").and_then(|v| v.as_array())?;
        if stock_files_json.is_empty() {
            return None;
        }
        let mut stock_files = Vec::with_capacity(stock_files_json.len());
        for item in stock_files_json {
            let (Some(file), Some(hash)) = (item[0].as_str(), item[1].as_str()) else { return None };
            // Verify the recorded current path directly (without canonicalizing away symlinks) so retargeting a
            // symlink invalidates even if the old target file still exists on disk.
            if !self.verify_blake3(Path::new(file), hash, Some(canon_ws)) {
                return None;
            }
            stock_files.push(PathBuf::from(file));
        }
        self.validate_entry(&entry, &path, norm_src, Some(canon_ws), Some((norm_src, real_src)), stock_files, true)
    }

    /// Phase 1 of batch lookup: read index metadata and check artifact presence/scoping without hashing
    /// `stock_files` or `reads`, so callers can resolve topological artifact keys before validating files in parallel.
    pub(crate) fn read_candidate(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        leap_only: bool,
    ) -> Option<CandidateEntry> {
        if let Some((path, entry)) = self.read_index(key) {
            let (cand_path, cand_entry, scoped) = if entry.get("path_dependent").and_then(|v| v.as_bool()) == Some(true) {
                let path_key = key_for_path(key, norm_src, real_src);
                self.read_index(&path_key).map(|(p, e)| (p, e, true))
            } else {
                Some((path, entry, false))
            }
            .map_or((None, None, false), |(p, e, s)| (Some(p), Some(e), s));
            if let (Some(cand_path), Some(cand_entry)) = (cand_path, cand_entry)
                && let Some(cand) = self.parse_candidate(
                    &cand_entry,
                    &cand_path,
                    norm_src,
                    scoped.then_some((norm_src, real_src)),
                    Vec::new(),
                    scoped,
                    false,
                )
                && (!leap_only || leap_built_artifact(self, &cand.artifact))
            {
                return Some(cand);
            }
        }
        if leap_only {
            return None;
        }
        let skey = stand_in_key(key, canon_ws, norm_src, real_src);
        let (path, entry) = self.read_index(&skey)?;
        if entry.get("workspace").and_then(|v| v.as_str()) != Some(canon_ws.to_string_lossy().as_ref()) {
            return None;
        }
        let stock_files_json = entry.get("stock_files").and_then(|v| v.as_array())?;
        if stock_files_json.is_empty() {
            return None;
        }
        let mut stock_files = Vec::with_capacity(stock_files_json.len());
        for item in stock_files_json {
            let (Some(file), Some(hash)) = (item[0].as_str(), item[1].as_str()) else { return None };
            stock_files.push((file.to_owned(), hash.to_owned()));
        }
        self.parse_candidate(&entry, &path, norm_src, Some((norm_src, real_src)), stock_files, true, true)
    }

    /// Phase 1 fallback for cross-worktree stand-in reuse: probe the content-addressed stand-in index entry for
    /// `key` and a Lake-verified local `payload`. Never writes index files; [`UserCache::validate_and_seed_candidate`]
    /// verifies `Origin::StandIn` and seeds the current workspace's `stand_in_key` in parallel during Phase 3.
    pub(crate) fn read_stand_in_content_candidate(
        &self,
        key: &Hash,
        payload: &LocalStockPayload,
        norm_src: &Path,
        leap_only: bool,
    ) -> Option<CandidateEntry> {
        if leap_only {
            return None;
        }
        let ckey = stand_in_content_key(key, &payload.payload_digest);
        let (path, entry) = self.read_index(&ckey)?;
        let expected_digest = crate::artifact::hex(&payload.payload_digest);
        if entry.get("payload_digest").and_then(|v| v.as_str()) != Some(expected_digest.as_str()) {
            return None;
        }
        let messages = entry.get("messages").and_then(|v| v.as_str())?;
        if messages != payload.messages {
            return None;
        }
        let artifact = crate::artifact::of_hex(entry["artifact"].as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let stored = crate::artifact::path(&self.store, &artifact);
        if !stored.is_file() {
            return None;
        }
        let self_digests = entry.get("self_digests").and_then(|v| serde_json::from_value(v.clone()).ok());
        let stock_files_json = payload
            .stock_files
            .iter()
            .map(|(p, h)| (p.to_string_lossy().into_owned(), crate::artifact::hex(h)))
            .collect();
        Some(CandidateEntry {
            artifact,
            messages: messages.to_owned(),
            reads_json: Vec::new(),
            stock_files_json,
            norm_src: norm_src.to_path_buf(),
            path_dependent: true,
            from_stand_in: true,
            from_content_stand_in: true,
            self_digests,
        })
    }

    /// Direct lookup of a content-addressed `Origin::StandIn` entry matching `key` and a Lake-verified local
    /// `payload`, seeding the current workspace's `stand_in_key` (and optional `iface_key`) on hit so subsequent
    /// lookups in this workspace hit directly via `stand_in_key` + `FileStampStore`.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn lookup_stand_in_by_content(
        &self,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        payload: &LocalStockPayload,
        norm_src: &Path,
        real_src: &Path,
        canon_ws: &Path,
        leap_only: bool,
    ) -> Option<Entry> {
        let cand = self.read_stand_in_content_candidate(key, payload, norm_src, leap_only)?;
        self.validate_and_seed_candidate(&cand, module, key, iface_key, real_src, canon_ws)
    }

    /// Phase 2 of batch lookup: validate a [`CandidateEntry`] (and for content-matched stand-ins, verify
    /// `Origin::StandIn` and seed this workspace's `stand_in_key` so subsequent lookups hit directly).
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn validate_and_seed_candidate(
        &self,
        cand: &CandidateEntry,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        real_src: &Path,
        canon_ws: &Path,
    ) -> Option<Entry> {
        if !cand.from_content_stand_in {
            return self.validate_candidate_ref(cand, canon_ws);
        }
        if !stand_in_artifact(self, &cand.artifact) {
            return None;
        }
        let hashed: Vec<[&str; 2]> = cand
            .stock_files_json
            .iter()
            .map(|(p, h)| [p.as_str(), h.as_str()])
            .collect();
        let mut ws_entry = serde_json::json!({
            "artifact": crate::artifact::hex(&cand.artifact),
            "messages": cand.messages,
            "reads": [],
            "workspace": canon_ws.to_string_lossy(),
            "source_path": cand.norm_src.to_string_lossy(),
            "real_source_path": real_src.to_string_lossy(),
            "stock_files": hashed,
        });
        if let Some(d) = cand.self_digests {
            ws_entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
        }
        self.write_index(&stand_in_key(key, canon_ws, &cand.norm_src, real_src), &ws_entry);
        if let Some(ik) = iface_key
            && ik != key
        {
            self.write_index(&stand_in_key(ik, canon_ws, &cand.norm_src, real_src), &ws_entry);
        }
        self.touch_module_mark(module);
        Some(Entry {
            artifact: cand.artifact,
            messages: cand.messages.clone(),
            reads: Vec::new(),
            missing_reads: Vec::new(),
            stock_files: cand.stock_files_json.iter().map(|(p, _)| PathBuf::from(p)).collect(),
            path_dependent: true,
            self_digests: cand.self_digests,
        })
    }

    /// Phase 2 of batch lookup: validate `stock_files`, `reads`, and `missing_reads` of a [`CandidateEntry`].
    pub(crate) fn validate_candidate_ref(&self, cand: &CandidateEntry, canon_ws: &Path) -> Option<Entry> {
        let mut stock_files = Vec::with_capacity(cand.stock_files_json.len());
        for (file, hash) in &cand.stock_files_json {
            if !self.verify_blake3(Path::new(file), hash, Some(canon_ws)) {
                return None;
            }
            stock_files.push(PathBuf::from(file));
        }
        let (reads, missing_reads, has_external_abs) =
            self.validate_reads(&cand.reads_json, &cand.norm_src, Some(canon_ws), cand.path_dependent)?;
        Some(Entry {
            artifact: cand.artifact,
            messages: cand.messages.clone(),
            reads,
            missing_reads,
            stock_files,
            path_dependent: cand.path_dependent,
            has_external_abs,
            self_digests: cand.self_digests,
        })
    }

    #[allow(clippy::too_many_arguments)]
    fn parse_candidate(
        &self,
        entry: &serde_json::Value,
        path: &Path,
        source: &Path,
        expected_source_path: Option<(&Path, &Path)>,
        stock_files_json: Vec<(String, String)>,
        path_dependent: bool,
        from_stand_in: bool,
    ) -> Option<CandidateEntry> {
        if let Some((norm_src, real_src)) = expected_source_path {
            if entry.get("source_path").and_then(|v| v.as_str()) != Some(norm_src.to_string_lossy().as_ref()) {
                return None;
            }
            if entry.get("real_source_path").and_then(|v| v.as_str()) != Some(real_src.to_string_lossy().as_ref()) {
                return None;
            }
        } else if entry.get("source_path").is_some()
            || entry.get("real_source_path").is_some()
            || entry.get("workspace").is_some()
        {
            return None;
        }
        let artifact = crate::artifact::of_hex(entry["artifact"].as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let stored = crate::artifact::path(&self.store, &artifact);
        if !stored.is_file() {
            return None;
        }
        let reads_json = entry["reads"].as_array().expect("an index entry's reads").clone();
        let messages = entry["messages"].as_str().expect("an index entry's messages").to_owned();
        let self_digests = entry.get("self_digests").and_then(|v| serde_json::from_value(v.clone()).ok());
        Some(CandidateEntry {
            artifact,
            messages,
            reads_json,
            stock_files_json,
            norm_src: source.to_path_buf(),
            path_dependent,
            from_stand_in,
            from_content_stand_in: false,
            self_digests,
        })
    }

    /// The entry of `key`, when the store has its artifact and the files the module read are unchanged: those its entry
    /// names relative to the directory of the module's source `source`, as [`UserCache::record`] keeps them, so that an
    /// entry another machine's build made serves a checkout of the same package anywhere. When the module observed or
    /// embedded its source path, lookup redirects to the entry scoped to both `source`'s lexical path (matching Lake's
    /// `mod.leanFile`) and its canonical target (so symlink retargeting with identical bytes still invalidates).
    #[cfg(test)]
    pub(crate) fn lookup(&self, key: &Hash, source: &Path) -> Option<Entry> {
        let norm_src = normalize_source(source);
        self.lookup_with_workspace_precomputed(key, &norm_src, None, None)
    }

    fn lookup_with_workspace_precomputed(
        &self,
        key: &Hash,
        norm_src: &Path,
        real_src: Option<&Path>,
        canon_ws: Option<&Path>,
    ) -> Option<Entry> {
        let (path, entry) = self.read_index(key)?;
        if entry.get("path_dependent").and_then(|v| v.as_bool()) == Some(true) {
            let owned_real;
            let real_src = match real_src {
                Some(r) => r,
                None => {
                    owned_real = canonical_path(norm_src);
                    &owned_real
                }
            };
            let path_key = key_for_path(key, norm_src, real_src);
            let (scoped_path, scoped_entry) = self.read_index(&path_key)?;
            return self.validate_entry(&scoped_entry, &scoped_path, norm_src, canon_ws, Some((norm_src, real_src)), Vec::new(), true);
        }
        self.validate_entry(&entry, &path, norm_src, canon_ws, None, Vec::new(), false)
    }

    fn read_index(&self, key: &Hash) -> Option<(PathBuf, serde_json::Value)> {
        let path = self.index.join(crate::artifact::hex(key));
        let text = match std::fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
            Err(e) => panic!("{}: {e}", path.display()),
        };
        let entry: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        Some((path, entry))
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_entry(
        &self,
        entry: &serde_json::Value,
        path: &Path,
        source: &Path,
        canon_ws: Option<&Path>,
        expected_source_path: Option<(&Path, &Path)>,
        stock_files: Vec<PathBuf>,
        path_dependent: bool,
    ) -> Option<Entry> {
        if let Some((norm_src, real_src)) = expected_source_path {
            if entry.get("source_path").and_then(|v| v.as_str()) != Some(norm_src.to_string_lossy().as_ref()) {
                return None;
            }
            if entry.get("real_source_path").and_then(|v| v.as_str()) != Some(real_src.to_string_lossy().as_ref()) {
                return None;
            }
        } else if entry.get("source_path").is_some()
            || entry.get("real_source_path").is_some()
            || entry.get("workspace").is_some()
        {
            return None;
        }
        let artifact = crate::artifact::of_hex(entry["artifact"].as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        // An artifact the store no longer has (pruned) leaves the module to build.
        let stored = crate::artifact::path(&self.store, &artifact);
        if !stored.is_file() { return None; }
        let (reads, missing_reads, has_external_abs) = self.validate_reads(
            entry["reads"].as_array().expect("an index entry's reads"),
            source,
            canon_ws,
            expected_source_path.is_some(),
        )?;
        let self_digests = entry.get("self_digests").and_then(|v| serde_json::from_value(v.clone()).ok());
        Some(Entry {
            artifact,
            messages: entry["messages"].as_str().expect("an index entry's messages").to_owned(),
            reads,
            missing_reads,
            stock_files,
            path_dependent,
            has_external_abs,
            self_digests,
        })
    }

    fn validate_reads(
        &self,
        reads_json: &[serde_json::Value],
        source: &Path,
        canon_ws: Option<&Path>,
        allow_abs: bool,
    ) -> Option<(Vec<PathBuf>, Vec<PathBuf>, bool)> {
        let dir = source.parent().expect("a source's directory");
        let mut reads = Vec::new();
        let mut missing_reads = Vec::new();
        let mut has_external_abs = false;
        for read in reads_json {
            let obj = read.as_object()?;
            let kind = obj.get("kind").and_then(|v| v.as_str())?;
            let raw_path = obj.get("path").and_then(|v| v.as_str())?;
            if raw_path.is_empty() {
                return None;
            }
            let hash = match obj.get("hash") {
                Some(serde_json::Value::String(s)) => Some(s.as_str()),
                Some(serde_json::Value::Null) => None,
                _ => return None,
            };
            let rel = Path::new(raw_path);
            let file = match kind {
                "cwd" => {
                    if rel.is_absolute() {
                        return None;
                    }
                    canon_ws?.join(rel)
                }
                "source_rel" => {
                    if rel.is_absolute() {
                        return None;
                    }
                    dir.join(rel)
                }
                "parent_rel" => {
                    if rel.is_absolute() {
                        return None;
                    }
                    let up = leading_parents(rel);
                    if !no_symlink_ancestors(dir, up) {
                        return None;
                    }
                    dir.join(rel)
                }
                "abs" => {
                    // Direct absolute reads are only valid in source-scoped entries, never portable ones.
                    if !allow_abs || !rel.is_absolute() {
                        return None;
                    }
                    rel.to_path_buf()
                }
                "external_abs" => {
                    if !rel.is_absolute() {
                        return None;
                    }
                    has_external_abs = true;
                    rel.to_path_buf()
                }
                _ => return None,
            };
            match hash {
                Some(hash) => {
                    if !self.verify_blake3(&file, hash, canon_ws) {
                        return None;
                    }
                    reads.push(file);
                }
                None => match std::fs::metadata(&file) {
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => missing_reads.push(file),
                    _ => return None,
                },
            }
        }
        Some((reads, missing_reads, has_external_abs))
    }

    /// The store's artifact `artifact` in the build's store `build` as well.
    pub(crate) fn fetch(&self, artifact: &Hash, build: &Path) {
        link(&crate::artifact::path(&self.store, artifact), &crate::artifact::path(build, artifact));
    }

    /// Record the artifact `artifact` of the build's store `build` as `key`'s, a key of module key `module`, with the
    /// module's messages `messages` and the files `reads` its elaboration read. Fails closed (returns `false` without
    /// writing an index entry) if any observed read cannot be hashed or classified safely (never drops a read). When
    /// `path_dependent` is true (or an arbitrary absolute read requires source scoping), the entry is stored under a
    /// key scoped to both the lexical source path and its canonical target, with a redirect marker at `key`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        reads: &[ObservedRead],
        source: &Path,
        workspace: &Path,
        build: &Path,
        path_dependent: bool,
    ) -> bool {
        self.record_with_interface(module, key, None, None, artifact, messages, reads, source, workspace, None, build, path_dependent, false)
    }

    /// Like [`UserCache::record`], additionally publishing under `iface_key` and storing `self_digests` so
    /// downstream `module` builds can reuse this artifact across private edits to its imports.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_with_interface(
        &self,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        self_digests: Option<crate::build::interface::SelfDigests>,
        artifact: &Hash,
        messages: &str,
        reads: &[ObservedRead],
        source: &Path,
        workspace: &Path,
        module_name: Option<&str>,
        build: &Path,
        path_dependent: bool,
        source_derived_reads: bool,
    ) -> bool {
        let norm_src = normalize_source(source);
        let dir = norm_src.parent().expect("a source's directory");
        let canon_ws = canonical_path(workspace);
        let norm_ws = normalize_source(workspace);
        let mod_root = module_name.and_then(|n| module_source_root(&norm_src, n));
        let canon_mod_root = mod_root.as_ref().map(|r| canonical_path(r));
        let mut source_bytes: Option<Option<Vec<u8>>> = None;
        let mut effective_path_dependent = path_dependent;
        let mut recorded_reads: Vec<serde_json::Value> = Vec::with_capacity(reads.len());
        for read in reads {
            if read.raw.as_os_str().is_empty() || !read.abs.is_absolute() {
                return false;
            }
            let clean_abs = normalize_source(&read.abs);
            let (kind, stored_path, check_path) = if !read.raw.is_absolute() {
                let expected = normalize_source(&canon_ws.join(&read.raw));
                if clean_abs != expected {
                    return false;
                }
                ("cwd", read.raw.clone(), expected)
            } else {
                let clean_raw = normalize_source(&read.raw);
                let in_ws = clean_abs.starts_with(&canon_ws) || clean_abs.starts_with(&norm_ws);
                let in_mod_tree = in_ws
                    || mod_root.as_ref().is_some_and(|r| clean_abs.starts_with(r))
                    || canon_mod_root.as_ref().is_some_and(|r| clean_abs.starts_with(r));
                let derived_in_tree = source_derived_reads
                    && clean_raw == clean_abs
                    && in_mod_tree
                    && !source_mentions_path(source, &clean_abs, &mut source_bytes);
                if read.source_relative || derived_in_tree {
                    if clean_raw != clean_abs {
                        return false;
                    }
                    if let Ok(rel) = clean_raw.strip_prefix(dir)
                        && !rel.as_os_str().is_empty()
                        && !rel.is_absolute()
                    {
                        ("source_rel", rel.to_path_buf(), clean_raw)
                    } else {
                        let rel = relative(dir, &clean_abs);
                        let up = leading_parents(&rel);
                        if !rel.as_os_str().is_empty() && !rel.is_absolute() && (up == 0 || no_symlink_ancestors(dir, up)) {
                            ("parent_rel", rel, clean_abs)
                        } else {
                            effective_path_dependent = true;
                            ("abs", clean_abs.clone(), clean_abs)
                        }
                    }
                } else if !in_mod_tree && !clean_abs.starts_with(dir) {
                    // Fixed absolute read outside the workspace and package tree (e.g. toolchain `cadical`):
                    // reusable across worktrees on this machine via exact BLAKE3 validation, omitted from packs.
                    ("external_abs", clean_abs.clone(), clean_abs)
                } else {
                    effective_path_dependent = true;
                    ("abs", clean_abs.clone(), clean_abs)
                }
            };
            let hash: Option<String> = match std::fs::metadata(&check_path) {
                Ok(meta) if meta.is_file() => match std::fs::read(&check_path) {
                    Ok(bytes) => Some(blake3::hash(&bytes).to_hex().to_string()),
                    Err(_) => return false,
                },
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
                _ => return false,
            };
            recorded_reads.push(serde_json::json!({
                "kind": kind,
                "path": stored_path.to_string_lossy(),
                "hash": hash,
            }));
        }
        link(&crate::artifact::path(build, artifact), &crate::artifact::path(&self.store, artifact));
        self.write_source_index(key, artifact, messages, &recorded_reads, &norm_src, effective_path_dependent, self_digests);
        if let Some(ik) = iface_key {
            self.write_source_index(ik, artifact, messages, &recorded_reads, &norm_src, effective_path_dependent, self_digests);
        }
        self.touch_module_mark(module);
        true
    }

    #[allow(clippy::too_many_arguments)]
    fn write_source_index(
        &self,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        recorded_reads: &[serde_json::Value],
        norm_src: &Path,
        effective_path_dependent: bool,
        self_digests: Option<crate::build::interface::SelfDigests>,
    ) {
        if effective_path_dependent {
            let real_src = canonical_path(norm_src);
            let path_key = key_for_path(key, norm_src, &real_src);
            let mut scoped = serde_json::json!({
                "artifact": crate::artifact::hex(artifact),
                "messages": messages,
                "reads": recorded_reads,
                "source_path": norm_src.to_string_lossy(),
                "real_source_path": real_src.to_string_lossy(),
            });
            if let Some(d) = self_digests {
                scoped["self_digests"] = serde_json::to_value(d).expect("self_digests");
            }
            self.write_index(&path_key, &scoped);
            self.write_index(key, &serde_json::json!({"path_dependent": true}));
        } else {
            let mut entry = serde_json::json!({"artifact": crate::artifact::hex(artifact), "messages": messages, "reads": recorded_reads});
            if let Some(d) = self_digests {
                entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
            }
            self.write_index(key, &entry);
        }
    }

    /// Record a converted stock `.olean` (`Origin::StandIn`) under a workspace- and source-scoped key bound to the
    /// exact `(current_path, blake3)` pairs consumed during conversion (`stock_files`), leaving `index/<key>` untouched
    /// so portable source builds and `--no-olean` remain independent and unknown stock provenance never crosses
    /// checkouts. Fails closed (declines to publish) if `stock_files` is empty or if any current path on disk no longer
    /// matches the consumed hash (e.g. concurrent Lake replacement or symlink retargeting).
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_stand_in(
        &self,
        module: &Hash,
        key: &Hash,
        artifact: &Hash,
        messages: &str,
        source: &Path,
        workspace: &Path,
        stock_files: &[(PathBuf, Hash)],
        build: &Path,
    ) -> bool {
        self.record_stand_in_with_interface(module, key, None, None, artifact, messages, source, workspace, stock_files, build)
    }

    /// Like [`UserCache::record_stand_in`], additionally publishing under `iface_key` and storing `self_digests`.
    #[allow(clippy::too_many_arguments)]
    pub(super) fn record_stand_in_with_interface(
        &self,
        module: &Hash,
        key: &Hash,
        iface_key: Option<&Hash>,
        self_digests: Option<crate::build::interface::SelfDigests>,
        artifact: &Hash,
        messages: &str,
        source: &Path,
        workspace: &Path,
        stock_files: &[(PathBuf, Hash)],
        build: &Path,
    ) -> bool {
        if stock_files.is_empty() {
            return false;
        }
        let canon_ws = canonical_path(workspace);
        let mut hashed = Vec::with_capacity(stock_files.len());
        let mut verified_pairs = Vec::with_capacity(stock_files.len());
        for (file, consumed_hash) in stock_files {
            let current = if file.is_absolute() { file.clone() } else { canon_ws.join(file) };
            let Ok(bytes) = std::fs::read(&current) else { return false };
            if blake3::hash(&bytes).as_bytes() != consumed_hash {
                return false;
            }
            hashed.push([current.to_string_lossy().into_owned(), crate::artifact::hex(consumed_hash)]);
            verified_pairs.push((current, *consumed_hash));
        }
        link(&crate::artifact::path(build, artifact), &crate::artifact::path(&self.store, artifact));
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let mut entry = serde_json::json!({
            "artifact": crate::artifact::hex(artifact),
            "messages": messages,
            "reads": [],
            "workspace": canon_ws.to_string_lossy(),
            "source_path": norm_src.to_string_lossy(),
            "real_source_path": real_src.to_string_lossy(),
            "stock_files": hashed,
        });
        if let Some(d) = self_digests {
            entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
        }
        self.write_index(&stand_in_key(key, &canon_ws, &norm_src, &real_src), &entry);
        if let Some(ik) = iface_key {
            self.write_index(&stand_in_key(ik, &canon_ws, &norm_src, &real_src), &entry);
        }
        if let Some(payload_digest) = stock_payload_digest(&verified_pairs, messages) {
            let mut content_entry = serde_json::json!({
                "artifact": crate::artifact::hex(artifact),
                "messages": messages,
                "payload_digest": crate::artifact::hex(&payload_digest),
            });
            if let Some(d) = self_digests {
                content_entry["self_digests"] = serde_json::to_value(d).expect("self_digests");
            }
            self.write_index(&stand_in_content_key(key, &payload_digest), &content_entry);
            if let Some(ik) = iface_key {
                self.write_index(&stand_in_content_key(ik, &payload_digest), &content_entry);
            }
        }
        self.touch_module_mark(module);
        true
    }

    /// Record a kernel-repacked artifact (`new_artifact`, built from `old_artifact` after an interface-key hit at
    /// `iface_key`) under `exact_key` (and refresh `iface_key`), preserving all validated metadata (`messages`, `reads`,
    /// `stock_files`, scoping, `self_digests`) verbatim from the original index entry.
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn record_repacked(
        &self,
        module: &Hash,
        exact_key: &Hash,
        iface_key: &Hash,
        old_artifact: &Hash,
        new_artifact: &Hash,
        source: &Path,
        workspace: &Path,
        build: &Path,
        leap_only: bool,
    ) -> bool {
        let canon_ws = canonical_path(workspace);
        let norm_src = normalize_source(source);
        let real_src = canonical_path(&norm_src);
        let old_hex = crate::artifact::hex(old_artifact);
        let new_hex = crate::artifact::hex(new_artifact);

        // Locate the original index entry at `iface_key` (portable, path-dependent, or stand-in).
        enum Kind {
            Portable(serde_json::Value),
            PathScoped(serde_json::Value),
            StandIn(serde_json::Value),
        }
        let found = if let Some((_, entry)) = self.read_index(iface_key) {
            if entry.get("path_dependent").and_then(|v| v.as_bool()) == Some(true) {
                let pkey = key_for_path(iface_key, &norm_src, &real_src);
                self.read_index(&pkey)
                    .filter(|(_, e)| e.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()))
                    .map(|(_, e)| Kind::PathScoped(e))
            } else if entry.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()) {
                Some(Kind::Portable(entry))
            } else {
                None
            }
        } else {
            None
        }
        .or_else(|| {
            if leap_only {
                return None;
            }
            let skey = stand_in_key(iface_key, &canon_ws, &norm_src, &real_src);
            self.read_index(&skey)
                .filter(|(_, e)| e.get("artifact").and_then(|v| v.as_str()) == Some(old_hex.as_str()))
                .map(|(_, e)| Kind::StandIn(e))
        });
        let Some(kind) = found else { return false };

        link(&crate::artifact::path(build, new_artifact), &crate::artifact::path(&self.store, new_artifact));
        match kind {
            Kind::Portable(mut e) => {
                e["artifact"] = serde_json::Value::String(new_hex);
                self.write_index(exact_key, &e);
                self.write_index(iface_key, &e);
            }
            Kind::PathScoped(mut e) => {
                e["artifact"] = serde_json::Value::String(new_hex);
                self.write_index(&key_for_path(exact_key, &norm_src, &real_src), &e);
                self.write_index(exact_key, &serde_json::json!({"path_dependent": true}));
                self.write_index(&key_for_path(iface_key, &norm_src, &real_src), &e);
                self.write_index(iface_key, &serde_json::json!({"path_dependent": true}));
            }
            Kind::StandIn(mut e) => {
                e["artifact"] = serde_json::Value::String(new_hex.clone());
                self.write_index(&stand_in_key(exact_key, &canon_ws, &norm_src, &real_src), &e);
                self.write_index(&stand_in_key(iface_key, &canon_ws, &norm_src, &real_src), &e);
                if let Some(messages) = e.get("messages").and_then(|v| v.as_str())
                    && let Some(arr) = e.get("stock_files").and_then(|v| v.as_array())
                    && let Some(pairs) = arr
                        .iter()
                        .map(|item| {
                            let file = item[0].as_str()?;
                            let hash = crate::artifact::of_hex(item[1].as_str()?).ok()?;
                            Some((PathBuf::from(file), hash))
                        })
                        .collect::<Option<Vec<_>>>()
                    && let Some(payload_digest) = stock_payload_digest(&pairs, messages)
                {
                    let mut content_entry = serde_json::json!({
                        "artifact": new_hex,
                        "messages": messages,
                        "payload_digest": crate::artifact::hex(&payload_digest),
                    });
                    if let Some(d) = e.get("self_digests") {
                        content_entry["self_digests"] = d.clone();
                    }
                    self.write_index(&stand_in_content_key(exact_key, &payload_digest), &content_entry);
                    self.write_index(&stand_in_content_key(iface_key, &payload_digest), &content_entry);
                }
            }
        }
        self.touch_module_mark(module);
        true
    }

    fn touch_module_mark(&self, module: &Hash) {
        let mark = self.modules.join(crate::artifact::hex(module));
        match std::fs::OpenOptions::new().write(true).create_new(true).open(&mark) {
            Ok(_) => {}
            Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
            Err(e) => panic!("{}: {e}", mark.display()),
        }
    }

    fn write_index(&self, key: &Hash, entry: &serde_json::Value) {
        let path = self.index.join(crate::artifact::hex(key));
        let staging = path.with_extension(format!("{}.tmp", std::process::id()));
        std::fs::write(&staging, entry.to_string()).unwrap_or_else(|e| panic!("{}: {e}", staging.display()));
        std::fs::rename(&staging, &path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    }
}

fn leading_parents(path: &Path) -> usize {
    path.components().take_while(|c| matches!(c, std::path::Component::ParentDir)).count()
}

/// Whether none of the `up` directory levels popped by `..` starting at `dir` is a symlink.
fn no_symlink_ancestors(dir: &Path, up: usize) -> bool {
    let mut cur = dir;
    for _ in 0..up {
        match std::fs::symlink_metadata(cur) {
            Ok(meta) if !meta.file_type().is_symlink() => {}
            _ => return false,
        }
        let Some(parent) = cur.parent() else { return false };
        cur = parent;
    }
    true
}

/// Normalize `source` to a clean lexical absolute path (removing `.` components) without resolving symlinks.
/// Compute the package source root of `source` for dotted Lean `module_name` by peeling matching trailing
/// components (e.g. `.../mathlib/Mathlib/Data/Nat/Basic.lean` for `Mathlib.Data.Nat.Basic` yields `.../mathlib`).
pub(super) fn module_source_root(source: &Path, module_name: &str) -> Option<PathBuf> {
    let parts: Vec<&str> = module_name.split('.').collect();
    if parts.is_empty() {
        return None;
    }
    if source.file_stem().and_then(|s| s.to_str()) != Some(*parts.last()?) {
        return None;
    }
    let mut cur = source.parent()?;
    for &part in parts[..parts.len() - 1].iter().rev() {
        if cur.file_name().and_then(|s| s.to_str()) != Some(part) {
            return None;
        }
        cur = cur.parent()?;
    }
    Some(cur.to_path_buf())
}

/// Whether `source`'s text literally mentions `target` (fail-closed if `source` cannot be read): prevents a hardcoded
/// literal absolute path inside a module from being recorded as source-relative even if the module also observed
/// `fileName`.
fn source_mentions_path(source: &Path, target: &Path, cache: &mut Option<Option<Vec<u8>>>) -> bool {
    let bytes = cache.get_or_insert_with(|| std::fs::read(source).ok());
    let Some(src) = bytes.as_deref() else {
        return true;
    };
    let needle = target.to_string_lossy();
    let needle = needle.as_bytes();
    !needle.is_empty() && src.windows(needle.len()).any(|w| w == needle)
}

pub(crate) fn normalize_source(source: &Path) -> PathBuf {
    let abs = std::path::absolute(source).unwrap_or_else(|_| source.to_path_buf());
    let mut out = PathBuf::new();
    for comp in abs.components() {
        if !matches!(comp, std::path::Component::CurDir) {
            out.push(comp.as_os_str());
        }
    }
    out
}

pub(crate) fn canonical_path(path: &Path) -> PathBuf {
    std::fs::canonicalize(path).unwrap_or_else(|_| normalize_source(path))
}

fn key_for_path(key: &Hash, source: &Path, real_source: &Path) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap module cache v3: path");
    h.update(key);
    for part in [source.as_os_str().as_encoded_bytes(), real_source.as_os_str().as_encoded_bytes()] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

fn stand_in_key(key: &Hash, workspace: &Path, source: &Path, real_source: &Path) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap module cache v4: stand-in");
    h.update(key);
    for part in [
        workspace.as_os_str().as_encoded_bytes(),
        source.as_os_str().as_encoded_bytes(),
        real_source.as_os_str().as_encoded_bytes(),
    ] {
        h.update(&(part.len() as u64).to_le_bytes());
        h.update(part);
    }
    *h.finalize().as_bytes()
}

fn stock_file_role(path: &Path) -> Option<&'static str> {
    let name = path.file_name()?.to_str()?;
    for role in ["olean.server", "olean.private", "olean", "ir.sig", "ir"] {
        if name.len() > role.len()
            && name.ends_with(role)
            && name.as_bytes()[name.len() - role.len() - 1] == b'.'
        {
            return Some(role);
        }
    }
    None
}

/// Content digest of a converted stock module's workspace-independent inputs: its `.olean*` and `.ir*` payload files
/// (excluding `.trace`, which embeds workspace paths in Lake's build log) plus its path-stripped `messages`.
/// Fails closed (`None`) if there are no payload files or any non-`.trace` file has an unrecognized role.
pub(crate) fn stock_payload_digest(stock_files: &[(PathBuf, Hash)], messages: &str) -> Option<Hash> {
    let mut h = blake3::Hasher::new_derive_key("leap module cache v4: stock payload");
    let mut count = 0u64;
    for (path, hash) in stock_files {
        if path.extension().is_some_and(|e| e == "trace") {
            continue;
        }
        let role = stock_file_role(path)?;
        h.update(&(role.len() as u64).to_le_bytes());
        h.update(role.as_bytes());
        h.update(hash);
        count += 1;
    }
    if count == 0 {
        return None;
    }
    h.update(&count.to_le_bytes());
    h.update(&(messages.len() as u64).to_le_bytes());
    h.update(messages.as_bytes());
    Some(*h.finalize().as_bytes())
}

fn stand_in_content_key(key: &Hash, payload_digest: &Hash) -> Hash {
    let mut h = blake3::Hasher::new_derive_key("leap module cache v4: stand-in content");
    h.update(key);
    h.update(payload_digest);
    *h.finalize().as_bytes()
}

/// Whether the artifact `artifact` in `cache`'s store is a stand-in of stock's build of the module.
pub(crate) fn stand_in_artifact(cache: &UserCache, artifact: &Hash) -> bool {
    let path = crate::artifact::path(cache.store(), artifact);
    crate::artifact::Artifact::map(&path, artifact).is_ok_and(|a| a.header.origin == crate::artifact::Origin::StandIn)
}

/// Whether the artifact of `entry` is a stand-in of stock's build of the module (converted from its `.olean`).
pub(crate) fn stand_in(cache: &UserCache, entry: &Entry) -> bool {
    stand_in_artifact(cache, &entry.artifact)
}

fn leap_built_artifact(cache: &UserCache, artifact: &Hash) -> bool {
    let path = crate::artifact::path(cache.store(), artifact);
    crate::artifact::Artifact::map(&path, artifact).and_then(|a| {
        let own = a.header.origin != crate::artifact::Origin::StandIn;
        Ok(own && a.manifest()?.iter().all(|i| !i.stand_in))
    }).unwrap_or(false)
}

/// Whether the artifact of `entry` is leap's own build over leap's own builds: not a stand-in of stock's build of the
/// module, and none in its import closure (its manifest's `stand_in` marks).
pub(crate) fn leap_built(cache: &UserCache, entry: &Entry) -> bool {
    leap_built_artifact(cache, &entry.artifact)
}

/// `path` (absolute) relative to the directory `dir` (absolute): `..` for each of `dir`'s components past their common
/// prefix, then the rest of `path`.
fn relative(dir: &Path, path: &Path) -> PathBuf {
    let (a, b): (Vec<_>, Vec<_>) = (dir.components().collect(), path.components().collect());
    let common = a.iter().zip(&b).take_while(|(x, y)| x == y).count();
    let mut out: PathBuf = std::iter::repeat_n(std::path::Component::ParentDir, a.len() - common).collect();
    out.extend(&b[common..]);
    out
}

/// `to` as a hard link to `from`, or a copy across filesystems, unless it exists; a copy is written beside its place and
/// renamed into it.
fn link(from: &Path, to: &Path) {
    if to.exists() { return; }
    let dir = to.parent().expect("a store's directory");
    std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
    match std::fs::hard_link(from, to) {
        Ok(()) => {}
        Err(e) if e.kind() == std::io::ErrorKind::AlreadyExists => {}
        Err(e) if e.kind() == std::io::ErrorKind::CrossesDevices => {
            let staging = to.with_extension(format!("{}.tmp", std::process::id()));
            std::fs::copy(from, &staging).unwrap_or_else(|e| panic!("{}: {e}", staging.display()));
            std::fs::rename(&staging, to).unwrap_or_else(|e| panic!("{}: {e}", to.display()));
        }
        Err(e) => panic!("{}: {e}", to.display()),
    }
}

#[cfg(test)]
mod tests {
    use super::{ObservedRead, UserCache};

    fn src_read(path: std::path::PathBuf) -> ObservedRead {
        ObservedRead { raw: path.clone(), abs: path, source_relative: true }
    }

    fn cwd_read(ws: &std::path::Path, rel: &str) -> ObservedRead {
        ObservedRead { raw: std::path::PathBuf::from(rel), abs: ws.join(rel), source_relative: false }
    }

    fn abs_read(path: std::path::PathBuf) -> ObservedRead {
        ObservedRead { raw: path.clone(), abs: path, source_relative: false }
    }

    /// A module another binary built is not this binary's: its entry is under the other build's key.
    #[test]
    fn another_binarys_entry_misses() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules"), stamps_dir: Some(root.join("file-stamps")), file_stamps: std::sync::RwLock::new(None) };
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build] { std::fs::create_dir_all(dir).unwrap(); }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        let (base, imports) = ([1; 32], [[2; 32]]);
        let other_module = UserCache::module_key_of("another build", &base, "M", b"def x := 1", "[]");
        let other = UserCache::key(&other_module, &imports);
        assert!(cache.record(&other_module, &other, &artifact, "", &[], &root.join("M.lean"), &root, &build, false));
        assert!(cache.lookup(&other, &root.join("M.lean")).is_some());
        assert!(cache.has_module(&other_module));
        let own_module = UserCache::module_key(&base, "M", b"def x := 1", "[]");
        assert_eq!(own_module, UserCache::module_key_of(env!("LEAP_BUILD_ID"), &base, "M", b"def x := 1", "[]"));
        assert!(!cache.has_module(&own_module), "another binary's entry marks this one's module");
        let own = UserCache::key(&own_module, &imports);
        assert!(cache.lookup(&own, &root.join("M.lean")).is_none(), "another binary's entry serves this one");
        assert_eq!(UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", None), own_module);
        let nat_a = UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", Some("aaa"));
        let nat_b = UserCache::module_key_with_natives(&base, "M", b"def x := 1", "[]", Some("bbb"));
        assert_ne!(nat_a, own_module);
        assert_ne!(nat_a, nat_b);
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module's read files are kept relative to its source: the entry serves a checkout of the package elsewhere,
    /// with the files there, and misses when one of them changed.
    #[test]
    fn reads_follow_the_checkout() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-reads-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules"), stamps_dir: Some(root.join("file-stamps")), file_stamps: std::sync::RwLock::new(None) };
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("a/pkg/Src"), &root.join("a/pkg/js"), &root.join("b/pkg/Src"), &root.join("b/pkg/js")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        for side in ["a", "b"] { std::fs::write(root.join(side).join("pkg/js/widget.js"), "widget").unwrap(); }
        let key = [3; 32];
        assert!(cache.record(&[4; 32], &key, &artifact, "", &[src_read(root.join("a/pkg/js/widget.js"))], &root.join("a/pkg/Src/M.lean"), &root.join("a"), &build, false));
        let entry = cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).expect("the entry from the other checkout");
        assert!(!entry.path_dependent);
        assert_eq!(entry.reads, [root.join("b/pkg/Src/../js/widget.js")]);
        std::fs::write(root.join("b/pkg/js/widget.js"), "changed").unwrap();
        assert!(cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).is_none(), "a changed read file");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Path-dependent modules never cross-hit between distinct checkouts, do not thrash each other in a shared cache,
    /// resolve symlinks by canonical source path, and leave path-independent modules portable across checkouts.
    #[test]
    fn path_dependent_entries_isolate_checkouts_without_thrashing() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-pathdep-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules"), stamps_dir: Some(root.join("file-stamps")), file_stamps: std::sync::RwLock::new(None) };
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &root.join("checkout-a/Src"), &root.join("checkout-b/Src")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let src_a = root.join("checkout-a/Src/M.lean");
        let src_b = root.join("checkout-b/Src/M.lean");
        std::fs::write(&src_a, "def x := 1").unwrap();
        std::fs::write(&src_b, "def x := 1").unwrap();
        let link_a = root.join("link-a");
        std::os::unix::fs::symlink(root.join("checkout-a"), &link_a).unwrap();

        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_a = write_art(b"artifact-from-a");
        let art_b = write_art(b"artifact-from-b");
        let art_pure = write_art(b"artifact-pure");

        let key = [10; 32];
        let mod_key = [11; 32];
        assert!(cache.record(&mod_key, &key, &art_a, "1:0: warning: from-a\n", &[], &src_a, &root.join("checkout-a"), &build, true));

        // Hits in A (including clean lexical aliases like `Src/./M.lean`), misses at a distinct symlink path or checkout B.
        let hit_a = cache.lookup(&key, &src_a).expect("hit in checkout A");
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.artifact, art_a);
        assert_eq!(hit_a.messages, "1:0: warning: from-a\n");
        let hit_clean = cache.lookup(&key, &root.join("checkout-a/Src/./M.lean")).expect("hit via uncleaned lexical path");
        assert_eq!(hit_clean.artifact, art_a);
        assert!(
            cache.lookup(&key, &link_a.join("Src/M.lean")).is_none(),
            "distinct lexical symlink path must not reuse another path's path-dependent entry",
        );
        assert!(cache.lookup(&key, &src_b).is_none(), "must miss in checkout B");

        // Recording B caches B without clobbering A.
        assert!(cache.record(&mod_key, &key, &art_b, "1:0: warning: from-b\n", &[], &src_b, &root.join("checkout-b"), &build, true));
        let hit_b = cache.lookup(&key, &src_b).expect("hit in checkout B");
        assert!(hit_b.path_dependent);
        assert_eq!(hit_b.artifact, art_b);
        assert_eq!(hit_b.messages, "1:0: warning: from-b\n");
        let still_a = cache.lookup(&key, &src_a).expect("checkout A still hits without thrashing");
        assert_eq!(still_a.artifact, art_a);
        assert_eq!(still_a.messages, "1:0: warning: from-a\n");

        // Path-independent entry stays portable across checkouts A and B.
        let pure_key = [12; 32];
        assert!(cache.record(&[13; 32], &pure_key, &art_pure, "1:0: warning: unused\n", &[], &src_a, &root.join("checkout-a"), &build, false));
        let pure_b = cache.lookup(&pure_key, &src_b).expect("portable hit in checkout B");
        assert!(!pure_b.path_dependent);
        assert_eq!(pure_b.artifact, art_pure);
        assert_eq!(pure_b.messages, "1:0: warning: unused\n");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Stock `.olean` stand-ins isolate distinct checkouts and distinct lexical symlinks sharing one canonical file,
    /// invalidate when their `.olean` changes, stay independent of `--no-olean`, and preserve portable source builds.
    #[test]
    fn stand_in_entries_isolate_checkouts_symlinks_and_no_olean() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules"), stamps_dir: Some(root.join("file-stamps")), file_stamps: std::sync::RwLock::new(None) };
        let build = root.join("build");
        let (ws_a, ws_b, shared) = (root.join("ws-a"), root.join("ws-checkout-b"), root.join("shared"));
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws_a, &ws_b, &shared] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        let sym_a = ws_a.join("M.lean");
        let sym_b = ws_b.join("M.lean");
        std::os::unix::fs::symlink(&shared_src, &sym_a).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym_b).unwrap();
        let olean_a = ws_a.join("M.olean");
        let olean_b = ws_b.join("M.olean");
        std::fs::write(&olean_a, b"stock-olean-a").unwrap();
        std::fs::write(&olean_b, b"stock-olean-b").unwrap();
        let hash_a = *blake3::hash(b"stock-olean-a").as_bytes();
        let hash_b = *blake3::hash(b"stock-olean-b").as_bytes();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let standin_a = mk_art(Origin::StandIn, b"standin-a");
        let standin_b = mk_art(Origin::StandIn, b"standin-b");
        let built_portable = mk_art(Origin::Built, b"built-portable");

        let (mod_key, key) = ([20; 32], [21; 32]);
        // Concurrent replacement before publication: consumed hash no longer matches disk -> fails closed.
        let stale_hash = *blake3::hash(b"v1-before-concurrent-lake").as_bytes();
        assert!(
            !cache.record_stand_in(&mod_key, &key, &standin_a, "v1\n", &sym_a, &ws_a, &[(olean_a.clone(), stale_hash)], &build),
            "concurrently replaced stock file must decline to publish",
        );
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none());

        assert!(cache.record_stand_in(&mod_key, &key, &standin_a, "from-olean-a\n", &sym_a, &ws_a, &[(olean_a.clone(), hash_a)], &build));

        // Same-checkout warm hit works in A and exposes stock_files for memo invalidation.
        let hit_a = cache.lookup_in(&key, &sym_a, &ws_a, false).expect("warm stand-in hit in ws-a");
        assert_eq!(hit_a.artifact, standin_a);
        assert!(hit_a.path_dependent);
        assert_eq!(hit_a.stock_files, vec![olean_a.clone()]);

        // Distinct workspace sharing the SAME canonical source file must MISS.
        assert!(cache.lookup_in(&key, &sym_b, &ws_b, false).is_none(), "stand-in must not cross distinct symlinked workspaces");

        // `--no-olean` (`leap_only = true`) ignores stand-ins completely.
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, true).is_none(), "leap_only must ignore stand-in");

        // Recording B's stand-in does not clobber A's stand-in.
        assert!(cache.record_stand_in(&mod_key, &key, &standin_b, "from-olean-b\n", &sym_b, &ws_b, &[(olean_b.clone(), hash_b)], &build));
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);
        assert_eq!(cache.lookup_in(&key, &sym_a, &ws_a, false).unwrap().artifact, standin_a);

        // Symlink retargeting with old target still present on disk MUST invalidate on reuse.
        let (target_v1, target_v2, link_olean) = (shared.join("v1.olean"), shared.join("v2.olean"), ws_a.join("Link.olean"));
        std::fs::write(&target_v1, b"olean-target-v1").unwrap();
        std::fs::write(&target_v2, b"olean-target-v2").unwrap();
        std::os::unix::fs::symlink(&target_v1, &link_olean).unwrap();
        let sym_key = [22; 32];
        let hash_v1 = *blake3::hash(b"olean-target-v1").as_bytes();
        assert!(cache.record_stand_in(&mod_key, &sym_key, &standin_a, "", &sym_a, &ws_a, &[(link_olean.clone(), hash_v1)], &build));
        assert!(cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_some());
        std::fs::remove_file(&link_olean).unwrap();
        std::os::unix::fs::symlink(&target_v2, &link_olean).unwrap();
        assert!(target_v1.is_file(), "old target stays present on disk");
        assert!(
            cache.lookup_in(&sym_key, &sym_a, &ws_a, false).is_none(),
            "retargeting symlinked stock file must invalidate even when old target still exists",
        );

        // Modifying A's `.olean` invalidates A's stand-in without affecting B.
        std::fs::write(&olean_a, b"stock-olean-a-v2").unwrap();
        assert!(cache.lookup_in(&key, &sym_a, &ws_a, false).is_none(), "modified .olean must invalidate stand-in");
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, standin_b);

        // A verified portable source build (`Origin::Built`) is shared across A and B for both modes.
        assert!(cache.record(&mod_key, &key, &built_portable, "", &[], &sym_a, &ws_a, &build, false));
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, true).unwrap().artifact, built_portable);
        assert_eq!(cache.lookup_in(&key, &sym_b, &ws_b, false).unwrap().artifact, built_portable);

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Individual symlinked `.lean` sources and symlinked read files isolate distinct lexical paths sharing one target,
    /// preserve portable cross-checkout hits when adjacent data matches, invalidate when either symlink is retargeted
    /// while its old target remains on disk, and enforce strict portable/scoped slot separation.
    #[test]
    fn symlink_source_and_reads_isolation_and_retargeting() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-symlink-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules"), stamps_dir: Some(root.join("file-stamps")), file_stamps: std::sync::RwLock::new(None) };
        let build = root.join("build");
        let (ws1, ws2, ws3, shared, targets) = (
            root.join("ws-1"),
            root.join("ws-checkout-2"),
            root.join("ws-3"),
            root.join("shared"),
            root.join("targets"),
        );
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            &ws1.join("Pkg"),
            &ws2.join("Pkg"),
            &ws3.join("Pkg"),
            &shared,
            &targets,
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let shared_src = shared.join("M.lean");
        std::fs::write(&shared_src, "def x := 1\n").unwrap();
        std::fs::write(shared.join("data.txt"), "from-target-dir").unwrap();
        std::fs::write(ws1.join("d1.txt"), "from-ws-1").unwrap();
        std::fs::write(ws1.join("d2.txt"), "from-ws-1-retargeted").unwrap();
        std::os::unix::fs::symlink(ws1.join("d1.txt"), ws1.join("Pkg/data.txt")).unwrap();
        std::fs::write(ws2.join("Pkg/data.txt"), "from-ws-2").unwrap();
        std::fs::write(ws3.join("Pkg/data.txt"), "from-ws-1").unwrap();
        let (sym1, sym2, sym3) = (ws1.join("Pkg/M.lean"), ws2.join("Pkg/M.lean"), ws3.join("Pkg/M.lean"));
        std::os::unix::fs::symlink(&shared_src, &sym1).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym2).unwrap();
        std::os::unix::fs::symlink(&shared_src, &sym3).unwrap();

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "Pkg.M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art1 = mk_art(Origin::Built, b"built-ws1");
        let art2 = mk_art(Origin::Built, b"built-ws2");
        let art_incl = mk_art(Origin::Built, b"built-include-only");
        let art_standin = mk_art(Origin::StandIn, b"standin-ws1");

        // 1. Path-dependent source builds at distinct lexical symlinks sharing `shared/M.lean` must isolate without thrashing.
        let (mod_key, pd_key) = ([30; 32], [31; 32]);
        assert!(cache.record(&mod_key, &pd_key, &art1, "ws1\n", &[], &sym1, &ws1, &build, true));
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("warm hit in ws1").artifact, art1);
        assert!(cache.lookup(&pd_key, &sym2).is_none(), "distinct lexical symlink must miss");
        assert!(cache.record(&mod_key, &pd_key, &art2, "ws2\n", &[], &sym2, &ws2, &build, true));
        assert_eq!(cache.lookup(&pd_key, &sym2).expect("warm hit in ws2").artifact, art2);
        assert_eq!(cache.lookup(&pd_key, &sym1).expect("ws1 still hits without thrash").artifact, art1);

        // 2. Portable static-relative `include_str` keeps reads relative to the symlink's directory:
        // hits when adjacent data matches (ws3), misses when adjacent data differs (ws2), and misses when symlinked
        // `data.txt` is retargeted while `d1.txt` stays on disk.
        let incl_key = [32; 32];
        assert!(cache.record(&[33; 32], &incl_key, &art_incl, "", &[src_read(ws1.join("Pkg/data.txt"))], &sym1, &ws1, &build, false));
        let hit_ws3 = cache.lookup(&incl_key, &sym3).expect("portable hit in ws3 with equal adjacent data");
        assert!(!hit_ws3.path_dependent);
        assert_eq!(hit_ws3.reads, vec![ws3.join("Pkg/data.txt")]);
        assert!(cache.lookup(&incl_key, &sym2).is_none(), "different adjacent data in ws2 must miss");
        std::fs::remove_file(ws1.join("Pkg/data.txt")).unwrap();
        std::os::unix::fs::symlink(ws1.join("d2.txt"), ws1.join("Pkg/data.txt")).unwrap();
        assert!(ws1.join("d1.txt").is_file(), "old data target remains on disk");
        assert!(
            cache.lookup(&incl_key, &sym1).is_none(),
            "retargeting symlinked read file must invalidate even while old target remains on disk",
        );

        // 3. Retargeting a `.lean` source symlink to a different target with identical bytes while the old target
        // remains on disk must invalidate both path-dependent source builds and converted stock stand-ins.
        let (t1, t2) = (targets.join("v1.lean"), targets.join("longer-v2.lean"));
        std::fs::write(&t1, "def same := 1\n").unwrap();
        std::fs::write(&t2, "def same := 1\n").unwrap();
        let ret_src = ws1.join("Pkg/Retarget.lean");
        std::os::unix::fs::symlink(&t1, &ret_src).unwrap();
        let olean = ws1.join("Retarget.olean");
        std::fs::write(&olean, b"stock-olean").unwrap();
        let olean_hash = *blake3::hash(b"stock-olean").as_bytes();
        let (ret_key, ret_si_key) = ([34; 32], [35; 32]);
        assert!(cache.record(&[36; 32], &ret_key, &art1, "", &[], &ret_src, &ws1, &build, true));
        assert!(cache.record_stand_in(&[37; 32], &ret_si_key, &art_standin, "", &ret_src, &ws1, &[(olean, olean_hash)], &build));
        assert!(cache.lookup(&ret_key, &ret_src).is_some());
        assert!(cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_some());

        std::fs::remove_file(&ret_src).unwrap();
        std::os::unix::fs::symlink(&t2, &ret_src).unwrap();
        assert!(t1.is_file(), "old source target remains on disk");
        assert!(
            cache.lookup(&ret_key, &ret_src).is_none(),
            "retargeting path-dependent source symlink must invalidate even with identical bytes",
        );
        assert!(
            cache.lookup_in(&ret_si_key, &ret_src, &ws1, false).is_none(),
            "retargeting stand-in source symlink must invalidate even with identical bytes",
        );

        // 4. Strict slot separation: a direct portable index entry carrying scoped fields is rejected.
        let bad_key = [38; 32];
        cache.write_index(&bad_key, &serde_json::json!({
            "artifact": crate::artifact::hex(&art1),
            "messages": "",
            "reads": [],
            "source_path": sym1.to_string_lossy(),
        }));
        assert!(cache.lookup(&bad_key, &sym1).is_none(), "scoped field in portable slot must be rejected");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Symlinked package directories (`ws/Pkg -> external/Pkg`) reading workspace-relative files, portable
    /// `parent_rel` reuse into symlinked directories, literal absolute decoys, missing-file probes (`ENOENT`),
    /// and fail-closed unreadable reads (never dropping reads).
    #[test]
    fn symlink_dir_cwd_parent_rel_decoy_and_missing_reads() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-symdir-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules"), stamps_dir: Some(root.join("file-stamps")), file_stamps: std::sync::RwLock::new(None) };
        let build = root.join("build");
        let (ws_sym, external, ws_real, ws_decoy) = (
            root.join("ws-sym"),
            root.join("external"),
            root.join("ws-real"),
            root.join("ws-decoy"),
        );
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            &ws_sym,
            &external.join("Pkg"),
            &ws_real.join("Pkg"),
            &ws_decoy.join("Pkg"),
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(external.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::fs::write(ws_real.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::fs::write(ws_decoy.join("Pkg/M.lean"), "def m := 1\n").unwrap();
        std::os::unix::fs::symlink(external.join("Pkg"), ws_sym.join("Pkg")).unwrap();

        let mk_art = |body: &[u8]| {
            let hdr = Header { module: "Pkg.M".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art = mk_art(b"art-body");

        // 1. `ws_sym/Pkg -> external/Pkg`: workspace-relative `data.txt` starts "A" in both `ws_sym/data.txt` and
        // `external/data.txt`. Changing ONLY `ws_sym/data.txt` to "B" MUST invalidate (never resolve `../data.txt`
        // to `external/data.txt`), and `Entry.reads` must expose `ws_sym/data.txt`.
        std::fs::write(ws_sym.join("data.txt"), "A").unwrap();
        std::fs::write(external.join("data.txt"), "A").unwrap();
        std::fs::write(ws_real.join("data.txt"), "A").unwrap();
        let cwd_key = [40; 32];
        let src_sym = ws_sym.join("Pkg/M.lean");
        let src_real = ws_real.join("Pkg/M.lean");
        assert!(cache.record(&[41; 32], &cwd_key, &art, "", &[cwd_read(&ws_sym, "data.txt")], &src_sym, &ws_sym, &build, false));
        let hit = cache.lookup_in(&cwd_key, &src_sym, &ws_sym, false).expect("warm hit with A");
        assert_eq!(hit.reads, vec![ws_sym.join("data.txt")]);
        // Portable reuse into real workspace with matching `ws_real/data.txt = "A"` hits and stamps `ws_real/data.txt`.
        let hit_real = cache.lookup_in(&cwd_key, &src_real, &ws_real, false).expect("portable cwd hit in real ws");
        assert_eq!(hit_real.reads, vec![ws_real.join("data.txt")]);
        // Change ONLY `ws_sym/data.txt` to "B" while `external/data.txt` stays "A": MUST MISS.
        std::fs::write(ws_sym.join("data.txt"), "B").unwrap();
        assert!(
            cache.lookup_in(&cwd_key, &src_sym, &ws_sym, false).is_none(),
            "changing ws_sym/data.txt must invalidate even when external/data.txt still holds A",
        );

        // 2. Portable `parent_rel` recorded in a real directory (`ws_real/Pkg`) must conservatively MISS when reused
        // through a symlinked directory (`ws_sym/Pkg -> external/Pkg`), while still hitting in real directories.
        let prel_key = [42; 32];
        assert!(cache.record(
            &[43; 32],
            &prel_key,
            &art,
            "",
            &[src_read(ws_real.join("data.txt"))],
            &src_real,
            &ws_real,
            &build,
            false,
        ));
        assert!(cache.lookup_in(&prel_key, &src_real, &ws_real, false).is_some());
        assert!(
            cache.lookup_in(&prel_key, &src_sym, &ws_sym, false).is_none(),
            "parent_rel crossing symlinked dir in ws_sym must conservatively miss",
        );

        // 3. Arbitrary absolute read under `source.parent()` (hardcoded literal `/ws_real/Pkg/lit.txt`, not builtin
        // `include_str`) must NOT portably hit in `ws_decoy` even if a matching decoy `/ws_decoy/Pkg/lit.txt` exists.
        std::fs::write(ws_real.join("Pkg/lit.txt"), "same").unwrap();
        std::fs::write(ws_decoy.join("Pkg/lit.txt"), "same").unwrap();
        let lit_key = [44; 32];
        assert!(cache.record(
            &[45; 32],
            &lit_key,
            &art,
            "",
            &[abs_read(ws_real.join("Pkg/lit.txt"))],
            &src_real,
            &ws_real,
            &build,
            false,
        ));
        let lit_hit = cache.lookup_in(&lit_key, &src_real, &ws_real, false).expect("warm hit in origin ws");
        assert!(lit_hit.path_dependent);
        assert!(
            cache.lookup_in(&lit_key, &ws_decoy.join("Pkg/M.lean"), &ws_decoy, false).is_none(),
            "literal absolute read must not hit decoy in another checkout",
        );

        // 4. `ENOENT` probe is recorded (never dropped) and invalidates when the absent file is created.
        let miss_key = [46; 32];
        assert!(cache.record(&[47; 32], &miss_key, &art, "", &[cwd_read(&ws_real, "opt.txt")], &src_real, &ws_real, &build, false));
        let hit_missing = cache.lookup_in(&miss_key, &src_real, &ws_real, false).expect("hit while opt.txt absent");
        assert_eq!(hit_missing.missing_reads, vec![ws_real.join("opt.txt")]);
        std::fs::write(ws_real.join("opt.txt"), "now-present").unwrap();
        assert!(cache.lookup_in(&miss_key, &src_real, &ws_real, false).is_none(), "creating absent file must invalidate");

        // 5. Unreadable read (e.g. directory -> EISDIR) fails closed (`record` returns false, never drops the read).
        let bad_read_key = [48; 32];
        assert!(
            !cache.record(&[49; 32], &bad_read_key, &art, "", &[cwd_read(&ws_real, "Pkg")], &src_real, &ws_real, &build, false),
            "unreadable read must fail closed instead of being dropped",
        );
        assert!(cache.lookup_in(&bad_read_key, &src_real, &ws_real, false).is_none());

        // 6. Temporary `setCurrentDir` into `sub` before relative read (positive AND absent) with decoy at workspace
        // root: `read.abs` (`ws_real/sub/...`) disagrees with `ws_real.join(read.raw)`, so `record` MUST fail closed.
        std::fs::create_dir_all(ws_real.join("sub")).unwrap();
        std::fs::write(ws_real.join("sub/data.txt"), "sub-v1").unwrap();
        std::fs::write(ws_real.join("data.txt"), "decoy").unwrap();
        let cd_pos_read = ObservedRead {
            raw: std::path::PathBuf::from("data.txt"),
            abs: ws_real.join("sub/data.txt"),
            source_relative: false,
        };
        let cd_pos_key = [50; 32];
        assert!(
            !cache.record(&[51; 32], &cd_pos_key, &art, "", &[cd_pos_read], &src_real, &ws_real, &build, false),
            "relative read after setCurrentDir must decline caching instead of hashing decoy ws/data.txt",
        );
        assert!(cache.lookup_in(&cd_pos_key, &src_real, &ws_real, false).is_none());

        let cd_abs_read = ObservedRead {
            raw: std::path::PathBuf::from("missing-opt.txt"),
            abs: ws_real.join("sub/missing-opt.txt"),
            source_relative: false,
        };
        let cd_abs_key = [52; 32];
        assert!(
            !cache.record(&[53; 32], &cd_abs_key, &art, "", &[cd_abs_read], &src_real, &ws_real, &build, false),
            "absent relative read after setCurrentDir must decline caching instead of checking decoy absence",
        );
        assert!(cache.lookup_in(&cd_abs_key, &src_real, &ws_real, false).is_none());

        // Unknown / non-absolute `read.abs` also fails closed.
        let unknown_cwd_read = ObservedRead {
            raw: std::path::PathBuf::from("data.txt"),
            abs: std::path::PathBuf::from("data.txt"),
            source_relative: false,
        };
        assert!(!cache.record(&[54; 32], &[55; 32], &art, "", &[unknown_cwd_read], &src_real, &ws_real, &build, false));

        // 7. Wrong path kinds and legacy `[rel, hash]` arrays are rejected by `validate_entry`.
        let decoy_hash = blake3::hash(b"decoy").to_hex().to_string();
        let malformed_reads = [
            serde_json::json!([{"kind": "cwd", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "source_rel", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "parent_rel", "path": ws_real.join("data.txt").to_string_lossy(), "hash": decoy_hash}]),
            serde_json::json!([{"kind": "cwd", "path": "", "hash": decoy_hash}]),
            serde_json::json!([["data.txt", decoy_hash]]),
        ];
        for (idx, bad_reads) in malformed_reads.into_iter().enumerate() {
            let k = [60 + idx as u8; 32];
            cache.write_index(&k, &serde_json::json!({
                "artifact": crate::artifact::hex(&art),
                "messages": "",
                "reads": bad_reads,
            }));
            assert!(cache.lookup_in(&k, &src_real, &ws_real, false).is_none(), "malformed read entry #{idx} must be rejected");
        }
        // `kind: "abs"` with a relative path in a scoped entry must also be rejected.
        let bad_abs_key = [70; 32];
        let real_src_norm = super::normalize_source(&src_real);
        let real_src_canon = super::canonical_path(&real_src_norm);
        let scoped_bad_key = super::key_for_path(&bad_abs_key, &real_src_norm, &real_src_canon);
        cache.write_index(&scoped_bad_key, &serde_json::json!({
            "artifact": crate::artifact::hex(&art),
            "messages": "",
            "reads": [{"kind": "abs", "path": "data.txt", "hash": decoy_hash}],
            "source_path": real_src_norm.to_string_lossy(),
            "real_source_path": real_src_canon.to_string_lossy(),
        }));
        cache.write_index(&bad_abs_key, &serde_json::json!({"path_dependent": true}));
        assert!(cache.lookup_in(&bad_abs_key, &src_real, &ws_real, false).is_none(), "relative path in kind=abs must be rejected");

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Settled `(lstat, stat) -> blake3` stamp cache accelerates unchanged settled files while invalidating on
    /// overwrite, truncation, atomic replacement, symlink retargeting, ancestor symlink retargeting, deletion,
    /// and never persisting unsettled files modified within `RACY`.
    #[test]
    fn file_stamp_store_freshness_and_symlink_invalidation() {
        use super::FileStampStore;
        let root = std::env::temp_dir().join(format!("leap-file-stamps-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let stamps_dir = root.join("stamps");
        let ws = root.join("ws");
        let dir_a = ws.join("dir_a");
        let dir_b = ws.join("dir_b");
        std::fs::create_dir_all(&dir_a).unwrap();
        std::fs::create_dir_all(&dir_b).unwrap();

        let regular = dir_a.join("mod.olean");
        let other = dir_b.join("mod.olean");
        let link_file = ws.join("link.olean");
        let link_dir = ws.join("sub");
        std::fs::write(&regular, b"original-bytes-v1").unwrap();
        std::fs::write(&other, b"other-bytes-v2").unwrap();
        std::os::unix::fs::symlink(&regular, &link_file).unwrap();
        std::os::unix::fs::symlink(&dir_a, &link_dir).unwrap();

        let h_v1 = blake3::hash(b"original-bytes-v1").to_hex().to_string();
        let h_v2 = blake3::hash(b"other-bytes-v2").to_hex().to_string();

        // 1. Freshly written (<2s) file verifies honestly, but must NOT be persisted into the stamp file.
        {
            let store = FileStampStore::open(&stamps_dir, &ws);
            assert!(store.verify_blake3(&regular, &h_v1));
            assert!(!store.verify_blake3(&regular, &h_v2));
            store.flush();
        }
        assert!(
            !stamps_dir.exists() || std::fs::read_dir(&stamps_dir).unwrap().next().is_none(),
            "racy (<2s) file must not be persisted to stamp cache",
        );

        // 2. Age files back by 10 seconds so they are settled (> RACY), then verify + flush + reload.
        let old_time = std::time::SystemTime::now() - std::time::Duration::from_secs(10);
        for p in [&regular, &other] {
            std::fs::File::options().write(true).open(p).unwrap().set_modified(old_time).unwrap();
        }
        // Set symlink mtime back via `touch -h`? On Linux, symlink mtime is checked too; test regular file first,
        // and test symlink retargeting after verifying via `FileStampStore`.
        let via_link_dir = link_dir.join("mod.olean");
        {
            let store = FileStampStore::open(&stamps_dir, &ws);
            assert!(store.verify_blake3(&regular, &h_v1));
            assert!(store.verify_blake3(&via_link_dir, &h_v1));
            store.flush();
        }
        let reloaded = FileStampStore::open(&stamps_dir, &ws);
        assert!(reloaded.lookup_loaded(&super::path_stamp_key(&regular)).is_some(), "settled regular file must persist");
        assert!(reloaded.lookup_loaded(&super::path_stamp_key(&via_link_dir)).is_some(), "settled file under symlinked dir must persist");
        assert!(reloaded.verify_blake3(&regular, &h_v1));
        assert!(reloaded.verify_blake3(&via_link_dir, &h_v1));

        // 2b. `UserCache::flush_and_release_stamps` drops the in-memory table and lazily reloads it on demand.
        {
            let uc = UserCache {
                store: root.join("artifacts"),
                index: root.join("index"),
                modules: root.join("modules"),
                stamps_dir: Some(stamps_dir.clone()),
                file_stamps: std::sync::RwLock::new(None),
            };
            uc.preload_stamps(&ws);
            assert!(uc.file_stamps.read().unwrap().is_some());
            assert!(uc.verify_blake3(&regular, &h_v1, Some(&ws)));
            uc.flush_and_release_stamps();
            assert!(uc.file_stamps.read().unwrap().is_none(), "stamp table must be released before fork");
            assert!(uc.verify_blake3(&regular, &h_v1, Some(&ws)), "released stamp table must reload lazily");
            uc.flush_and_release_stamps();
        }

        // 3. In-place overwrite invalidates cached stamp.
        std::fs::write(&regular, b"overwritten-bytes").unwrap();
        let h_over = blake3::hash(b"overwritten-bytes").to_hex().to_string();
        assert!(!reloaded.verify_blake3(&regular, &h_v1));
        assert!(reloaded.verify_blake3(&regular, &h_over));

        // 4. Truncation invalidates.
        std::fs::write(&regular, b"short").unwrap();
        assert!(!reloaded.verify_blake3(&regular, &h_over));

        // 5. Atomic replace invalidates even with same length.
        let tmp = dir_a.join("mod.olean.new");
        std::fs::write(&tmp, b"SH0RT").unwrap();
        std::fs::rename(&tmp, &regular).unwrap();
        assert!(!reloaded.verify_blake3(&regular, &blake3::hash(b"short").to_hex()));

        // 6. Ancestor directory symlink retargeting invalidates `via_link_dir`.
        std::fs::remove_file(&link_dir).unwrap();
        std::os::unix::fs::symlink(&dir_b, &link_dir).unwrap();
        assert!(!reloaded.verify_blake3(&via_link_dir, &h_v1));
        assert!(reloaded.verify_blake3(&via_link_dir, &h_v2));

        // 7. Trailing symlink retargeting invalidates `link_file`.
        assert!(reloaded.verify_blake3(&link_file, &blake3::hash(b"SH0RT").to_hex()));
        std::fs::remove_file(&link_file).unwrap();
        std::os::unix::fs::symlink(&other, &link_file).unwrap();
        assert!(!reloaded.verify_blake3(&link_file, &blake3::hash(b"SH0RT").to_hex()));
        assert!(reloaded.verify_blake3(&link_file, &h_v2));

        // 8. Deletion invalidates.
        std::fs::remove_file(&other).unwrap();
        assert!(!reloaded.verify_blake3(&link_file, &h_v2));
        assert!(!reloaded.verify_blake3(&via_link_dir, &h_v2));

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Regular-file `metadata`/`pathExists` probes invalidate on deletion and restoration while preserving warm hits,
    /// and replacing a probed file with a directory misses lookup and fails closed on record.
    #[test]
    fn metadata_probe_existing_deleted_restored_and_dir_fail_closed() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-meta-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache {
            store: root.join("artifacts"),
            index: root.join("index"),
            modules: root.join("modules"),
            stamps_dir: None,
            file_stamps: std::sync::RwLock::new(None),
        };
        let build = root.join("build");
        let ws = root.join("ws");
        for dir in [&cache.store, &cache.index, &cache.modules, &build, &ws.join("App")] {
            std::fs::create_dir_all(dir).unwrap();
        }
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::create_dir_all(p.parent().unwrap()).unwrap();
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_present = write_art(b"artifact-opt-true");
        let art_absent = write_art(b"artifact-opt-false");
        let src = ws.join("App/Opt.lean");
        std::fs::write(&src, "def opt : Bool := true").unwrap();
        let opt = ws.join("App/opt.txt");
        let read = cwd_read(&ws, "App/opt.txt");
        let mod_key = [81; 32];
        let key = [82; 32];

        // 1. Existing file -> record -> warm hit.
        std::fs::write(&opt, b"present").unwrap();
        assert!(cache.record(&mod_key, &key, &art_present, "OPT=true\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit = cache.lookup_in(&key, &src, &ws, false).expect("warm hit while probed file exists");
        assert_eq!(hit.artifact, art_present);
        assert_eq!(hit.reads, vec![ws.join("App/opt.txt")]);
        assert!(hit.missing_reads.is_empty());

        // 2. Delete file -> miss -> record absent -> warm absent hit.
        std::fs::remove_file(&opt).unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "deleting probed file must invalidate cache");
        assert!(cache.record(&mod_key, &key, &art_absent, "OPT=false\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit_absent = cache.lookup_in(&key, &src, &ws, false).expect("warm hit while probed file remains absent");
        assert_eq!(hit_absent.artifact, art_absent);
        assert!(hit_absent.reads.is_empty());
        assert_eq!(hit_absent.missing_reads, vec![ws.join("App/opt.txt")]);

        // 3. Restore file -> miss -> record present -> warm restored hit.
        std::fs::write(&opt, b"present").unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "restoring probed file must invalidate absent entry");
        assert!(cache.record(&mod_key, &key, &art_present, "OPT=true\n", std::slice::from_ref(&read), &src, &ws, &build, false));
        let hit_restored = cache.lookup_in(&key, &src, &ws, false).expect("warm hit after restoring probed file");
        assert_eq!(hit_restored.artifact, art_present);

        // 4. Replace file with directory -> miss & record fails closed (never puts a directory in `reads`).
        std::fs::remove_file(&opt).unwrap();
        std::fs::create_dir(&opt).unwrap();
        assert!(cache.lookup_in(&key, &src, &ws, false).is_none(), "replacing probed file with directory must invalidate");
        assert!(!cache.record(&mod_key, &key, &art_present, "", std::slice::from_ref(&read), &src, &ws, &build, false),
            "recording a directory observation must fail closed");

        std::fs::remove_dir_all(&root).unwrap();
    }

    #[test]
    fn interface_key_and_repack_preserve_digests_and_observations() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-iface-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let ws = root.join("ws");
        let build = root.join("build");
        let cache = UserCache {
            store: root.join("store"),
            index: root.join("index"),
            modules: root.join("modules"),
            stamps_dir: None,
            file_stamps: std::sync::RwLock::new(None),
        };
        for d in [&ws.join("Pkg"), &build, &cache.store, &cache.index, &cache.modules] {
            std::fs::create_dir_all(d).unwrap();
        }
        let write_art = |bytes: &[u8]| {
            let h = *blake3::hash(bytes).as_bytes();
            let p = crate::artifact::path(&build, &h);
            std::fs::write(&p, bytes).unwrap();
            h
        };
        let art_old = write_art(b"artifact-v1");
        let art_repacked = write_art(b"artifact-repacked-v2");
        let src = ws.join("Pkg/B.lean");
        std::fs::write(&src, "module\nimport Pkg.A\n").unwrap();
        let extra = ws.join("Pkg/data.txt");
        std::fs::write(&extra, b"hello").unwrap();
        let read = cwd_read(&ws, "Pkg/data.txt");
        let mod_key = [91; 32];
        let exact_old = UserCache::key(&mod_key, &[[1; 32]]);
        let exact_new = UserCache::key(&mod_key, &[[2; 32]]);
        let iface_key = UserCache::interface_key(&mod_key, true, &[7; 32]);
        let digests = crate::build::interface::SelfDigests {
            pub_hash: [11; 32],
            meta_hash: [12; 32],
            all_hash: [13; 32],
            kernel_pub_hash: [14; 32],
        };

        assert!(cache.record_with_interface(
            &mod_key, &exact_old, Some(&iface_key), Some(digests),
            &art_old, "warn\n", std::slice::from_ref(&read), &src, &ws, None, &build, false, false,
        ));
        let hit = cache.lookup_in(&iface_key, &src, &ws, false).expect("interface key hits");
        assert_eq!(hit.artifact, art_old);
        assert_eq!(hit.self_digests, Some(digests));
        assert_eq!(hit.messages, "warn\n");
        assert!(cache.lookup_in(&exact_new, &src, &ws, false).is_none());

        assert!(cache.record_repacked(
            &mod_key, &exact_new, &iface_key, &art_old, &art_repacked, &src, &ws, &build, false,
        ));
        let exact_hit = cache.lookup_in(&exact_new, &src, &ws, false).expect("repacked exact key hits");
        assert_eq!(exact_hit.artifact, art_repacked);
        assert_eq!(exact_hit.self_digests, Some(digests));
        assert_eq!(exact_hit.messages, "warn\n");
        assert_eq!(exact_hit.reads, vec![ws.join("Pkg/data.txt")]);
        let iface_hit = cache.lookup_in(&iface_key, &src, &ws, false).expect("refreshed interface key hits");
        assert_eq!(iface_hit.artifact, art_repacked);

        // Mutating the observed read invalidates the repacked exact entry as well.
        std::fs::write(&extra, b"changed").unwrap();
        assert!(cache.lookup_in(&exact_new, &src, &ws, false).is_none());

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Cross-worktree content-verified stand-in reuse shares an `Origin::StandIn` artifact across distinct checkouts
    /// ONLY when the target checkout supplies Lake-verified local `.olean*`/`.ir*` files with byte-identical contents
    /// and identical path-stripped trace messages, while preserving strict isolation when `.olean`s are absent,
    /// differ in bytes or messages, or `--no-olean` (`leap_only`) is active.
    #[test]
    fn stand_in_content_reuse_verifies_payload_messages_and_seeds_workspace() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-wt-standin-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache {
            store: root.join("artifacts"),
            index: root.join("index"),
            modules: root.join("modules"),
            stamps_dir: Some(root.join("file-stamps")),
            file_stamps: std::sync::RwLock::new(None),
        };
        let build = root.join("build");
        let (ws_a, ws_b, ws_c, ws_empty) = (root.join("ws-a"), root.join("ws-b"), root.join("ws-c"), root.join("ws-empty"));
        for d in [&cache.store, &cache.index, &cache.modules, &build, &ws_a, &ws_b, &ws_c, &ws_empty] {
            std::fs::create_dir_all(d).unwrap();
        }
        let write_stock = |ws: &std::path::Path, olean_bytes: &[u8], ir_bytes: &[u8], log_msg: &str| {
            let base = ws.join("M");
            let olean = base.with_extension("olean");
            let ir_sig = std::path::PathBuf::from(format!("{}.ir.sig", base.display()));
            let ir = base.with_extension("ir");
            let trace = base.with_extension("trace");
            std::fs::write(&olean, olean_bytes).unwrap();
            std::fs::write(&ir_sig, b"sig-bytes").unwrap();
            std::fs::write(&ir, ir_bytes).unwrap();
            let trace_json = serde_json::json!({
                "outputs": {
                    "o": ["0000000000000001.olean"],
                    "rs": "0000000000000002.ir.sig",
                    "r": "0000000000000003.ir"
                },
                "log": [
                    {"level": "warning", "message": format!("{}/M.lean:3:1: {}", ws.display(), log_msg)}
                ]
            });
            std::fs::write(&trace, trace_json.to_string()).unwrap();
            let trace_hash = *blake3::hash(std::fs::read(&trace).unwrap().as_slice()).as_bytes();
            let consumed = vec![
                (trace, trace_hash),
                (olean.clone(), *blake3::hash(olean_bytes).as_bytes()),
                (ir_sig, *blake3::hash(b"sig-bytes").as_bytes()),
                (ir, *blake3::hash(ir_bytes).as_bytes()),
            ];
            (olean, consumed)
        };
        let src_a = ws_a.join("M.lean");
        let src_b = ws_b.join("M.lean");
        let src_c = ws_c.join("M.lean");
        let src_empty = ws_empty.join("M.lean");
        for s in [&src_a, &src_b, &src_c, &src_empty] {
            std::fs::write(s, "def m := 1
").unwrap();
        }
        let (_olean_a, consumed_a) = write_stock(&ws_a, b"stock-olean-v1", b"stock-ir-v1", "unused variable `x`");
        let (olean_b, _consumed_b) = write_stock(&ws_b, b"stock-olean-v1", b"stock-ir-v1", "unused variable `x`");
        let (olean_c, _consumed_c) = write_stock(&ws_c, b"stock-olean-v1", b"stock-ir-v1", "different warning");

        let mk_art = |origin: Origin, body: &[u8]| {
            let hdr = Header { module: "M".into(), origin, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let standin_art = mk_art(Origin::StandIn, b"standin-payload");
        let repacked_art = mk_art(Origin::StandIn, b"standin-repacked");
        let mod_key = [101; 32];
        let exact_key = [102; 32];
        let exact_new = [103; 32];
        let iface_key = [104; 32];
        let digests = crate::build::interface::SelfDigests {
            pub_hash: [1; 32], meta_hash: [2; 32], all_hash: [3; 32], kernel_pub_hash: [4; 32],
        };
        assert!(cache.record_stand_in_with_interface(
            &mod_key, &exact_key, Some(&iface_key), Some(digests),
            &standin_art, "3:1: warning: unused variable `x`
", &src_a, &ws_a, &consumed_a, &build,
        ));

        // 1. Plain workspace lookup in ws_b still misses before content verification.
        assert!(cache.lookup_in(&exact_key, &src_b, &ws_b, false).is_none());

        // 2. Empty checkout (no .olean) fails `local_stock_payload`.
        let canon_empty = super::canonical_path(&ws_empty);
        assert!(cache.local_stock_payload(&ws_empty.join("M.olean"), &canon_empty).is_none());

        // 3. Different messages in ws_c miss even with byte-identical .olean and .ir.
        let canon_c = super::canonical_path(&ws_c);
        let norm_c = super::normalize_source(&src_c);
        let real_c = super::canonical_path(&norm_c);
        let payload_c = cache.local_stock_payload(&olean_c, &canon_c).expect("ws_c local stock payload");
        assert!(cache.lookup_stand_in_by_content(&mod_key, &exact_key, None, &payload_c, &norm_c, &real_c, &canon_c, false).is_none());

        // 4. Matching bytes and stripped messages in ws_b HIT despite ws_b having a different .trace path!
        let canon_b = super::canonical_path(&ws_b);
        let norm_b = super::normalize_source(&src_b);
        let real_b = super::canonical_path(&norm_b);
        let payload_b = cache.local_stock_payload(&olean_b, &canon_b).expect("ws_b local stock payload");
        // `--no-olean` (`leap_only = true`) must STILL miss.
        assert!(cache.lookup_stand_in_by_content(&mod_key, &exact_key, Some(&iface_key), &payload_b, &norm_b, &real_b, &canon_b, true).is_none());
        let hit_b = cache.lookup_stand_in_by_content(&mod_key, &exact_key, Some(&iface_key), &payload_b, &norm_b, &real_b, &canon_b, false)
            .expect("content-verified stand-in hit in ws_b");
        assert_eq!(hit_b.artifact, standin_art);
        assert_eq!(hit_b.messages, "3:1: warning: unused variable `x`
");
        assert_eq!(hit_b.self_digests, Some(digests));
        assert!(hit_b.path_dependent);
        assert!(hit_b.stock_files.iter().all(|p| p.starts_with(&canon_b)), "stock_files must point to ws_b");

        // 5. Seeding lets subsequent plain `lookup_in` in ws_b hit directly (both exact and iface keys).
        assert_eq!(cache.lookup_in(&exact_key, &src_b, &ws_b, false).expect("seeded exact hit").artifact, standin_art);
        assert_eq!(cache.lookup_in(&iface_key, &src_b, &ws_b, false).expect("seeded iface hit").artifact, standin_art);

        // 6. Repacking in ws_a also refreshes the content-addressed key for ws_b's matching stock files.
        assert!(cache.record_repacked(&mod_key, &exact_new, &iface_key, &standin_art, &repacked_art, &src_a, &ws_a, &build, false));
        let repacked_hit = cache.lookup_stand_in_by_content(&mod_key, &exact_new, Some(&iface_key), &payload_b, &norm_b, &real_b, &canon_b, false)
            .expect("repacked stand-in hits by content in ws_b");
        assert_eq!(repacked_hit.artifact, repacked_art);

        // 7. Modifying ws_b's .olean invalidates BOTH ws_b's seeded workspace key and content lookup without affecting ws_a.
        std::fs::write(&olean_b, b"stock-olean-v2-modified").unwrap();
        assert!(cache.lookup_in(&exact_key, &src_b, &ws_b, false).is_none());
        let payload_b2 = cache.local_stock_payload(&olean_b, &canon_b).expect("modified ws_b payload");
        assert!(cache.lookup_stand_in_by_content(&mod_key, &exact_key, None, &payload_b2, &norm_b, &real_b, &canon_b, false).is_none());
        assert_eq!(cache.lookup_in(&exact_key, &src_a, &ws_a, false).expect("ws_a stays intact").artifact, standin_art);

        std::fs::remove_dir_all(&root).unwrap();
    }

    /// Source-derived reads inside a package tree (including sibling/path dependencies outside the workspace root,
    /// like Mathlib's `headerLinter` reading `Mathlib.lean` and `scripts/forbiddenDirs.json`) are stored portably as
    /// `parent_rel`, hardcoded literals in source stay isolated, and out-of-tree fixed reads (like toolchain `cadical`)
    /// are stored as `external_abs` (reusable across worktrees on the same machine, omitted from release packs).
    #[test]
    fn source_derived_package_reads_and_external_abs_reuse_across_worktrees() {
        use crate::artifact::{Header, Origin, Section};
        let root = std::env::temp_dir().join(format!("leap-user-cache-derived-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules"), stamps_dir: Some(root.join("file-stamps")), file_stamps: std::sync::RwLock::new(None) };
        let build = root.join("build");
        let tool_bin = root.join("toolchain/bin/cadical");
        let (wt1, wt2) = (root.join("wt1"), root.join("wt2"));
        for dir in [
            &cache.store,
            &cache.index,
            &cache.modules,
            &build,
            tool_bin.parent().unwrap(),
            &wt1.join("app"),
            &wt1.join("deps/mathlib/Mathlib/Data"),
            &wt1.join("deps/mathlib/scripts"),
            &wt2.join("app"),
            &wt2.join("deps/mathlib/Mathlib/Data"),
            &wt2.join("deps/mathlib/scripts"),
        ] {
            std::fs::create_dir_all(dir).unwrap();
        }
        std::fs::write(&tool_bin, b"cadical-v1").unwrap();
        for wt in [&wt1, &wt2] {
            std::fs::write(wt.join("deps/mathlib/Mathlib.lean"), "import Mathlib.Data.Foo\n").unwrap();
            std::fs::write(wt.join("deps/mathlib/scripts/forbiddenDirs.json"), "{}\n").unwrap();
            std::fs::write(wt.join("deps/mathlib/Mathlib/Data/Foo.lean"), "def x := 1\n").unwrap();
        }
        let mk_art = |body: &[u8]| {
            let hdr = Header { module: "Mathlib.Data.Foo".into(), origin: Origin::Built, base: [1; 32], direct: Vec::new() };
            crate::artifact::store(&build, &hdr, &[], &[(Section::Constants, body)]).unwrap()
        };
        let art = mk_art(b"mathlib-foo");

        // 1. Package-relative reads from a path-dep outside `ws` (`wt1/deps/mathlib` while `ws = wt1/app`) hit in `wt2`.
        let key_hdr = [80; 32];
        let src1 = wt1.join("deps/mathlib/Mathlib/Data/Foo.lean");
        let src2 = wt2.join("deps/mathlib/Mathlib/Data/Foo.lean");
        assert!(cache.record_with_interface(
            &[81; 32],
            &key_hdr,
            None,
            None,
            &art,
            "",
            &[
                abs_read(wt1.join("deps/mathlib/Mathlib.lean")),
                abs_read(wt1.join("deps/mathlib/scripts/forbiddenDirs.json")),
            ],
            &src1,
            &wt1.join("app"),
            Some("Mathlib.Data.Foo"),
            &build,
            false,
            true,
        ));
        let hit2 = cache.lookup_in(&key_hdr, &src2, &wt2.join("app"), false).expect("portable hit in wt2");
        assert!(!hit2.path_dependent);
        assert!(!hit2.has_external_abs);
        // Editing wt2's `forbiddenDirs.json` invalidates wt2's hit.
        std::fs::write(wt2.join("deps/mathlib/scripts/forbiddenDirs.json"), "{\"a\": []}\n").unwrap();
        assert!(cache.lookup_in(&key_hdr, &src2, &wt2.join("app"), false).is_none());

        // 2. Hardcoded literal path inside source text stays path-dependent even when `source_derived_reads = true`.
        let lit_file = wt1.join("deps/mathlib/scripts/forbiddenDirs.json");
        let src_lit1 = wt1.join("deps/mathlib/Mathlib/Data/Lit.lean");
        let src_lit2 = wt2.join("deps/mathlib/Mathlib/Data/Lit.lean");
        let lit_body = format!("def p := \"{}\"\n", lit_file.display());
        std::fs::write(&src_lit1, &lit_body).unwrap();
        std::fs::write(&src_lit2, &lit_body).unwrap();
        let key_lit = [82; 32];
        assert!(cache.record_with_interface(
            &[83; 32],
            &key_lit,
            None,
            None,
            &art,
            "",
            &[abs_read(lit_file)],
            &src_lit1,
            &wt1.join("app"),
            Some("Mathlib.Data.Lit"),
            &build,
            false,
            true,
        ));
        assert!(cache.lookup_in(&key_lit, &src_lit1, &wt1.join("app"), false).unwrap().path_dependent);
        assert!(cache.lookup_in(&key_lit, &src_lit2, &wt2.join("app"), false).is_none());

        // 3. Out-of-tree fixed binary read (toolchain `cadical`) hits across worktrees with `has_external_abs = true`
        // and invalidates when the binary changes.
        let key_ext = [84; 32];
        assert!(cache.record_with_interface(
            &[85; 32],
            &key_ext,
            None,
            None,
            &art,
            "",
            &[abs_read(tool_bin.clone())],
            &src1,
            &wt1.join("app"),
            Some("Mathlib.Data.Foo"),
            &build,
            false,
            false,
        ));
        let ext_hit = cache.lookup_in(&key_ext, &src2, &wt2.join("app"), false).expect("cross-worktree hit for toolchain binary");
        assert!(!ext_hit.path_dependent);
        assert!(ext_hit.has_external_abs);
        std::fs::write(&tool_bin, b"cadical-v2").unwrap();
        assert!(cache.lookup_in(&key_ext, &src2, &wt2.join("app"), false).is_none());

        let _ = std::fs::remove_dir_all(&root);
    }
}
