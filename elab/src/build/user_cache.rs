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
use std::path::{Path, PathBuf};

pub(crate) struct UserCache {
    store: PathBuf,
    index: PathBuf,
    modules: PathBuf,
}

/// What the cache has for a module's key.
pub(crate) struct Entry {
    pub(crate) artifact: Hash,
    /// The module's messages, as its build wrote them (`M.messages`).
    pub(crate) messages: String,
    /// The files its elaboration read, which the lookup found unchanged.
    pub(crate) reads: Vec<PathBuf>,
}

impl UserCache {
    pub(crate) fn open() -> UserCache {
        let root = crate::elab::lean_meta::cache_dir();
        let (store, index, modules) = (root.join("artifacts"), root.join("index"), root.join("modules"));
        for dir in [&store, &index, &modules] {
            std::fs::create_dir_all(dir).unwrap_or_else(|e| panic!("{}: {e}", dir.display()));
        }
        UserCache { store, index, modules }
    }

    /// The module key of module `module`, built over the toolchain's set `base` (its identity), with source `source` and
    /// Lake settings `settings`.
    pub(crate) fn module_key(base: &Hash, module: &str, source: &[u8], settings: &str) -> Hash {
        Self::module_key_of(env!("LEAP_BUILD_ID"), base, module, source, settings)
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

    /// Whether the cache has an entry under a key of module key `module`.
    pub(crate) fn has_module(&self, module: &Hash) -> bool {
        self.modules.join(crate::artifact::hex(module)).exists()
    }

    /// The store, where each artifact is the file its hash names.
    pub(crate) fn store(&self) -> &Path {
        &self.store
    }

    /// The entry of `key`, when the store has its artifact and the files the module read are unchanged: those its entry
    /// names relative to the directory of the module's source `source`, as [`UserCache::record`] keeps them, so that an
    /// entry another machine's build made serves a checkout of the same package anywhere.
    pub(crate) fn lookup(&self, key: &Hash, source: &Path) -> Option<Entry> {
        let path = self.index.join(crate::artifact::hex(key));
        let text = match std::fs::read_to_string(&path) {
            Ok(text) => text,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => return None,
            Err(e) => panic!("{}: {e}", path.display()),
        };
        let entry: serde_json::Value = serde_json::from_str(&text).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let artifact = crate::artifact::of_hex(entry["artifact"].as_str().expect("an index entry's artifact"))
            .unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        // An artifact the store no longer has (pruned) leaves the module to build.
        let stored = crate::artifact::path(&self.store, &artifact);
        if !stored.is_file() { return None; }
        let mut reads = Vec::new();
        for read in entry["reads"].as_array().expect("an index entry's reads") {
            let [file, hash] = [0, 1].map(|i| read[i].as_str().expect("a read file and its hash"));
            let file = source.parent().expect("a source's directory").join(file);
            if std::fs::read(&file).map_or(true, |bytes| blake3::hash(&bytes).to_hex().as_str() != hash) { return None; }
            reads.push(file);
        }
        Some(Entry { artifact, messages: entry["messages"].as_str().expect("an index entry's messages").to_owned(), reads })
    }

    /// The store's artifact `artifact` in the build's store `build` as well.
    pub(crate) fn fetch(&self, artifact: &Hash, build: &Path) {
        link(&crate::artifact::path(&self.store, artifact), &crate::artifact::path(build, artifact));
    }

    /// Record the artifact `artifact` of the build's store `build` as `key`'s, a key of module key `module`, with the
    /// module's messages `messages` and the files `reads` its elaboration read, each relative to the directory of the
    /// module's source `source`.
    pub(super) fn record(&self, module: &Hash, key: &Hash, artifact: &Hash, messages: &str, reads: &[PathBuf], source: &Path, build: &Path) {
        link(&crate::artifact::path(build, artifact), &crate::artifact::path(&self.store, artifact));
        let path = self.index.join(crate::artifact::hex(key));
        let staging = path.with_extension(format!("{}.tmp", std::process::id()));
        let dir = source.parent().expect("a source's directory");
        let reads: Vec<[String; 2]> = reads.iter().filter_map(|file| {
            let bytes = std::fs::read(file).ok()?;
            Some([relative(dir, file).display().to_string(), blake3::hash(&bytes).to_hex().to_string()])
        }).collect();
        let entry = serde_json::json!({"artifact": crate::artifact::hex(artifact), "messages": messages, "reads": reads});
        std::fs::write(&staging, entry.to_string()).unwrap_or_else(|e| panic!("{}: {e}", staging.display()));
        std::fs::rename(&staging, &path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
        let mark = self.modules.join(crate::artifact::hex(module));
        std::fs::write(&mark, b"").unwrap_or_else(|e| panic!("{}: {e}", mark.display()));
    }
}

/// Whether the artifact of `entry` is a stand-in of stock's build of the module (converted from its `.olean`).
pub(crate) fn stand_in(cache: &UserCache, entry: &Entry) -> bool {
    let path = crate::artifact::path(cache.store(), &entry.artifact);
    crate::artifact::Artifact::map(&path, &entry.artifact).is_ok_and(|a| a.header.origin == crate::artifact::Origin::StandIn)
}

/// Whether the artifact of `entry` is leap's own build over leap's own builds: not a stand-in of stock's build of the
/// module, and none in its import closure (its manifest's `stand_in` marks).
pub(crate) fn leap_built(cache: &UserCache, entry: &Entry) -> bool {
    let path = crate::artifact::path(cache.store(), &entry.artifact);
    crate::artifact::Artifact::map(&path, &entry.artifact).and_then(|a| {
        let own = a.header.origin != crate::artifact::Origin::StandIn;
        Ok(own && a.manifest()?.iter().all(|i| !i.stand_in))
    }).unwrap_or(false)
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
    use super::UserCache;

    /// A module another binary built is not this binary's: its entry is under the other build's key.
    #[test]
    fn another_binarys_entry_misses() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules") };
        let build = root.join("build");
        for dir in [&cache.store, &cache.index, &cache.modules, &build] { std::fs::create_dir_all(dir).unwrap(); }
        let artifact = *blake3::hash(b"an artifact").as_bytes();
        let file = crate::artifact::path(&build, &artifact);
        std::fs::create_dir_all(file.parent().unwrap()).unwrap();
        std::fs::write(&file, b"an artifact").unwrap();
        let (base, imports) = ([1; 32], [[2; 32]]);
        let other_module = UserCache::module_key_of("another build", &base, "M", b"def x := 1", "[]");
        let other = UserCache::key(&other_module, &imports);
        cache.record(&other_module, &other, &artifact, "", &[], &root.join("M.lean"), &build);
        assert!(cache.lookup(&other, &root.join("M.lean")).is_some());
        assert!(cache.has_module(&other_module));
        let own_module = UserCache::module_key(&base, "M", b"def x := 1", "[]");
        assert_eq!(own_module, UserCache::module_key_of(env!("LEAP_BUILD_ID"), &base, "M", b"def x := 1", "[]"));
        assert!(!cache.has_module(&own_module), "another binary's entry marks this one's module");
        let own = UserCache::key(&own_module, &imports);
        assert!(cache.lookup(&own, &root.join("M.lean")).is_none(), "another binary's entry serves this one");
        std::fs::remove_dir_all(&root).unwrap();
    }

    /// A module's read files are kept relative to its source: the entry serves a checkout of the package elsewhere,
    /// with the files there, and misses when one of them changed.
    #[test]
    fn reads_follow_the_checkout() {
        let root = std::env::temp_dir().join(format!("leap-user-cache-reads-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        let cache = UserCache { store: root.join("artifacts"), index: root.join("index"), modules: root.join("modules") };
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
        cache.record(&[4; 32], &key, &artifact, "", &[root.join("a/pkg/js/widget.js")], &root.join("a/pkg/Src/M.lean"), &build);
        let entry = cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).expect("the entry from the other checkout");
        assert_eq!(entry.reads, [root.join("b/pkg/Src/../js/widget.js")]);
        std::fs::write(root.join("b/pkg/js/widget.js"), "changed").unwrap();
        assert!(cache.lookup(&key, &root.join("b/pkg/Src/M.lean")).is_none(), "a changed read file");
        std::fs::remove_dir_all(&root).unwrap();
    }
}
