//! The linked function directory of an immutable import closure. Names and declarations are
//! image-relative addresses. Only a name collision, a function call or a registered override
//! needs the underlying Lean objects on a warm load.
#![allow(unsafe_code)]
use crate::images::Images;
use crate::interp::{Fun, Functions, Host, Kind, Rt};
use crate::ir::Head;
use crate::obj::*;
use crate::region::{Error, Region};
use rustc_hash::{FxBuildHasher, FxHashMap, FxHashSet};
use serde::{Deserialize, Serialize};
use std::hash::BuildHasher;
use std::io::{self, Write};
use std::path::PathBuf;

#[derive(Clone, Default, Serialize, Deserialize)]
pub(crate) struct FunctionIndex {
    slots: Vec<u32>,
    id_mask: u32,
}

impl FunctionIndex {
    pub(crate) fn new_prefix<H: Host>(fns: &Functions<H>, count: usize) -> Self {
        let hashes: Vec<u64> = fns.iter().take(count).map(|fun| FxBuildHasher.hash_one(crate::name::hash(fun.name()))).collect();
        Self::from_hashes(&hashes)
    }

    pub(crate) fn from_hashes(hashes: &[u64]) -> Self {
        let count = hashes.len();
        let len = u32::try_from(count).expect("IR function count");
        let id_mask = u32::MAX >> len.leading_zeros().min(31);
        let capacity = (count + count / 2 + 1).next_power_of_two();
        let mut slots = vec![0; capacity];
        for (id, &hash) in hashes.iter().enumerate() {
            let mut i = hash as usize & (capacity - 1);
            while slots[i] != 0 { i = (i + 1) & (capacity - 1); }
            slots[i] = (id as u32 + 1) | ((hash >> 32) as u32 & !id_mask);
        }
        Self { slots, id_mask }
    }

    pub(crate) fn is_empty(&self) -> bool { self.slots.is_empty() }

    #[inline]
    pub(crate) fn find<H: Host>(&self, name: Ref<'_, crate::views::Name>, fns: &Functions<H>) -> Option<u32> {
        let hash = FxBuildHasher.hash_one(crate::name::hash(name));
        self.find_hashed(hash, fns, |candidate| crate::name::eq(name, candidate))
    }

    #[inline]
    pub(crate) fn find_hashed<H: Host>(&self, hash: u64, fns: &Functions<H>, mut matches: impl FnMut(Ref<'_, crate::views::Name>) -> bool) -> Option<u32> {
        if self.slots.is_empty() { return None; }
        let mask = self.slots.len() - 1;
        let mut i = hash as usize & mask;
        let fingerprint = (hash >> 32) as u32 & !self.id_mask;
        loop {
            let word = self.slots[i];
            if word == 0 { return None; }
            if word & !self.id_mask == fingerprint {
                let id = (word & self.id_mask) - 1;
                if matches(fns.imported_name(id as usize)) { return Some(id); }
            }
            i = (i + 1) & mask;
        }
    }
}

#[derive(Serialize, Deserialize)]
struct Location {
    region: u32,
    offset: u64,
}

struct Regions {
    ordered: Vec<Region>,
    by_address: Vec<usize>,
}

impl Regions {
    fn new(images: &Images) -> Self {
        let ordered: Vec<_> = images.modules().iter().flat_map(|m| [m.ir_sig.unwrap_or(m.ir), m.ir]).collect();
        let mut by_address: Vec<_> = (0..ordered.len()).collect();
        by_address.sort_unstable_by_key(|&i| ordered[i].begin);
        Self { ordered, by_address }
    }

    /// The location of the object at `address`, or of the scalar it is.
    fn locate(&self, address: usize) -> Option<Location> {
        if address & 1 == 1 { return Some(Location { region: u32::MAX, offset: address as u64 }); }
        let end = self.by_address.partition_point(|&i| self.ordered[i].begin <= address);
        let region = *self.by_address.get(end.checked_sub(1)?)?;
        let r = self.ordered[region];
        let offset = address - r.begin;
        (offset < r.size).then_some(Location { region: region.try_into().ok()?, offset: offset as u64 })
    }

    fn resolve(&self, loc: &Location) -> Option<Ref<'static>> {
        if loc.region == u32::MAX { return (loc.offset == 1).then_some(Ref::scalar(0)); }
        let r = self.ordered.get(loc.region as usize)?;
        let offset = usize::try_from(loc.offset).ok()?;
        // A declaration or a name follows the image header and has at least one object field.
        r.object_at(offset, 16)
    }
}

#[derive(Serialize, Deserialize)]
enum Binding { Ir, Missing, Registered, Alias(u32), Expand(u32) }

/// A function: its name, its declaration, how it is bound, its cached name hash, and where its packed signature
/// ([`DeclHead::pack`]) begins in the directory's signatures file.
#[derive(Serialize, Deserialize)]
struct Row { name: Location, declaration: Location, binding: Binding, signature: u32, name_hash: u64 }

#[derive(Serialize, Deserialize)]
struct Directory {
    /// Per-module `m.ir.fingerprint` in module order, for prefix reuse when a superset dependency set extends
    /// an earlier startup cache.
    modules: Vec<[u8; 32]>,
    /// Hash of the runtime's host/primitive registrations and `first` flags.
    registrations_hash: [u8; 32],
    rows: Vec<Row>,
    /// The signatures file beside the directory, named by its content hash, and its length.
    signatures: ([u8; 32], u64),
    names: FunctionIndex,
    inits: FxHashMap<u32, u32>,
    init_order: Vec<u32>,
    init_origins: Vec<(usize, bool)>,
    reduced: FxHashMap<u32, u32>,
    exported: FxHashMap<u32, u32>,
    /// `@[export sym]` mappings `(symbol, fn_id)` from `0..modules.len()`, reused when extending a prefix.
    exports: Vec<(String, u32)>,
}

pub(super) struct PrefixRestore {
    pub(super) modules: usize,
    pub(super) fns: usize,
    pub(super) name_hashes: Vec<u64>,
    pub(super) exports: Vec<(String, u32)>,
    pub(super) signatures: &'static [u8],
    pub(super) row_sig_offsets: Vec<u32>,
}

pub(super) struct Cache {
    path: PathBuf,
    pub(super) key: blake3::Hash,
    registrations_hash: [u8; 32],
    no_first_order: bool,
}

impl Cache {
    pub(super) fn new<H: Host>(rt: &Rt<H>, images: &Images, first: &[bool]) -> Option<Self> {
        if !rt.fns.is_empty() { return None; }
        let (path, identity) = images.registration_cache.as_ref()?;
        let marked: Vec<u8> = (0..images.modules().len()).map(|i| first.get(i).copied().unwrap_or(false) as u8).collect();
        let no_first_order = marked.iter().all(|&b| b == 0);
        let mut rh = blake3::Hasher::new();
        rh.update(&[u8::from(no_first_order)]);
        for r in rt.registrations() {
            rh.update(&(r.len() as u64).to_le_bytes());
            rh.update(r.as_bytes());
        }
        let registrations_hash = *rh.finalize().as_bytes();
        let mut h = blake3::Hasher::new();
        h.update(identity.as_bytes());
        // The images whose IR registers first decide which declaration a shared name's function is.
        h.update(&marked);
        h.update(&registrations_hash);
        Some(Self { path: path.clone(), key: h.finalize(), registrations_hash, no_first_order })
    }

    pub(super) fn restore<H: Host>(&self, rt: &mut Rt<H>, im: &Images) -> Result<bool, Error> {
        let data = match std::fs::read(&self.path) {
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(false),
            other => other?,
        };
        let Some((header, payload)) = data.split_at_checked(64) else { return Ok(false) };
        if &header[..32] != self.key.as_bytes() || &header[32..] != blake3::hash(payload).as_bytes() {
            return Ok(false);
        }
        let Ok(dir) = bincode::deserialize::<Directory>(payload) else { return Ok(false) };
        Ok(Self::apply_directory(rt, im, dir, &self.path)?.is_some())
    }

    /// Search `im.startup_search_dirs` for the longest matching prefix cache (`0..p`) so extending a dependency
    /// set (e.g. toolchain -> toolchain + deps) touches zero IR pages of modules `0..p`.
    pub(super) fn restore_prefix<H: Host>(&self, rt: &mut Rt<H>, im: &Images) -> Result<Option<PrefixRestore>, Error> {
        if !self.no_first_order || im.startup_search_dirs.is_empty() {
            return Ok(None);
        }
        let fps: Vec<[u8; 32]> = im.modules().iter().map(|m| m.ir.fingerprint).collect();
        let mut best: Option<(usize, PathBuf, Directory)> = None;
        let try_candidate = |cand: PathBuf, expected_key: Option<blake3::Hash>, best: &mut Option<(usize, PathBuf, Directory)>| {
            let Ok(data) = std::fs::read(&cand) else { return false };
            let Some((header, payload)) = data.split_at_checked(64) else { return false };
            if let Some(k) = expected_key && &header[..32] != k.as_bytes() { return false; }
            if &header[32..] != blake3::hash(payload).as_bytes() { return false; }
            let Ok(dir) = bincode::deserialize::<Directory>(payload) else { return false };
            let p = dir.modules.len();
            if p == 0 || p > fps.len() || dir.registrations_hash != self.registrations_hash || dir.modules.as_slice() != &fps[..p] {
                return false;
            }
            if best.as_ref().is_none_or(|(bp, _, _)| p > *bp) {
                *best = Some((p, cand, dir));
                return true;
            }
            false
        };
        if !im.startup_prefix_keys.is_empty() {
            // Check direct `<toolchain>/startup/ir-functions.bin` files first, then look up only the exact
            // hex directory names corresponding to prefixes `modules[..p]` (longest first) instead of reading
            // every unrelated entry in `~/.cache/leap/startup`.
            let mut root_dirs: Vec<(&PathBuf, FxHashSet<String>)> = Vec::with_capacity(im.startup_search_dirs.len());
            for root in &im.startup_search_dirs {
                let direct = root.join("ir-functions.bin");
                if direct.is_file() {
                    try_candidate(direct, None, &mut best);
                }
                let mut names = FxHashSet::default();
                if let Ok(entries) = std::fs::read_dir(root) {
                    for entry in entries.flatten() {
                        if let Ok(name) = entry.file_name().into_string() {
                            names.insert(name);
                        }
                    }
                }
                root_dirs.push((root, names));
            }
            for p in (1..=im.startup_prefix_keys.len().min(fps.len())).rev() {
                if best.as_ref().is_some_and(|(bp, _, _)| *bp >= p) {
                    break;
                }
                let pkey = im.startup_prefix_keys[p - 1];
                let dir_name = crate::native::hex(&pkey.as_bytes()[..16]);
                for (root, names) in &root_dirs {
                    if !names.contains(&dir_name) { continue; }
                    let cand = root.join(&dir_name).join("ir-functions.bin");
                    if cand.is_file() && try_candidate(cand, None, &mut best) {
                        break;
                    }
                }
            }
        } else {
            for root in &im.startup_search_dirs {
                let direct = root.join("ir-functions.bin");
                if direct.is_file() {
                    try_candidate(direct, None, &mut best);
                }
                let Ok(entries) = std::fs::read_dir(root) else { continue };
                for entry in entries.flatten() {
                    let cand = entry.path().join("ir-functions.bin");
                    if cand.is_file() {
                        try_candidate(cand, None, &mut best);
                        if best.as_ref().is_some_and(|(bp, _, _)| *bp == fps.len()) { break; }
                    }
                }
            }
        }
        let Some((_, cand_path, dir)) = best else { return Ok(None) };
        Self::apply_directory(rt, im, dir, &cand_path)
    }

    fn apply_directory<H: Host>(rt: &mut Rt<H>, im: &Images, dir: Directory, dir_path: &std::path::Path) -> Result<Option<PrefixRestore>, Error> {
        let sig_path = signatures_path_beside(dir_path, &dir.signatures.0);
        let Some(signatures) = map_signatures(&sig_path, dir.signatures.1)? else { return Ok(None) };
        let regions = Regions::new(im);
        let n = dir.rows.len();
        let valid = |id: &u32| (*id as usize) < n;
        if !dir.names.slots.len().is_power_of_two() || dir.names.slots.len() <= n
            || !dir.names.slots.contains(&0)
            || dir.init_order.iter().any(|id| !valid(id))
            || dir.inits.iter().chain(&dir.reduced).chain(&dir.exported).any(|(a, b)| !valid(a) || !valid(b))
            || dir.reduced.keys().any(|&full| !matches!(dir.rows[full as usize].binding, Binding::Registered))
            || dir.exports.iter().any(|(_, id)| !valid(id))
            || dir.names.slots.iter().any(|&word| word != 0 && !(1..=n).contains(&((word & dir.names.id_mask) as usize)))
            || dir.rows.iter().any(|r| r.signature as usize >= signatures.len())
        { return Ok(None); }
        // Keep the linked directory private until all its rows have been validated.
        let sig_table = crate::ir::register_packed_signatures(signatures);
        let mut functions = Vec::with_capacity(n);
        let mut name_hashes = Vec::with_capacity(n);
        let mut row_sig_offsets = Vec::with_capacity(n);
        for Row { name, declaration, binding, signature, name_hash } in dir.rows {
            let (Some(name), Some(source)) = (regions.resolve(&name), regions.resolve(&declaration)) else { return Ok(None) };
            if source.is_scalar() { return Ok(None); }
            // Keep `name` and `source` untyped here so installing the directory faults no mapped `.ir` pages;
            // only registered overrides read their own name, and every other entry validates lazily on access.
            let (kind, host) = match binding {
                Binding::Ir => (Kind::Ir, false),
                Binding::Missing => (Kind::Missing, false),
                Binding::Alias(g) if valid(&g) => (Kind::Alias(g), false),
                Binding::Expand(g) if valid(&g) => (Kind::Expand(g), false),
                Binding::Registered => {
                    let typed_name: Ref<'static, crate::views::Name> = name.downcast().expect("IR decl name");
                    let (kind, host) = rt.registered_kind(typed_name);
                    if matches!(kind, Kind::Missing) && source.tag() == 0 {
                        (Kind::Ir, false)
                    } else {
                        (kind, host)
                    }
                },
                Binding::Alias(_) | Binding::Expand(_) => return Ok(None),
            };
            // These immutable mappings outlive the interpreter.
            functions.push(Fun::new_packed(name, Some(Head::from_image_packed(source, sig_table, signature)), kind, host));
            name_hashes.push(name_hash);
            row_sig_offsets.push(signature);
        }
        rt.install_imports(functions);
        rt.imported_names = dir.names;
        rt.inits = dir.inits;
        rt.init_order = dir.init_order;
        rt.init_origins = dir.init_origins;
        rt.reduced_original = dir.reduced;
        rt.exported_original = dir.exported;
        Ok(Some(PrefixRestore {
            modules: dir.modules.len(),
            fns: n,
            name_hashes,
            exports: dir.exports,
            signatures,
            row_sig_offsets,
        }))
    }

    pub(super) fn save<H: Host>(
        &self, rt: &Rt<H>, im: &Images, prefix: Option<&PrefixRestore>, exports: Vec<(String, u32)>,
    ) -> Result<Option<FunctionIndex>, Error> {
        let regions = Regions::new(im);
        let mut packed = Vec::new();
        let prefix_fns = prefix.map_or(0, |p| p.fns);
        if let Some(p) = prefix {
            packed.extend_from_slice(p.signatures);
        }
        let mut all_hashes = Vec::with_capacity(rt.fns.len());
        let mut rows = Vec::with_capacity(rt.fns.len());
        for (id, f) in rt.fns.iter().enumerate() {
            let binding = match f.kind {
                Kind::Ir => Binding::Ir,
                Kind::Prim(..) if rt.is_guarded(f.name()) => Binding::Ir,
                Kind::Prim(..) => Binding::Registered,
                // A C function's address is this process's: the next one finds it again.
                Kind::Missing | Kind::Foreign(_) => Binding::Missing,
                Kind::Alias(g) => Binding::Alias(g), Kind::Expand(g) => Binding::Expand(g),
            };
            let Some(head) = f.head.as_ref() else {
                return Err(Error::Format("imported IR function missing head".into()));
            };
            let (signature, name_hash) = if id < prefix_fns {
                let p = prefix.unwrap();
                (p.row_sig_offsets[id], p.name_hashes[id])
            } else {
                let sig = u32::try_from(packed.len()).expect("packed signatures below 4 GiB");
                head.pack_uncached(&mut packed);
                (sig, FxBuildHasher.hash_one(crate::name::hash(f.name())))
            };
            let (Some(name), Some(declaration)) = (regions.locate(f.name_addr()), regions.locate(head.source_addr())) else {
                return Err(Error::Format("imported IR function outside its compacted images".into()));
            };
            all_hashes.push(name_hash);
            rows.push(Row { name, declaration, binding, signature, name_hash });
        }
        let hash = *blake3::hash(&packed).as_bytes();
        let signatures = signatures_path_beside(&self.path, &hash);
        if !signatures.exists() {
            let tmp = signatures.with_extension(format!("{}.tmp", std::process::id()));
            match std::fs::write(&tmp, &packed).and_then(|()| std::fs::rename(&tmp, &signatures)) {
                // A pruning process may have removed the directory meanwhile: the next process then links again.
                Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
                Err(e) => { let _ = std::fs::remove_file(tmp); return Err(e.into()); }
                Ok(()) => {}
            }
        }
        let modules: Vec<[u8; 32]> = im.modules().iter().map(|m| m.ir.fingerprint).collect();
        let dir = Directory {
            modules,
            registrations_hash: self.registrations_hash,
            rows,
            signatures: (hash, packed.len() as u64),
            names: FunctionIndex::from_hashes(&all_hashes),
            inits: rt.inits.clone(),
            init_order: rt.init_order.clone(),
            init_origins: rt.init_origins.clone(),
            reduced: rt.reduced_original.clone(),
            exported: rt.exported_original.clone(),
            exports,
        };
        let payload = bincode::serialize(&dir).expect("serialize imported IR directory");
        static NEXT: std::sync::atomic::AtomicUsize = std::sync::atomic::AtomicUsize::new(0);
        let sequence = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let tmp = self.path.with_extension(format!("{}.{}.tmp", std::process::id(), sequence));
        let write = || -> io::Result<()> {
            let mut file = std::fs::File::create(&tmp)?;
            file.write_all(self.key.as_bytes())?;
            file.write_all(blake3::hash(&payload).as_bytes())?;
            file.write_all(&payload)?;
            std::fs::rename(&tmp, &self.path)
        };
        match write() {
            // A pruning process may have removed the directory meanwhile: the next process then links the images again.
            Err(e) if e.kind() == io::ErrorKind::NotFound => {}
            Err(e) => {
                let _ = std::fs::remove_file(tmp);
                return Err(e.into());
            }
            Ok(()) => {}
        }
        Ok(Some(dir.names))
    }
}

/// The signatures file of content hash `hash`, beside `dir_path`.
fn signatures_path_beside(dir_path: &std::path::Path, hash: &[u8; 32]) -> PathBuf {
    let name = hash.iter().map(|b| format!("{b:02x}")).collect::<String>();
    dir_path.with_file_name(format!("ir-signatures-{name}.bin"))
}

/// The signatures file at `path`, of `len` bytes, mapped for the process without readahead: a build decodes the
/// signatures of the functions it calls, scattered over the file. `None` when it is missing or of another length.
fn map_signatures(path: &std::path::Path, len: u64) -> Result<Option<&'static [u8]>, Error> {
    use std::os::fd::AsRawFd;
    let file = match std::fs::File::open(path) {
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
        other => other?,
    };
    if file.metadata()?.len() != len || len == 0 { return Ok(None); }
    let size = usize::try_from(len).map_err(|_| Error::Format("signatures file too large".into()))?;
    // SAFETY: the file is named by its content and replaced only by rename; the mapping lives for the process.
    unsafe {
        let at = libc::mmap(std::ptr::null_mut(), size, libc::PROT_READ, libc::MAP_PRIVATE, file.as_raw_fd(), 0);
        if at == libc::MAP_FAILED { return Err(io::Error::last_os_error().into()); }
        if libc::madvise(at, size, libc::MADV_RANDOM) != 0 { return Err(io::Error::last_os_error().into()); }
        Ok(Some(std::slice::from_raw_parts(at as *const u8, size)))
    }
}
