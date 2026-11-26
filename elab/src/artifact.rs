//! Module artifacts ([design](../../ideas/module-artifacts.md)): one file per module the build made, the only form in
//! which another process imports it. A header (the module, its origin, its import closure with each import's artifact
//! hash), a directory of sections (kind, offset, length, BLAKE3 of the bytes) and the sections, each at a 64-byte
//! boundary, the Lean entries region at a page boundary so that it maps in place. The artifact's hash is BLAKE3 over
//! the header and the directory, which name every section's hash: it pins every byte of the artifact and, through the
//! manifest, its imports' artifacts. Artifacts are named by their hash in a store directory and replaced only by
//! rename, so a mapped artifact never changes.
use std::{cell::OnceCell, io::{self, Write}, path::{Path, PathBuf}};

const MAGIC: &[u8; 8] = b"leapmod\0";
/// The layout of the container and of every section's encoding.
const VERSION: u32 = 2;
const LEAN: &[u8; 16] = b"4.37.0-rc1\0\0\0\0\0\0";
const ALIGN: usize = 64;
// A 16 KiB offset is mappable on Apple Silicon and the Linux workers.
const PAGE: usize = 16384;

pub type Hash = [u8; 32];

/// The toolchain identity every kernel section of the build names: the Lean version the stack implements and the
/// container's format.
pub fn toolchain() -> Hash {
    let mut h = blake3::Hasher::new();
    h.update(b"leap module artifacts");
    h.update(LEAN);
    // The pinned toolchain's platform-specific environment and IR travel in these artifacts.
    h.update(std::env::consts::OS.as_bytes());
    h.update(&[0]);
    h.update(std::env::consts::ARCH.as_bytes());
    h.update(&VERSION.to_le_bytes());
    // The fingerprint of the sources that define the sections' formats (build.rs).
    h.update(env!("LEAP_ARTIFACT_FORMAT").as_bytes());
    *h.finalize().as_bytes()
}

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u32)]
pub enum Section {
    /// The module's constants with their recursion data (`build::write::Writer::checkpoint`).
    Constants = 1,
    /// The elaboration-data records, one JSON object per line (`record::Record`).
    Records = 2,
    /// The compacted region of Lean objects the meta layer exports: extension entries without records, and IR.
    Entries = 3,
    /// The module's parser entries, visibility, auxiliary renaming and recursion metadata.
    Module = 4,
    /// The kernel's section: the module's committed declarations, which leap-kernel writes and reads.
    Kernel = 5,
}

const SECTIONS: [Section; 5] = [Section::Constants, Section::Records, Section::Entries, Section::Module, Section::Kernel];

impl Section {
    fn of(code: u32) -> Option<Section> {
        SECTIONS.into_iter().find(|&s| s as u32 == code)
    }
    fn align(self) -> usize {
        if self == Section::Entries { PAGE } else { ALIGN }
    }
}

/// How the module's content came to be.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[repr(u8)]
pub enum Origin {
    /// Elaborated from source and checked by the kernel.
    Built = 0,
    /// Stock's declarations, records and extension entries, standing in for a module the stack failed to build; the
    /// kernel checked the declarations.
    StandIn = 1,
    /// Stock's declarations of a dependency the build does not make, which the kernel took as trusted.
    Bootstrap = 2,
}

/// An import in a module's closure.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Import {
    pub module: String,
    pub hash: Hash,
    /// The import's artifact is a stand-in's ([`Origin::StandIn`]).
    pub stand_in: bool,
}

/// One source import, in declaration order, with its visibility and phase.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct DirectImport {
    pub module: String,
    pub public: bool,
    pub all: bool,
    pub meta: bool,
}

/// What an artifact says about its module, before the sections.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Header {
    pub module: String,
    pub origin: Origin,
    /// The identity of the environment of modules the build did not make, which every module of the build imports.
    pub base: Hash,
    pub direct: Vec<DirectImport>,
    /// The module's import closure among the build's modules, in canonical order: Kahn's topological order of the
    /// import graph, ties broken by module name.
    pub manifest: Vec<Import>,
}

#[derive(Debug)]
struct Entry {
    section: Section,
    offset: usize,
    len: usize,
    hash: Hash,
    verified: OnceCell<()>,
}

struct W(Vec<u8>);

impl W {
    fn u32(&mut self, x: u32) { self.0.extend_from_slice(&x.to_le_bytes()); }
    fn u64(&mut self, x: u64) { self.0.extend_from_slice(&x.to_le_bytes()); }
    fn bytes(&mut self, b: &[u8]) { self.0.extend_from_slice(b); }
    fn str(&mut self, s: &str) {
        self.u32(u32::try_from(s.len()).expect("a module name below 4 GiB"));
        self.bytes(s.as_bytes());
        self.pad(8);
    }
    fn pad(&mut self, align: usize) {
        let n = self.0.len().next_multiple_of(align);
        self.0.resize(n, 0);
    }
}

/// The header and directory. Payloads can be written from their producer buffers.
fn directory(header: &Header, sections: &[(Section, &[u8])]) -> (Vec<u8>, Vec<Entry>) {
    let mut w = W(Vec::new());
    w.bytes(MAGIC);
    w.u32(VERSION);
    w.u32(0); // the header length, below
    w.bytes(LEAN);
    w.bytes(&[header.origin as u8, 0, 0, 0, 0, 0, 0, 0]);
    w.bytes(&header.base);
    w.str(&header.module);
    w.u32(u32::try_from(header.direct.len()).expect("direct import count"));
    for i in &header.direct {
        w.u32(u32::from(i.public) | u32::from(i.all) << 1 | u32::from(i.meta) << 2);
        w.str(&i.module);
    }
    w.u32(u32::try_from(header.manifest.len()).expect("import closure length"));
    for i in &header.manifest {
        w.bytes(&i.hash);
        w.u32(u32::from(i.stand_in));
        w.str(&i.module);
    }
    w.u32(sections.len() as u32);
    w.u32(0);
    let directory = w.0.len();
    let header_len = directory + sections.len() * 56;
    let mut offset = header_len;
    let mut entries = Vec::with_capacity(sections.len());
    for &(section, bytes) in sections {
        assert!(entries.iter().all(|e: &Entry| e.section != section), "section {section:?} twice");
        offset = offset.next_multiple_of(section.align());
        entries.push(Entry { section, offset, len: bytes.len(), hash: *blake3::hash(bytes).as_bytes(), verified: OnceCell::new() });
        offset += bytes.len();
    }
    for e in &entries {
        w.u32(e.section as u32);
        w.u32(0);
        w.u64(e.offset as u64);
        w.u64(e.len as u64);
        w.bytes(&e.hash);
    }
    assert_eq!(w.0.len(), header_len);
    w.0[12..16].copy_from_slice(&u32::try_from(header_len).expect("module header below 4 GiB").to_le_bytes());
    (w.0, entries)
}

fn write_image(out: &mut impl Write, header: &[u8], entries: &[Entry], sections: &[(Section, &[u8])]) -> io::Result<()> {
    out.write_all(header)?;
    let mut end = header.len();
    for (entry, (_, bytes)) in entries.iter().zip(sections) {
        out.write_all(&[0; PAGE][..entry.offset - end])?;
        out.write_all(bytes)?;
        end = entry.offset + entry.len;
    }
    out.flush()
}

/// The path of the artifact with hash `hash` in the store `dir`.
pub fn path(dir: &Path, hash: &Hash) -> PathBuf {
    dir.join(format!("{}.leap", hex(hash)))
}

pub fn hex(hash: &Hash) -> String {
    blake3::Hash::from_bytes(*hash).to_hex().to_string()
}

pub fn of_hex(s: &str) -> Result<Hash, String> {
    blake3::Hash::from_hex(s).map(|h| *h.as_bytes()).map_err(|e| format!("artifact hash {s}: {e}"))
}

/// Store the artifact of `header` with `sections` in `dir` under its hash, which it returns. An artifact of that hash
/// already there has these bytes and stays.
pub fn store(dir: &Path, header: &Header, sections: &[(Section, &[u8])]) -> std::io::Result<Hash> {
    let (header, entries) = directory(header, sections);
    let hash = *blake3::hash(&header).as_bytes();
    let path = path(dir, &hash);
    if path.try_exists()? { return Ok(hash); }
    std::fs::create_dir_all(dir)?;
    static NEXT: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let (temp, file) = loop {
        let i = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
        let temp = dir.join(format!(".module-{}-{i}", std::process::id()));
        match std::fs::File::create_new(&temp) {
            Ok(file) => break (temp, file),
            Err(e) if e.kind() == io::ErrorKind::AlreadyExists => continue,
            Err(e) => return Err(e),
        }
    };
    let result = write_image(&mut io::BufWriter::new(file), &header, &entries, sections)
        .and_then(|()| std::fs::rename(&temp, path));
    if let Err(e) = result {
        let _ = std::fs::remove_file(&temp);
        return Err(e);
    }
    Ok(hash)
}

/// A mapped artifact.
pub struct Artifact {
    pub path: PathBuf,
    pub file: std::fs::File,
    map: memmap2::Mmap,
    pub hash: Hash,
    pub header: Header,
    entries: Vec<Entry>,
}

struct R<'a> {
    b: &'a [u8],
    at: usize,
}

impl<'a> R<'a> {
    fn take(&mut self, n: usize) -> Result<&'a [u8], String> {
        let end = self.at.checked_add(n).filter(|&e| e <= self.b.len()).ok_or("artifact header truncated")?;
        let s = &self.b[self.at..end];
        self.at = end;
        Ok(s)
    }
    fn u32(&mut self) -> Result<u32, String> { Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap())) }
    fn u64(&mut self) -> Result<u64, String> { Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap())) }
    fn hash(&mut self) -> Result<Hash, String> { Ok(self.take(32)?.try_into().unwrap()) }
    fn str(&mut self) -> Result<String, String> {
        let n = self.u32()? as usize;
        let s = std::str::from_utf8(self.take(n)?).map_err(|e| format!("artifact name: {e}"))?.to_string();
        self.take(self.at.next_multiple_of(8) - self.at)?;
        Ok(s)
    }
}

impl Artifact {
    /// Map the artifact with hash `hash` in the store `dir`.
    pub fn open(dir: &Path, hash: &Hash) -> Result<Artifact, String> {
        let path = path(dir, hash);
        let a = Self::map(&path)?;
        if a.hash != *hash {
            return Err(format!("{}: its header hashes to {}", path.display(), hex(&a.hash)));
        }
        Ok(a)
    }

    /// Map the artifact at `path`, checking its header and that every section lies in the file.
    pub fn map(path: &Path) -> Result<Artifact, String> {
        let fail = |e: String| format!("{}: {e}", path.display());
        let file = std::fs::File::open(path).map_err(|e| fail(e.to_string()))?;
        // SAFETY: artifacts are replaced only by rename, never written in place.
        let map = unsafe { memmap2::Mmap::map(&file) }.map_err(|e| fail(e.to_string()))?;
        let (header, entries, header_len) = Self::read_header(&map).map_err(fail)?;
        let hash = *blake3::hash(&map[..header_len]).as_bytes();
        Ok(Artifact { path: path.to_path_buf(), file, map, hash, header, entries })
    }

    fn read_header(b: &[u8]) -> Result<(Header, Vec<Entry>, usize), String> {
        let mut r = R { b, at: 0 };
        if r.take(8)? != MAGIC { return Err("not a module artifact".into()); }
        let version = r.u32()?;
        if version != VERSION { return Err(format!("artifact format {version}, not {VERSION}")); }
        let header_len = r.u32()? as usize;
        r.b = b.get(..header_len).ok_or("artifact header length exceeds file")?;
        if r.take(LEAN.len())? != LEAN { return Err("an artifact of another Lean version".into()); }
        let origin = match r.take(8)?[0] {
            0 => Origin::Built,
            1 => Origin::StandIn,
            2 => Origin::Bootstrap,
            o => return Err(format!("artifact origin {o}")),
        };
        let base = r.hash()?;
        let module = r.str()?;
        let mut direct = Vec::new();
        for _ in 0..r.u32()? {
            let flags = r.u32()?;
            if flags > 7 { return Err(format!("direct import flags {flags}")); }
            direct.push(DirectImport { module: r.str()?, public: flags & 1 != 0, all: flags & 2 != 0, meta: flags & 4 != 0 });
        }
        let n = r.u32()?;
        let mut manifest = Vec::new();
        for _ in 0..n {
            let hash = r.hash()?;
            let flags = r.u32()?;
            if flags > 1 { return Err(format!("import flags {flags}")); }
            manifest.push(Import { module: r.str()?, hash, stand_in: flags != 0 });
        }
        let n = r.u32()?;
        r.u32()?;
        let mut entries: Vec<Entry> = Vec::new();
        let mut end = header_len;
        for _ in 0..n {
            let code = r.u32()?;
            let section = Section::of(code).ok_or_else(|| format!("section kind {code}"))?;
            r.u32()?;
            let offset = usize::try_from(r.u64()?).map_err(|_| "section offset overflow")?;
            let len = usize::try_from(r.u64()?).map_err(|_| "section length overflow")?;
            let hash = r.hash()?;
            if Some(offset) != end.checked_next_multiple_of(section.align()) || offset.checked_add(len).is_none_or(|end| end > b.len()) {
                return Err(format!("section {section:?} at {offset}+{len} outside the file"));
            }
            if entries.iter().any(|e| e.section == section) { return Err(format!("section {section:?} twice")); }
            end = offset + len;
            entries.push(Entry { section, offset, len, hash, verified: OnceCell::new() });
        }
        if r.at != header_len { return Err(format!("header of {} bytes, not {header_len}", r.at)); }
        if end != b.len() { return Err("trailing module artifact bytes".into()); }
        Ok((Header { module, origin, base, direct, manifest }, entries, header_len))
    }

    fn entry(&self, section: Section) -> Result<&Entry, String> {
        let entry = self.entries.iter().find(|e| e.section == section)
            .ok_or_else(|| format!("{}: no {section:?} section", self.path.display()))?;
        if entry.verified.get().is_none() {
            let digest = blake3::hash(&self.map[entry.offset..entry.offset + entry.len]);
            if digest.as_bytes() != &entry.hash {
                return Err(format!("{}: {section:?} content hash mismatch", self.path.display()));
            }
            let _ = entry.verified.set(());
        }
        Ok(entry)
    }

    /// The bytes of `section`.
    pub fn section(&self, section: Section) -> Result<&[u8], String> {
        let e = self.entry(section)?;
        Ok(&self.map[e.offset..e.offset + e.len])
    }

    /// Where `section` lies in the file, and its hash.
    pub fn place(&self, section: Section) -> Result<(usize, usize, Hash), String> {
        let e = self.entry(section)?;
        Ok((e.offset, e.len, e.hash))
    }
}

/// The canonical order of the modules `closure` (indices into `imports`, whose entries are a module's imports):
/// Kahn's topological order, the ready module first by `name`.
pub fn canonical_order(closure: &[usize], imports: &dyn Fn(usize) -> Vec<usize>, name: &dyn Fn(usize) -> String) -> Vec<usize> {
    let set: rustc_hash::FxHashSet<usize> = closure.iter().copied().collect();
    let mut pending: rustc_hash::FxHashMap<usize, usize> = rustc_hash::FxHashMap::default();
    let mut importers: rustc_hash::FxHashMap<usize, Vec<usize>> = rustc_hash::FxHashMap::default();
    for &k in closure {
        let is: Vec<usize> = imports(k).into_iter().filter(|j| set.contains(j)).collect();
        pending.insert(k, is.len());
        for j in is { importers.entry(j).or_default().push(k); }
    }
    let mut ready: std::collections::BTreeSet<(String, usize)> =
        closure.iter().filter(|k| pending[k] == 0).map(|&k| (name(k), k)).collect();
    let mut order = Vec::with_capacity(closure.len());
    while let Some((_, k)) = ready.pop_first() {
        order.push(k);
        for &d in importers.get(&k).into_iter().flatten() {
            let p = pending.get_mut(&d).expect("an importer in the closure");
            *p -= 1;
            if *p == 0 { ready.insert((name(d), d)); }
        }
    }
    assert_eq!(order.len(), closure.len(), "an import cycle");
    order
}

#[cfg(test)]
mod tests {
    use super::*;

    fn encode(header: &Header, sections: &[(Section, &[u8])]) -> (Vec<u8>, Hash) {
        let (header, entries) = directory(header, sections);
        let mut bytes = Vec::new();
        write_image(&mut bytes, &header, &entries, sections).unwrap();
        (bytes, *blake3::hash(&header).as_bytes())
    }

    fn header() -> Header {
        Header { module: "A.B".into(), origin: Origin::Built, base: [7; 32],
            // One module imported twice, as `public import A` and `import all A`: both occurrences stay, in order.
            direct: vec![DirectImport { module: "A".into(), public: true, all: false, meta: false },
                DirectImport { module: "A".into(), public: false, all: true, meta: true }],
            manifest: vec![Import { module: "A".into(), hash: [1; 32], stand_in: false },
                Import { module: "Z.Y".into(), hash: [2; 32], stand_in: true }] }
    }

    #[test]
    fn an_artifact_maps_back_to_its_header_and_sections() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-test-{}", std::process::id()));
        let region = vec![3u8; 5000];
        let sections: [(Section, &[u8]); 3] = [(Section::Constants, b"consts"), (Section::Entries, &region), (Section::Records, b"")];
        let hash = store(&dir, &header(), &sections).unwrap();
        assert_eq!(store(&dir, &header(), &sections).unwrap(), hash);
        let a = Artifact::open(&dir, &hash).unwrap();
        assert_eq!(a.header, header());
        assert_eq!(a.section(Section::Constants).unwrap(), b"consts");
        assert_eq!(a.section(Section::Entries).unwrap(), &region[..]);
        assert_eq!(a.section(Section::Records).unwrap(), b"");
        assert_eq!(a.place(Section::Entries).unwrap().0 % PAGE, 0);
        assert!(a.section(Section::Module).is_err());
        std::fs::remove_dir_all(&dir).unwrap();
    }

    #[test]
    fn the_hash_covers_every_section_and_import() {
        let (_, h) = encode(&header(), &[(Section::Constants, b"x")]);
        let (_, other_section) = encode(&header(), &[(Section::Constants, b"y")]);
        let mut h2 = header();
        h2.manifest[1].hash = [3; 32];
        let (_, other_import) = encode(&h2, &[(Section::Constants, b"x")]);
        assert_ne!(h, other_section);
        assert_ne!(h, other_import);
    }

    #[test]
    fn truncated_or_foreign_files_are_refused() {
        let (bytes, _) = encode(&header(), &[(Section::Constants, b"consts")]);
        for cut in [0, 7, 20, bytes.len() - 1] {
            assert!(Artifact::read_header(&bytes[..cut]).is_err(), "cut at {cut}");
        }
        let mut other = bytes.clone();
        other[8] = 9;
        assert!(Artifact::read_header(&other).is_err());
    }

    #[test]
    fn a_section_whose_bytes_do_not_match_its_digest_is_refused() {
        let dir = std::env::temp_dir().join(format!("leap-artifact-corrupt-{}", std::process::id()));
        let sections: [(Section, &[u8]); 1] = [(Section::Entries, b"entries")];
        let hash = store(&dir, &header(), &sections).unwrap();
        let path = path(&dir, &hash);
        let mut bytes = std::fs::read(&path).unwrap();
        *bytes.last_mut().unwrap() ^= 1;
        std::fs::write(&path, bytes).unwrap();
        let artifact = Artifact::open(&dir, &hash).unwrap();
        assert!(artifact.place(Section::Entries).is_err());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn canonical_order_is_topological_with_ties_by_name() {
        let names = ["M", "B", "A", "C"];
        let imports = |k: usize| match k { 0 => vec![1, 2, 3], 3 => vec![1], _ => vec![] };
        let order = canonical_order(&[0, 1, 2, 3], &imports, &|k| names[k].to_string());
        assert_eq!(order, [2, 1, 3, 0]);
    }
}
