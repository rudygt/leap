//! Compacted regions: `.olean` and `.ir` files, which are images of Lean objects at the base address
//! their header names ([the `.olean` format](../../../refs/olean.md)).
//!
//! A file is mapped at its base address when that range is free, so its pointers are valid as they are;
//! otherwise it is mapped elsewhere and every pointer is relocated, as Lean's `region_reader` does. The
//! parts of a module-system module (`.olean`, `.olean.server`, `.olean.private`; `.ir.sig`, `.ir`) are
//! written as one compaction, so later parts point into earlier ones, which are given as dependencies.
use crate::obj::*;
use std::fs::File;
use std::os::unix::io::AsRawFd;
use std::os::unix::fs::{FileExt, MetadataExt};
use std::io::Write;

// v4 stores the data length after the fixed 88-byte header, followed by the root slot.
const HEADER: usize = 96;
const LEAN_VERSION: &[u8] = b"4.37.0-rc1";
const LEAN_GITHASH: &[u8] = b"0b77e12952ad39077d80d8bd6b66d601f225c321";

/// A mapped region; it lives as long as the process.
#[derive(Clone, Copy, Debug)]
pub struct Region {
    /// The address the file asks to be mapped at.
    pub base: usize,
    /// Where it is mapped.
    pub begin: usize,
    pub size: usize,
    pub root: O,
    /// File identity of this image and the images its pointers refer to.
    pub fingerprint: [u8; 32],
}

#[derive(Debug)]
pub enum Error {
    Io(std::io::Error),
    Format(String),
}
impl From<std::io::Error> for Error {
    fn from(e: std::io::Error) -> Self {
        Error::Io(e)
    }
}
impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
        match self {
            Error::Io(e) => write!(f, "{e}"),
            Error::Format(s) => write!(f, "{s}"),
        }
    }
}

/// Map `path`, whose pointers may also point into the regions `deps`.
pub fn read(path: &std::path::Path, deps: &[Region]) -> Result<Region, Error> {
    let f = File::open(path)?;
    let metadata = f.metadata()?;
    let fingerprint = file_fingerprint(&metadata, deps);
    map_file(path, &f, 0, metadata.len() as usize, fingerprint, deps)
}

/// Map the region of `size` bytes at the page-aligned `offset` of `file` (at `path`), whose bytes hash to `content`
/// and point into nothing outside it.
pub fn map_section(path: &std::path::Path, file: &File, offset: usize, size: usize, content: &[u8; 32]) -> Result<Region, Error> {
    let mut hash = blake3::Hasher::new();
    hash.update(content);
    hash.update(&0u64.to_le_bytes());
    map_file(path, file, offset, size, *hash.finalize().as_bytes(), &[])
}

fn map_file(path: &std::path::Path, f: &File, offset: usize, size: usize, fingerprint: [u8; 32], deps: &[Region]) -> Result<Region, Error> {
    if size < HEADER + 8 {
        return Err(Error::Format(format!("{}: too short", path.display())));
    }
    let mut hdr = [0u8; HEADER + 8];
    f.read_exact_at(&mut hdr, offset as u64)?;
    let fail = |message: &str| Error::Format(format!("{}: {message}", path.display()));
    if &hdr[0..5] != b"olean" || hdr[5] != 4 || hdr[6] != 1 {
        return Err(fail("expected a version 4 GMP olean image"));
    }
    if hdr[7..40].split(|b| *b == 0).next() != Some(LEAN_VERSION)
        || &hdr[40..80] != LEAN_GITHASH {
        return Err(fail("not written by the pinned Lean 4.37.0-rc1 build"));
    }
    let data_size = usize::from_le_bytes(hdr[88..96].try_into().unwrap());
    let data_end = HEADER.checked_add(data_size).filter(|end| data_size >= 8 && *end <= size)
        .ok_or_else(|| fail("invalid data section length"))?;
    if size - data_end < 8 { return Err(fail("missing closure trailer")); }
    let mut trailer = [0u8; 8];
    f.read_exact_at(&mut trailer, offset as u64 + data_end as u64)?;
    // Supporting native closures requires resolving library IDs and relocating function pointers.
    // Refuse them even when mmap lands at the requested address; the stock backend can handle them.
    if trailer != [0; 8] {
        return Err(fail("native closure/library relocation is not supported by this port yet"));
    }
    let base = usize::from_le_bytes(hdr[80..88].try_into().unwrap());
    let fd = f.as_raw_fd();
    let prot = libc::PROT_READ | libc::PROT_WRITE;
    let at = offset as libc::off_t;
    #[cfg(target_os = "linux")]
    let flags = libc::MAP_PRIVATE | libc::MAP_FIXED_NOREPLACE;
    #[cfg(target_os = "macos")]
    let flags = libc::MAP_PRIVATE; // The address is a hint and cannot overwrite an existing mapping.
    let mut begin = unsafe { libc::mmap(base as *mut libc::c_void, size, prot, flags, fd, at) };
    if begin == libc::MAP_FAILED || begin as usize != base {
        if begin != libc::MAP_FAILED {
            unsafe { libc::munmap(begin, size) };
        }
        begin = unsafe { libc::mmap(std::ptr::null_mut(), size, prot, libc::MAP_PRIVATE, fd, at) };
        if begin == libc::MAP_FAILED {
            return Err(std::io::Error::last_os_error().into());
        }
    }
    let begin = begin as usize;
    let mut r = Region { base, begin, size, root: std::ptr::null_mut(), fingerprint };
    if begin == base && deps.iter().all(|d| d.begin == d.base) {
        // The root word follows the header. Reading it with the header leaves unused
        // image parts (including relocation dependencies) out of the resident set.
        r.root = usize::from_le_bytes(hdr[HEADER..].try_into().unwrap()) as O;
    } else {
        r.root = unsafe { relocate(&r, deps, data_end) }.map_err(|e| Error::Format(format!("{}: {e}", path.display())))?;
    }
    Ok(r)
}

/// Identity of the open file supplying a mapping and the regions its pointers may reference.
fn file_fingerprint(metadata: &std::fs::Metadata, deps: &[Region]) -> [u8; 32] {
    let mut hash = blake3::Hasher::new();
    hash.update(&file_identity(metadata));
    hash.update(&(deps.len() as u64).to_le_bytes());
    for dependency in deps { hash.update(&dependency.fingerprint); }
    *hash.finalize().as_bytes()
}

/// Change time also detects in-place rewrites that preserve length and modification time.
pub fn file_identity(metadata: &std::fs::Metadata) -> [u8; 56] {
    let mut bytes = [0; 56];
    let fields = [metadata.dev(), metadata.ino(), metadata.len(), metadata.mtime() as u64,
        metadata.mtime_nsec() as u64, metadata.ctime() as u64, metadata.ctime_nsec() as u64];
    for (slot, field) in bytes.chunks_exact_mut(8).zip(fields) { slot.copy_from_slice(&field.to_le_bytes()); }
    bytes
}

fn fix(p: O, own: &Region, deps: &[Region]) -> Result<O, String> {
    if is_scalar(p) {
        return Ok(p);
    }
    let a = p as usize;
    if a >= own.base && a < own.base + own.size {
        return Ok((own.begin + (a - own.base)) as O);
    }
    for d in deps {
        if a >= d.base && a < d.base + d.size {
            return Ok((d.begin + (a - d.base)) as O);
        }
    }
    Err(format!("pointer {a:#x} outside the region and its dependencies"))
}

/// The walk of `region_reader::read`: objects follow the root slot back to back, 8-byte aligned.
unsafe fn relocate(r: &Region, deps: &[Region], data_end: usize) -> Result<O, String> {
    unsafe {
        let root = fix(*((r.begin + HEADER) as *const usize) as O, r, deps)?;
        let mut next = r.begin + HEADER + 8;
        let end = r.begin + data_end;
        while next < end {
            let o = next as O;
            let t = tag(o);
            let sz;
            if t <= MAX_CTOR_TAG {
                for i in 0..ctor_num_objs(o) {
                    ctor_set(o, i, fix(ctor_get(o, i), r, deps)?);
                }
                sz = (*o).cs_sz as usize;
            } else {
                match t {
                    ARRAY => {
                        for i in 0..array_size(o) {
                            *array_data(o).add(i) = fix(array_get(o, i), r, deps)?;
                        }
                        sz = 24 + 8 * array_cap(o);
                    }
                    SCALAR_ARRAY => sz = 24 + sarray_elem(o) * array_cap(o),
                    STRING => sz = 32 + str_cap(o),
                    MPZ => {
                        let p = o as *mut u8;
                        let n = (*(p.add(12) as *const i32)).unsigned_abs() as usize;
                        *(p.add(16) as *mut usize) = p.add(24) as usize;
                        sz = 24 + 8 * n;
                    }
                    THUNK | REF | TASK => {
                        *cell_val(o) = fix(*cell_val(o), r, deps)?;
                        sz = if t == REF { 16 } else { 24 };
                    }
                    _ => return Err(format!("object with tag {t} in a compacted region")),
                }
            }
            next += (sz + 7) & !7;
        }
        Ok(root)
    }
}

/// A compacted region's bytes, and whether every serialized object is immutable.
pub struct Compacted {
    pub bytes: Vec<u8>,
    pub immutable: bool,
}

/// The objects reachable from `root` as a compacted region at base address `base`, which [`map_section`] maps
/// ([`Compactor::compact`] of a new compactor without dependencies).
pub fn compact(root: O, base: usize, external: &mut dyn FnMut(O) -> Result<O, String>) -> Result<Compacted, Error> {
    Compactor::new(base, Vec::new()).compact(root, external)
}

/// Lean's `object_compactor`: the parts it saves form one image at its base address, each part a file of its own
/// beginning at a 64 KiB boundary, so a later part points into earlier ones; objects in its dependency regions are not
/// written but pointed to at their base addresses.
pub struct Compactor {
    base: usize,
    /// The image's size so far.
    size: usize,
    /// The image address of each object written so far (an external's stands for its replacement's).
    at: rustc_hash::FxHashMap<usize, usize>,
    deps: Vec<Region>,
    /// The objects written for externals, kept so that their addresses keep standing for them.
    replacements: Vec<Replacement>,
}

const PART_ALIGN: usize = 1 << 16;

impl Compactor {
    pub fn new(base: usize, deps: Vec<Region>) -> Compactor {
        Compactor { base, size: 0, at: rustc_hash::FxHashMap::default(), deps, replacements: Vec::new() }
    }

    /// The address object `o` is written at: a dependency's base-relative address, or one this compactor gave.
    fn known(&self, o: O) -> Option<usize> {
        let a = o as usize;
        if let Some(&x) = self.at.get(&a) {
            return Some(x);
        }
        self.deps.iter().find(|d| a >= d.begin && a < d.begin + d.size).map(|d| d.base + (a - d.begin))
    }

    /// Write the next part to `path` ([`Compactor::compact`]).
    pub fn save(&mut self, path: &std::path::Path, root: O, external: &mut dyn FnMut(O) -> Result<O, String>) -> Result<(), Error> {
        let part = self.compact(root, external).map_err(|e| match e {
            Error::Format(e) => Error::Format(format!("{}: {e}", path.display())),
            e => e,
        })?;
        let temp = path.with_extension(format!("tmp{}", std::process::id()));
        let mut file = File::options().write(true).create(true).truncate(true).open(&temp)?;
        file.write_all(&part.bytes)?;
        std::fs::rename(&temp, path)?;
        Ok(())
    }

    /// The objects reachable from `root` not written before, as the next part: each object once (sharing is kept),
    /// persistent, arrays and strings without spare capacity, big numbers in GMP's layout, thunks and tasks by their
    /// values, as Lean's `object_compactor` writes them. An external object is written as the owned object `external`
    /// gives for it, retained until serialization finishes. Closures and unforced thunks are not data and fail.
    pub fn compact(&mut self, root: O, external: &mut dyn FnMut(O) -> Result<O, String>) -> Result<Compacted, Error> {
        let fail = Error::Format;
        let start = self.size.div_ceil(PART_ALIGN) * PART_ALIGN;
        let part_base = self.base + start;
        // The new objects in the order they are written, each with its offset in the part; externals map to their
        // replacements.
        let mut order: Vec<(O, usize)> = Vec::new();
        let mut at: rustc_hash::FxHashMap<usize, usize> = rustc_hash::FxHashMap::default();
        let mut replaced: rustc_hash::FxHashMap<usize, Replacement> = rustc_hash::FxHashMap::default();
        let mut end = HEADER + 8;
        let mut immutable = true;
        let mut todo = vec![root];
        while let Some(mut o) = todo.pop() {
            if is_scalar(o) || at.contains_key(&(o as usize)) || self.known(o).is_some() {
                continue;
            }
            unsafe {
                if tag(o) == EXTERNAL {
                    let r = match replaced.get(&(o as usize)) {
                        Some(r) => r.0,
                        None => {
                            let r = external(o).map_err(fail)?;
                            replaced.insert(o as usize, Replacement(r));
                            r
                        }
                    };
                    if is_scalar(r) || at.contains_key(&(r as usize)) || self.known(r).is_some() {
                        continue;
                    }
                    o = r;
                }
                let t = tag(o);
                let size = match t {
                    _ if t <= MAX_CTOR_TAG => {
                        todo.extend((0..ctor_num_objs(o)).map(|i| ctor_get(o, i)));
                        (*o).cs_sz as usize
                    }
                    ARRAY => {
                        todo.extend((0..array_size(o)).map(|i| array_get(o, i)));
                        24 + 8 * array_size(o)
                    }
                    SCALAR_ARRAY => 24 + sarray_elem(o) * array_size(o),
                    STRING => 32 + str_size(o),
                    MPZ => 24 + 8 * mpz_limbs(&mpz_value(o)).len(),
                    THUNK | TASK | REF => {
                        immutable = false;
                        let v = *cell_val(o);
                        if v.is_null() {
                            return Err(fail("an unforced thunk".into()));
                        }
                        todo.push(v);
                        if t == REF { 16 } else { 24 }
                    }
                    CLOSURE => return Err(fail("a closure".into())),
                    _ => return Err(fail(format!("an object with tag {t}"))),
                };
                at.insert(o as usize, end);
                order.push((o, end));
                end += (size + 7) & !7;
            }
        }
        // An external's address stands for its replacement's.
        for (&x, replacement) in &replaced {
            let r = replacement.0;
            if let Some(&off) = (!is_scalar(r)).then(|| at.get(&(r as usize))).flatten() {
                at.insert(x, off);
            }
        }
        let ptr = |o: O| -> u64 {
            if is_scalar(o) {
                return o as u64;
            }
            if let Some(r) = replaced.get(&(o as usize)) {
                if is_scalar(r.0) {
                    return r.0 as u64;
                }
            }
            match at.get(&(o as usize)) {
                Some(&off) => (part_base + off) as u64,
                None => {
                    let o = replaced.get(&(o as usize)).map_or(o, |r| r.0);
                    self.known(o).expect("an object written before or in a dependency") as u64
                }
            }
        };
        let mut out = vec![0u8; end];
        out[..5].copy_from_slice(b"olean");
        out[5] = 4;
        out[6] = 1;
        out[7..7 + LEAN_VERSION.len()].copy_from_slice(LEAN_VERSION);
        out[40..80].copy_from_slice(LEAN_GITHASH);
        out[88..96].copy_from_slice(&((end - HEADER) as u64).to_le_bytes());
        out[80..88].copy_from_slice(&part_base.to_le_bytes());
        out[HEADER..HEADER + 8].copy_from_slice(&ptr(root).to_le_bytes());
        let put = |out: &mut Vec<u8>, off: usize, v: u64| out[off..off + 8].copy_from_slice(&v.to_le_bytes());
        for &(o, off) in &order {
            unsafe {
                let t = tag(o);
                let header = |out: &mut Vec<u8>, cs_sz: u16, other: u8| {
                    out[off..off + 4].copy_from_slice(&0i32.to_le_bytes());
                    out[off + 4..off + 6].copy_from_slice(&cs_sz.to_le_bytes());
                    out[off + 6] = other;
                    out[off + 7] = t;
                };
                match t {
                    _ if t <= MAX_CTOR_TAG => {
                        let n = ctor_num_objs(o);
                        let size = (*o).cs_sz as usize;
                        out[off..off + size].copy_from_slice(std::slice::from_raw_parts(o as *const u8, size));
                        header(&mut out, (*o).cs_sz, (*o).other);
                        for i in 0..n {
                            put(&mut out, off + 8 + 8 * i, ptr(ctor_get(o, i)));
                        }
                    }
                    ARRAY => {
                        header(&mut out, 0, 0);
                        let n = array_size(o);
                        put(&mut out, off + 8, n as u64);
                        put(&mut out, off + 16, n as u64);
                        for i in 0..n {
                            put(&mut out, off + 24 + 8 * i, ptr(array_get(o, i)));
                        }
                    }
                    SCALAR_ARRAY => {
                        header(&mut out, 0, other(o));
                        let n = array_size(o);
                        let bytes = sarray_elem(o) * n;
                        put(&mut out, off + 8, n as u64);
                        put(&mut out, off + 16, n as u64);
                        out[off + 24..off + 24 + bytes].copy_from_slice(std::slice::from_raw_parts((o as *const u8).add(24), bytes));
                    }
                    STRING => {
                        header(&mut out, 0, 0);
                        let n = str_size(o);
                        put(&mut out, off + 8, n as u64);
                        put(&mut out, off + 16, n as u64);
                        put(&mut out, off + 24, str_len(o) as u64);
                        out[off + 32..off + 32 + n].copy_from_slice(std::slice::from_raw_parts((o as *const u8).add(32), n));
                    }
                    MPZ => {
                        header(&mut out, 0, 0);
                        let v = mpz_value(o);
                        let limbs = mpz_limbs(&v);
                        let n = limbs.len() as i32;
                        out[off + 8..off + 12].copy_from_slice(&n.to_le_bytes());
                        let signed = if v.sign() == num_bigint::Sign::Minus { -n } else { n };
                        out[off + 12..off + 16].copy_from_slice(&signed.to_le_bytes());
                        put(&mut out, off + 16, (part_base + off + 24) as u64);
                        for (i, l) in limbs.iter().enumerate() {
                            put(&mut out, off + 24 + 8 * i, *l);
                        }
                    }
                    THUNK | TASK | REF => {
                        header(&mut out, if t == REF { 16 } else { 24 }, 0);
                        put(&mut out, off + 8, ptr(*cell_val(o)));
                    }
                    _ => unreachable!("sized above"),
                }
            }
        }
        for (o, off) in &order {
            self.at.insert(*o as usize, part_base + off);
        }
        for (&x, &off) in &at {
            self.at.entry(x).or_insert(part_base + off);
        }
        self.replacements.extend(replaced.into_values());
        // Empty closure offsets and library tables: eight bytes in the stock v4 framing.
        out.extend_from_slice(&[0; 8]);
        self.size = start + out.len();
        Ok(Compacted { bytes: out, immutable })
    }
}

struct Replacement(O);

impl Drop for Replacement {
    fn drop(&mut self) { dec(self.0); }
}

/// The 64-bit limbs of `v`'s magnitude, least significant first.
fn mpz_limbs(v: &num_bigint::BigInt) -> Vec<u64> {
    v.magnitude().to_u64_digits()
}

/// `ModuleData`'s fields:`imports`, `constNames`, `constants`, `extraConstNames`, `entries`, then the
/// scalar `isModule`.
pub mod module_data {
    pub const IMPORTS: usize = 0;
    pub const CONST_NAMES: usize = 1;
    pub const CONSTANTS: usize = 2;
    pub const EXTRA_CONST_NAMES: usize = 3;
    pub const ENTRIES: usize = 4;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn external_replacements_are_released_after_success_and_errors() {
        let dir = std::env::temp_dir().join(format!("leap-region-replacements-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        for failure in 0..4 {
            let value = mk_string("shared replacement");
            let first = unsafe { alloc_external(7, 0) };
            let second = unsafe { alloc_external(7, 1) };
            inc(first);
            let mut fields = vec![first, first, second];
            if failure == 1 { fields.insert(0, unsafe { alloc_closure(0, 0, 0) }); }
            let root = crate::prims::array::mk_array(&fields);
            let path = if failure == 2 { dir.join("missing/entries") } else { dir.join("entries") };
            let mut calls = 0;
            let result = Compactor::new(0x5a5a_0000_0000, Vec::new()).save(&path, root, &mut |_| {
                calls += 1;
                if failure == 3 && calls == 2 { return Err("external conversion".into()); }
                inc(value);
                Ok(value)
            });
            assert_eq!(result.is_err(), failure != 0);
            assert_eq!(calls, 2, "each external is converted once");
            assert_eq!(unsafe { (*value).rc }, 1, "the caller owns the only remaining reference");
            dec(root);
            dec(value);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn port_refuses_other_builds_and_native_closure_images() {
        let dir = std::env::temp_dir().join(format!("leap-region-port-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("incompatible.olean");
        let image = compact(bx(0), 0x5a5a_0000_0000, &mut |o| Ok(o)).unwrap();
        // Reject the old format, another version/build, another bignum encoding, and closures
        // before mmap, even if the file's requested address would be available.
        for (at, value, reason) in [
            (5, 2, "version 4"),
            (7, b'5', "pinned Lean"),
            (40, b'f', "pinned Lean"),
            (6, 0, "GMP"),
            (image.bytes.len() - 8, 1, "native closure"),
        ] {
            let mut bytes = image.bytes.clone();
            bytes[at] = value;
            std::fs::write(&path, bytes).unwrap();
            let error = read(&path, &[]).unwrap_err().to_string();
            assert!(error.contains(reason), "{error}");
        }
        std::fs::write(&path, &image.bytes[..image.bytes.len() - 1]).unwrap();
        assert!(read(&path, &[]).unwrap_err().to_string().contains("missing closure trailer"));
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn image_identity_tracks_replaced_files_and_region_dependencies() {
        let dir = std::env::temp_dir().join(format!("leap-region-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("fixture.olean");
        let mut bytes = vec![0; HEADER + 16];
        bytes[..5].copy_from_slice(b"olean");
        bytes[5] = 4;
        bytes[6] = 1;
        bytes[7..7 + LEAN_VERSION.len()].copy_from_slice(LEAN_VERSION);
        bytes[40..80].copy_from_slice(LEAN_GITHASH);
        bytes[88..96].copy_from_slice(&8usize.to_le_bytes());
        bytes[HEADER..HEADER + 8].copy_from_slice(&1usize.to_le_bytes());
        std::fs::write(&path, &bytes).unwrap();
        let time = path.metadata().unwrap().modified().unwrap();
        let old = read(&path, &[]).unwrap();
        bytes[HEADER] = 3;
        let replacement = dir.join("replacement");
        std::fs::write(&replacement, bytes).unwrap();
        File::options().write(true).open(&replacement).unwrap().set_modified(time).unwrap();
        std::fs::rename(&replacement, &path).unwrap();
        let new = read(&path, &[]).unwrap();
        let again = read(&path, &[]).unwrap();
        let dependent = read(&path, &[old]).unwrap();
        assert_eq!(old.root, bx(0));
        assert_ne!(old.fingerprint, new.fingerprint);
        assert_eq!(new.fingerprint, again.fingerprint);
        assert_ne!(new.fingerprint, dependent.fingerprint);
        for region in [old, new, again, dependent] {
            unsafe { libc::munmap(region.begin as *mut libc::c_void, region.size); }
        }
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn written_region_reads_back() {
        let dir = std::env::temp_dir().join(format!("leap-region-write-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("entries.olean");
        let s = mk_string("entry");
        let big = alloc_mpz(num_bigint::BigInt::from(-1) << 100);
        let ext = unsafe { alloc_external(7, 3) };
        let arr = crate::prims::array::mk_array(&[s, big, ext, bx(5)]);
        inc(s);
        let root = unsafe {
            let o = alloc_ctor(1, 2, 0);
            ctor_set(o, 0, arr);
            ctor_set(o, 1, s);
            o
        };
        let entries = compact(root, 0x5a5a_0000_0000, &mut |o| Ok(if unsafe { external_kind(o) } == 7 { mk_string("handle") } else { bx(0) })).unwrap();
        assert!(entries.immutable);
        let cell = unsafe { alloc_cell(REF, bx(42), bx(0)) };
        let replacement = compact(cell, 0x5a5a_0000_0000, &mut |_| unreachable!()).unwrap();
        dec(cell);
        assert!(!replacement.immutable);
        // The region at a page boundary inside a larger file, as module artifacts hold it.
        let offset = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let mut file = vec![9u8; offset];
        file.extend_from_slice(&entries.bytes);
        std::fs::write(&path, &file).unwrap();
        let content = *blake3::hash(&entries.bytes).as_bytes();
        let r = map_section(&path, &File::open(&path).unwrap(), offset, entries.bytes.len(), &content).unwrap();
        unsafe {
            let a = ctor_get(r.root, 0);
            assert_eq!(array_size(a), 4);
            assert_eq!(array_get(a, 0), ctor_get(r.root, 1));
            assert_eq!(str_ref(array_get(a, 0)), "entry");
            assert_eq!(mpz_value(array_get(a, 1)), num_bigint::BigInt::from(-1) << 100);
            assert_eq!(str_ref(array_get(a, 2)), "handle");
            assert_eq!(array_get(a, 3), bx(5));
            assert_eq!((*a).rc, 0);
            libc::munmap(r.begin as *mut libc::c_void, r.size);
        }
        std::fs::remove_dir_all(dir).unwrap();
    }
}
