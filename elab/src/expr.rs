//! Hash-consed expressions in one store: an immutable base holding the
//! environment's terms (mapped from a snapshot) and a growable local part for
//! the terms made while elaborating, discarded after each declaration.
pub(crate) mod syntax_value;
use crate::level::{self, Level, LevelStore, Levels};
use crate::name::Name;
use bytemuck::{Pod, Zeroable};
use num_bigint::BigUint;
use std::hash::BuildHasher;

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, Default, PartialOrd, Ord)]
pub struct Expr(pub u32);

#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug, serde::Serialize, serde::Deserialize)]
pub enum BI {
    Default,
    Implicit,
    StrictImplicit,
    Inst,
}

impl BI {
    pub fn code(self) -> u8 {
        self as u8
    }
    #[inline]
    pub fn of_code(c: u8) -> BI {
        match c {
            0 => BI::Default,
            1 => BI::Implicit,
            2 => BI::StrictImplicit,
            _ => BI::Inst,
        }
    }
    pub fn is_explicit(self) -> bool {
        self == BI::Default
    }
}

/// The view of a node.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum E {
    BVar(u32),
    FVar(u32),
    MVar(u32),
    Sort(Level),
    Const(Name, Levels),
    App(Expr, Expr),
    Lam(Name, BI, Expr, Expr),
    Pi(Name, BI, Expr, Expr),
    /// A let: name, type, value, body, and whether it is non-dependent.
    Let(Name, Expr, Expr, Expr, bool),
    /// A natural number literal that fits in 64 bits.
    Nat(u64),
    /// A larger natural number literal, an index into the store's big numbers.
    BigNat(u32),
    Str(u32),
    Proj(Name, u32, Expr),
    /// A term annotated with metadata, an index into the store's metadata maps.
    MData(KV, Expr),
}

/// A metadata map: an index into [`Exprs::kvs`], whose entries keep the order they were given in.
#[derive(Clone, Copy, PartialEq, Eq, Hash, Debug)]
pub struct KV(pub u32);

/// Lean's `DataValue`.
#[derive(Clone, PartialEq, Eq, Hash, Debug)]
pub enum KVal {
    Str(Box<str>),
    Bool(bool),
    Name(Name),
    Nat(BigUint),
    Int(num_bigint::BigInt),
    Syntax(std::rc::Rc<syntax_value::SyntaxValue>),
}

/// The snapshot form of a node. In local storage, an application's unused `c` and `d` cache its head and arity.
#[derive(Clone, Copy, Eq, Pod, Zeroable, Hash, Debug)]
#[repr(C)]
pub struct Node {
    pub tag: u32,
    pub a: u32,
    pub b: u32,
    pub c: u32,
    pub d: u32,
}

impl PartialEq for Node {
    /// Field by field, compared in three words.
    #[inline(always)]
    fn eq(&self, o: &Node) -> bool {
        let w = |n: &Node| (n.tag as u64 | (n.a as u64) << 32, n.b as u64 | (n.c as u64) << 32, n.d);
        w(self) == w(o)
    }
}

pub(crate) const T_BVAR: u32 = 0;
pub(crate) const T_FVAR: u32 = 1;
const T_MVAR: u32 = 2;
const T_SORT: u32 = 3;
const T_CONST: u32 = 4;
pub(crate) const T_APP: u32 = 5;
pub(crate) const T_LAM: u32 = 6;
pub(crate) const T_PI: u32 = 7;
pub(crate) const T_LET: u32 = 8;
const T_NAT: u32 = 9;
const T_BIGNAT: u32 = 10;
const T_STR: u32 = 11;
pub(crate) const T_PROJ: u32 = 12;
pub(crate) const T_MDATA: u32 = 13;

impl Node {
    #[inline]
    fn canonical(mut self) -> Self {
        if self.tag == T_APP { self.c = 0; self.d = 0; }
        self
    }

    pub fn of(e: E) -> Node {
        let n = |tag, a, b, c, d| Node { tag, a, b, c, d };
        match e {
            E::BVar(i) => n(T_BVAR, i, 0, 0, 0),
            E::FVar(i) => n(T_FVAR, i, 0, 0, 0),
            E::MVar(i) => n(T_MVAR, i, 0, 0, 0),
            E::Sort(l) => n(T_SORT, l.0, 0, 0, 0),
            E::Const(c, us) => n(T_CONST, c.0, us.0, 0, 0),
            E::App(f, a) => n(T_APP, f.0, a.0, 0, 0),
            E::Lam(x, bi, t, b) => n(T_LAM | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Pi(x, bi, t, b) => n(T_PI | (bi.code() as u32) << 8, x.0, t.0, b.0, 0),
            E::Let(x, t, v, b, nd) => n(T_LET | (nd as u32) << 8, x.0, t.0, v.0, b.0),
            E::Nat(k) => n(T_NAT, k as u32, (k >> 32) as u32, 0, 0),
            E::BigNat(i) => n(T_BIGNAT, i, 0, 0, 0),
            E::Str(i) => n(T_STR, i, 0, 0, 0),
            E::Proj(s, i, x) => n(T_PROJ, s.0, i, x.0, 0),
            E::MData(kv, x) => n(T_MDATA, kv.0, x.0, 0, 0),
        }
    }
    #[inline]
    pub fn view(&self) -> E { NodeFields::view(self) }
}

/// Read the fields needed by a node operation directly in both representations.
trait NodeFields {
    fn tag(&self) -> u32;
    fn a(&self) -> u32;
    fn b(&self) -> u32;
    fn c(&self) -> u32;
    fn d(&self) -> u32;

    #[inline]
    fn same_term(&self, n: &Node) -> bool {
        let prefix = u64::from(self.tag()) | (u64::from(self.a()) << 32);
        let expected = u64::from(n.tag) | (u64::from(n.a) << 32);
        prefix == expected && self.b() == n.b
            && (n.tag == T_APP || (self.c() == n.c && self.d() == n.d))
    }

    #[inline]
    fn application(&self) -> Option<(Expr, Expr)> {
        (self.tag() == T_APP).then(|| (Expr(self.a()), Expr(self.b())))
    }

    #[inline]
    fn view(&self) -> E {
        let bi = || BI::of_code((self.tag() >> 8) as u8);
        match self.tag() & 0xff {
            T_BVAR => E::BVar(self.a()),
            T_FVAR => E::FVar(self.a()),
            T_MVAR => E::MVar(self.a()),
            T_SORT => E::Sort(Level(self.a())),
            T_CONST => E::Const(Name(self.a()), Levels(self.b())),
            T_APP => E::App(Expr(self.a()), Expr(self.b())),
            T_LAM => E::Lam(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_PI => E::Pi(Name(self.a()), bi(), Expr(self.b()), Expr(self.c())),
            T_LET => E::Let(Name(self.a()), Expr(self.b()), Expr(self.c()), Expr(self.d()), (self.tag() >> 8) != 0),
            T_NAT => E::Nat(self.a() as u64 | (self.b() as u64) << 32),
            T_BIGNAT => E::BigNat(self.a()),
            T_STR => E::Str(self.a()),
            T_PROJ => E::Proj(Name(self.a()), self.b(), Expr(self.c())),
            T_MDATA => E::MData(KV(self.a()), Expr(self.b())),
            _ => unreachable!("bad node tag"),
        }
    }
}

impl NodeFields for Node {
    #[inline] fn tag(&self) -> u32 { self.tag }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

/// Live terms need only a 16-bit tag: the opcode is in the low byte and binder
/// information in the next byte. All child IDs and cached spine fields stay full-width.
#[derive(Clone, Copy)]
#[repr(C, packed(2))]
struct StoredNode {
    tag: u16,
    a: u32,
    b: u32,
    c: u32,
    d: u32,
}

impl StoredNode {
    #[inline]
    fn pack(n: Node) -> Self {
        debug_assert!(u16::try_from(n.tag).is_ok());
        Self { tag: n.tag as u16, a: n.a, b: n.b, c: n.c, d: n.d }
    }

    #[inline]
    fn unpack(self) -> Node {
        Node { tag: u32::from(self.tag), a: self.a, b: self.b, c: self.c, d: self.d }
    }
}

impl NodeFields for StoredNode {
    #[inline] fn tag(&self) -> u32 { u32::from(self.tag) }
    #[inline] fn a(&self) -> u32 { self.a }
    #[inline] fn b(&self) -> u32 { self.b }
    #[inline] fn c(&self) -> u32 { self.c }
    #[inline] fn d(&self) -> u32 { self.d }
}

pub const F_FVAR: u32 = 1;
pub const F_MVAR: u32 = 2;
pub const F_LMVAR: u32 = 4;
pub const F_LPARAM: u32 = 8;
pub const F_LET: u32 = 16;
pub const F_PROJ: u32 = 32;
pub const F_MDATA: u32 = 64;

/// Cached data of a node: its hash and `(loose bvar range << 8) | flags`.
#[derive(Clone, Copy, PartialEq, Eq, Pod, Zeroable, Debug, Default)]
#[repr(C)]
pub struct Info {
    pub hash: u32,
    pub data: u32,
}

/// Flags and loose bound variable range used by expression traversals.
#[derive(Clone, Copy)]
pub struct Properties(u32);

impl Properties {
    pub fn lbr(self) -> u32 {
        self.0 >> 8
    }
    pub fn flags(self) -> u32 {
        self.0 & 0xff
    }
}

pub fn hash_node(n: &Node) -> u32 {
    let mut h: u64 = (n.tag as u64) ^ ((n.a as u64) << 32);
    h = h.wrapping_mul(0x9E37_79B9_7F4A_7C15);
    h ^= (n.b as u64) | ((n.c as u64) << 32);
    h = h.wrapping_mul(0xBF58_476D_1CE4_E5B9);
    h ^= h >> 31;
    h ^= n.d as u64;
    h = h.wrapping_mul(0x94D0_49BB_1331_11EB);
    h ^= h >> 29;
    (h >> 32) as u32
}

/// Linear probing over local node indices and hash fingerprints. Empty slots are zero; occupied slots hold
/// the one-based index below the hash bits outside the table mask. Full equality resolves collisions.
struct LocalTable {
    slots: Vec<u32>,
    len: usize,
}

impl LocalTable {
    fn new() -> LocalTable {
        LocalTable { slots: vec![0; 1 << 12], len: 0 }
    }
    /// The local index of a node equal to `n`, or the slot where it would go.
    #[inline(always)]
    fn find(&self, h: u32, n: &Node, nodes: &[StoredNode]) -> Result<u32, usize> {
        let mask = self.slots.len() - 1;
        let fingerprint = h & !(mask as u32);
        let mut i = h as usize & mask;
        loop {
            let s = self.slots[i];
            if s == 0 {
                return Err(i);
            }
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < nodes.len() && nodes[id].same_term(n) {
                return Ok(id as u32);
            }
            i = (i + 1) & mask;
        }
    }
    /// Record local index `idx` with hash `h` at the empty `slot` returned by `find`.
    #[inline]
    fn insert(&mut self, slot: usize, h: u32, idx: u32, hashes: impl Iterator<Item = u32>) {
        let mask = self.slots.len() as u32 - 1;
        self.slots[slot] = (idx + 1) | (h & !mask);
        self.len += 1;
        // Large declarations keep the index at most 75% full before committing another large array.
        // The small tables retain spare buckets for their frequent unsuccessful probes.
        if self.len * 2 > self.slots.len()
            && (self.slots.len() < 1 << 26 || self.len * 4 > self.slots.len() * 3)
        {
            self.rebuild(self.slots.len() * 2, hashes);
        }
    }
    /// Re-insert the nodes in ID order into a table of `cap` slots.
    fn rebuild(&mut self, cap: usize, hashes: impl Iterator<Item = u32>) {
        // Release the old index before allocating its replacement.
        drop(std::mem::take(&mut self.slots));
        self.slots = vec![0; cap];
        self.len = 0;
        let mask = cap - 1;
        for (idx, hash) in hashes.enumerate() {
            let mut i = hash as usize & mask;
            while self.slots[i] != 0 {
                i = (i + 1) & mask;
            }
            self.slots[i] = (idx as u32 + 1) | (hash & !(mask as u32));
            self.len += 1;
        }
    }
}

/// Immutable dependency nodes. All node reads borrow this owner, so releasing the
/// mapping between modules cannot overlap a borrow of its contents.
pub struct BaseNodes {
    nodes: std::ptr::NonNull<[Node]>,
    image: Option<memmap2::Mmap>,
}

impl BaseNodes {
    pub fn from_static(nodes: &'static [Node]) -> Self {
        Self { nodes: std::ptr::NonNull::from(nodes), image: None }
    }

    pub(crate) fn from_snapshot(image: Option<memmap2::Mmap>, prefix: Option<usize>) -> Self {
        let nodes: &[Node] = image.as_ref().map_or(&[], |map| bytemuck::cast_slice(&map[..]));
        let nodes = std::ptr::NonNull::from(&nodes[..prefix.unwrap_or(nodes.len())]);
        Self { nodes, image }
    }

    pub(crate) fn release_pages(&mut self) {
        if let Some(image) = &mut self.image {
            // SAFETY: this owner exclusively borrows the mapped range. Snapshot writers
            // replace the file by rename, so subsequent faults restore the same nodes.
            unsafe { image.unchecked_advise(memmap2::UncheckedAdvice::DontNeed) }.expect("release dependency node pages");
        }
    }
}

impl Default for BaseNodes {
    fn default() -> Self { Self::from_static(&[]) }
}

impl std::ops::Deref for BaseNodes {
    type Target = [Node];

    #[inline]
    fn deref(&self) -> &[Node] {
        // SAFETY: the node slice is static or comes from the immutable mapping owned by self.
        unsafe { self.nodes.as_ref() }
    }
}

/// The dependency terms and their lookup tables.
#[derive(Default)]
pub struct Base<'a> {
    pub nodes: BaseNodes,
    pub info: &'a [Info],
    pub properties: &'a [u16],
    /// Open-addressing index of `nodes` by hash, with fingerprints above `id + 1`, 0 empty.
    pub table: &'a [u32],
}

/// The first id of the persistent segment of levels, level lists, big numbers and strings: what
/// [`crate::env::Store::persist`] copies there outlives the declaration that made it. Persisted terms have ids
/// from `base + LOCAL_CAP`, after the declaration's own.
pub const PERSIST_BASE: u32 = 1 << 30;
/// The index range reserved for terms local to a declaration or the ingest of an environment.
pub const LOCAL_CAP: usize = 1 << 28;

/// The terms (or their data) made after the environment: a declaration's from index 0, the persisted ones from
/// `LOCAL_CAP`, in one mapping whose pages are committed when written, so one subtraction finds either.
struct Slab<T: Copy> {
    ptr: *mut T,
    len: usize,
    plen: usize,
    persistent_capacity: usize,
    /// Largest local prefix truncated since unused pages were returned to the OS.
    truncated: usize,
}

impl<T: Copy> Slab<T> {
    fn new(persistent_capacity: usize) -> Slab<T> {
        let bytes = (LOCAL_CAP + persistent_capacity) * std::mem::size_of::<T>();
        // SAFETY: an anonymous private mapping, owned by the slab and unmapped when it is dropped.
        let p = unsafe {
            libc::mmap(std::ptr::null_mut(), bytes, libc::PROT_READ | libc::PROT_WRITE, libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE, -1, 0)
        };
        assert!(p != libc::MAP_FAILED, "mapping the term store");
        Slab { ptr: p as *mut T, len: 0, plen: 0, persistent_capacity, truncated: 0 }
    }
    #[inline(always)]
    fn at(&self, i: usize) -> &T {
        debug_assert!(i < self.len || (i >= LOCAL_CAP && i < LOCAL_CAP + self.plen));
        // SAFETY: `i` is below `len` or in the persisted part, both written and inside the mapping.
        unsafe { &*self.ptr.add(i) }
    }
    fn len(&self) -> usize {
        self.len
    }
    fn push(&mut self, x: T) {
        assert!(self.len < LOCAL_CAP, "a declaration made more than {LOCAL_CAP} terms");
        // SAFETY: inside the mapping's local part.
        unsafe { self.ptr.add(self.len).write(x) };
        self.len += 1;
    }
    fn truncate(&mut self, n: usize) {
        self.truncated = self.truncated.max(self.len);
        self.len = self.len.min(n);
    }
    fn release_unused(&mut self) {
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        let size = std::mem::size_of::<T>();
        // Keep a small reusable prefix; persistent entries live beyond the local address range.
        let begin = (self.len * size).max(1 << 20).div_ceil(page) * page;
        let end = (self.truncated * size).div_ceil(page) * page;
        if begin < end {
            // SAFETY: whole pages of this slab's private mapping, beyond its live local prefix and
            // before the persistent segment. Slab elements are Copy and require no destruction.
            let result = unsafe { libc::madvise((self.ptr as *mut u8).add(begin).cast(), end - begin, libc::MADV_DONTNEED) };
            assert_eq!(result, 0, "release unused term pages: {}", std::io::Error::last_os_error());
        }
        self.truncated = self.len;
    }
    fn persisted_capacity_bytes(&self) -> usize {
        self.persistent_capacity * std::mem::size_of::<T>()
    }

    /// Back the persistent region with `file` from `offset`, which first gets a copy of the entries persisted so far.
    fn map_persisted(&mut self, file: &std::fs::File, offset: usize) -> std::io::Result<()> {
        use std::os::{fd::AsRawFd, unix::fs::FileExt};
        // SAFETY: the `plen` entries from `LOCAL_CAP` are written, and their type is plain data.
        let persisted = unsafe { std::slice::from_raw_parts(self.ptr.add(LOCAL_CAP).cast::<u8>(), self.plen * std::mem::size_of::<T>()) };
        file.write_all_at(persisted, offset as u64)?;
        // SAFETY: replace the persistent region of this slab's reservation with a mapping of the same contents.
        let mapped = unsafe {
            libc::mmap(self.ptr.add(LOCAL_CAP).cast(), self.persisted_capacity_bytes(),
                libc::PROT_READ | libc::PROT_WRITE, libc::MAP_SHARED | libc::MAP_FIXED,
                file.as_raw_fd(), offset as libc::off_t)
        };
        if mapped == libc::MAP_FAILED { return Err(std::io::Error::last_os_error()); }
        // A sparse lookup of an old expression should bring in its own page.
        if unsafe { libc::madvise(mapped, self.persisted_capacity_bytes(), libc::MADV_RANDOM) } != 0 {
            return Err(std::io::Error::last_os_error());
        }
        Ok(())
    }

    fn release_persisted(&mut self, page: usize) {
        let end = self.plen * std::mem::size_of::<T>() / page * page;
        if end == 0 { return; }
        // SAFETY: the slab's persistent region is file-backed. Releasing its page mappings
        // leaves the stored entries in the file so their IDs and values remain valid.
        let result = unsafe {
            libc::madvise(self.ptr.add(LOCAL_CAP).cast(), end, libc::MADV_DONTNEED)
        };
        assert_eq!(result, 0, "release persisted term pages: {}", std::io::Error::last_os_error());
    }

    fn local(&self) -> &[T] {
        // SAFETY: the first `len` entries are written.
        unsafe { std::slice::from_raw_parts(self.ptr, self.len) }
    }
    fn persisted(&self) -> &[T] {
        // SAFETY: the `plen` entries from `LOCAL_CAP` are written.
        unsafe { std::slice::from_raw_parts(self.ptr.add(LOCAL_CAP), self.plen) }
    }
    fn persist(&mut self, x: T) {
        debug_assert!(self.plen < self.persistent_capacity);
        // SAFETY: the caller reserves this index in the mapping's persistent part.
        unsafe { self.ptr.add(LOCAL_CAP + self.plen).write(x) };
        self.plen += 1;
    }
}

impl<T: Copy> Drop for Slab<T> {
    fn drop(&mut self) {
        // SAFETY: the mapping made in `new`, with its size.
        unsafe { libc::munmap(self.ptr as *mut libc::c_void, (LOCAL_CAP + self.persistent_capacity) * std::mem::size_of::<T>()) };
    }
}

/// Big numbers or strings: those of the environment and the current declaration, from 0, and the persisted
/// ones, from `PERSIST_BASE`. Each value has one index, so that equal literals are one term, as Lean's `Expr`
/// equality compares literals by value.
pub struct Pool<T> {
    local: Vec<T>,
    persisted: Vec<T>,
    /// Pool indices, built on first use; values stay in their owning segments.
    index: Option<hashbrown::HashTable<u32>>,
}

impl<T> Pool<T> {
    fn value<'a>(local: &'a [T], persisted: &'a [T], i: u32) -> &'a T {
        if i >= PERSIST_BASE { &persisted[(i - PERSIST_BASE) as usize] } else { &local[i as usize] }
    }
}

impl<T: Eq + std::hash::Hash> Pool<T> {
    pub fn new(local: Vec<T>) -> Pool<T> {
        Pool { local, persisted: Vec::new(), index: None }
    }
    /// The number of entries outside the persistent segment.
    pub fn len(&self) -> usize {
        self.local.len()
    }
    fn index(&mut self) {
        if self.index.is_some() { return; }
        let mut index = hashbrown::HashTable::with_capacity(self.local.len() + self.persisted.len());
        let value = |i| Self::value(&self.local, &self.persisted, i);
        for i in (0..self.local.len() as u32).chain((0..self.persisted.len() as u32).map(|i| PERSIST_BASE + i)) {
            let hash = rustc_hash::FxBuildHasher.hash_one(value(i));
            index.entry(hash, |&j| value(j) == value(i), |&j| rustc_hash::FxBuildHasher.hash_one(value(j))).insert(i);
        }
        self.index = Some(index);
    }
    /// The index of `x`, added if it is new.
    pub fn intern(&mut self, x: T) -> u32 {
        self.index();
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(&i) = self.index.as_ref().unwrap().find(hash, |&i| self[i as usize] == x) {
            return i;
        }
        let i = self.local.len() as u32;
        self.local.push(x);
        let (local, persisted) = (&self.local, &self.persisted);
        self.index.as_mut().unwrap().insert_unique(hash, i,
            |&j| rustc_hash::FxBuildHasher.hash_one(Self::value(local, persisted, j)));
        i
    }
    pub fn truncate(&mut self, n: usize) {
        if let Some(index) = &mut self.index {
            for (i, x) in self.local.iter().enumerate().skip(n) {
                // A value persisted since keeps its persisted index.
                if let Ok(entry) = index.find_entry(rustc_hash::FxBuildHasher.hash_one(x), |&j| j == i as u32) {
                    entry.remove();
                }
            }
        }
        self.local.truncate(n)
    }
    pub fn iter(&self) -> std::slice::Iter<'_, T> {
        self.local.iter()
    }
    fn persist(&mut self, x: T) -> u32 {
        self.index();
        let hash = rustc_hash::FxBuildHasher.hash_one(&x);
        if let Some(&i) = self.index.as_ref().unwrap().find(hash, |&i| self[i as usize] == x)
            && i >= PERSIST_BASE
        {
            return i;
        }
        self.persisted.push(x);
        let i = PERSIST_BASE + self.persisted.len() as u32 - 1;
        let (local, persisted) = (&self.local, &self.persisted);
        let value = |j| Self::value(local, persisted, j);
        self.index.as_mut().unwrap().entry(hash, |&j| value(j) == value(i),
            |&j| rustc_hash::FxBuildHasher.hash_one(value(j))).insert(i);
        i
    }
}

impl<T> std::ops::Index<usize> for Pool<T> {
    type Output = T;
    fn index(&self, i: usize) -> &T {
        if i >= PERSIST_BASE as usize { &self.persisted[i - PERSIST_BASE as usize] } else { &self.local[i] }
    }
}

impl<'a, T> IntoIterator for &'a Pool<T> {
    type Item = &'a T;
    type IntoIter = std::slice::Iter<'a, T>;
    fn into_iter(self) -> Self::IntoIter {
        self.local.iter()
    }
}

pub struct Exprs {
    base_nodes: BaseNodes,
    base_info: &'static [Info],
    base_properties: &'static [u16],
    base_table: &'static [u32],
    base_id_mask: u32,
    nodes: Slab<StoredNode>,
    properties: Slab<u32>,
    /// Hashes for rebuilding the local index after a rewind; the persisted index rehashes only on growth.
    local_hashes: Slab<u32>,
    persistent_page_size: Option<usize>,
    local: LocalTable,
    /// The persistent segment's table: terms kept across declarations.
    ptable: LocalTable,
    /// One bit per hash slot, set for the hashes of persisted terms: most terms are not, and need no probe.
    pbits: Box<[u64]>,
    /// Direct-mapped cache in front of both tables: the last node interned per hash slot, as its id plus one (0 for
    /// none), so that a new table is zero pages the OS supplies on first use.
    front: Box<[u32; FRONT_SIZE]>,
    /// Results of instantiating one bound variable, by body and value (see [`Exprs::inst1_get`]).
    inst1: Box<[[u32; 4]; INST1_SIZE]>,
    inst1_gen: u32,
    pub bignats: Pool<BigUint>,
    pub strs: Pool<Box<str>>,
    /// The metadata maps (of the environment's terms, the compiler's `borrowed` annotations).
    pub kvs: Pool<Box<[(Name, KVal)]>>,
    base_len: u32,
    /// Counts of the names, levels, level lists, big numbers and strings the
    /// base can mention: a node mentioning a later one is not in the base.
    pub base_limits: [u32; 5],
    checkpoint: (usize, usize, usize, usize),
}

impl Exprs {
    pub fn new(base: Base<'static>, bignats: Vec<BigUint>, strs: Vec<Box<str>>, kvs: Vec<Box<[(Name, KVal)]>>) -> Exprs {
        assert_eq!(base.nodes.len(), base.info.len(), "a base with a node count unlike its info count");
        assert_eq!(base.nodes.len(), base.properties.len());
        let base_len = u32::try_from(base.nodes.len()).expect("the base fits in an expression ID");
        let first_persisted = base_len.checked_add(LOCAL_CAP as u32).expect("space for local expression IDs");
        // Keep the rest of the expression ID space available. The reservation and backing file are sparse.
        let persistent_capacity = (EXPR_ID_END - first_persisted) as usize;
        assert!(persistent_capacity > 0, "space for persistent expression IDs");
        let mut e = Exprs {
            base_nodes: base.nodes,
            base_info: base.info,
            base_properties: base.properties,
            base_table: base.table,
            base_id_mask: index_mask(base_len),
            nodes: Slab::new(persistent_capacity),
            properties: Slab::new(persistent_capacity),
            local_hashes: Slab::new(0),
            persistent_page_size: None,
            local: LocalTable::new(),
            ptable: LocalTable::new(),
            pbits: vec![0; PBITS_WORDS].into_boxed_slice(),
            front: vec![0; FRONT_SIZE].into_boxed_slice().try_into().unwrap(),
            inst1: vec![[0; 4]; INST1_SIZE].into_boxed_slice().try_into().unwrap(),
            inst1_gen: 1,
            bignats: Pool::new(bignats),
            strs: Pool::new(strs),
            kvs: Pool::new(kvs),
            base_len,
            base_limits: [u32::MAX; 5],
            checkpoint: (0, 0, 0, 0),
        };
        e.checkpoint = (0, e.bignats.len(), e.strs.len(), e.kvs.len());
        e
    }
    #[inline(always)]
    pub fn node(&self, e: Expr) -> Node {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { *self.base_nodes.get_unchecked(e.0 as usize) }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).unpack()
        }
    }
    #[inline(always)]
    pub fn get(&self, e: Expr) -> E {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).view() }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).view()
        }
    }
    #[inline]
    pub(crate) fn app_children(&self, e: Expr) -> Option<(Expr, Expr)> {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).application() }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).application()
        }
    }
    #[inline]
    fn same_term(&self, e: Expr, n: &Node) -> bool {
        if e.0 < self.base_len {
            // SAFETY: `base_len` is the length of `base_nodes`.
            unsafe { self.base_nodes.get_unchecked(e.0 as usize).same_term(n) }
        } else {
            self.nodes.at((e.0 - self.base_len) as usize).same_term(n)
        }
    }
    #[inline(always)]
    pub fn properties(&self, e: Expr) -> Properties {
        if e.0 < self.base_len {
            let id = e.0 as usize;
            // SAFETY: both slices have one entry per base node.
            let short = unsafe { *self.base_properties.get_unchecked(id) };
            if short == u16::MAX {
                return Properties(unsafe { self.base_info.get_unchecked(id).data });
            }
            Properties(u32::from(short))
        } else {
            Properties(*self.properties.at((e.0 - self.base_len) as usize))
        }
    }
    /// The instantiation of `e`'s loose bound variable 0 by `v` made earlier in the declaration, if remembered: a
    /// direct-mapped table, as the same `let` and β-redexes are reduced again and again.
    #[inline]
    pub fn inst1_get(&self, e: Expr, v: Expr) -> Option<Expr> {
        let [a, b, r, g] = self.inst1[Self::inst1_slot(e, v)];
        (a == e.0 && b == v.0 && g == self.inst1_gen).then_some(Expr(r))
    }
    #[inline]
    pub fn inst1_put(&mut self, e: Expr, v: Expr, r: Expr) {
        self.inst1[Self::inst1_slot(e, v)] = [e.0, v.0, r.0, self.inst1_gen];
    }
    #[inline]
    fn inst1_slot(e: Expr, v: Expr) -> usize {
        ((e.0 as u64 | (v.0 as u64) << 32).wrapping_mul(0x9E37_79B9_7F4A_7C15) >> (64 - INST1_BITS)) as usize
    }
    /// Cache an application's head and argument count in its otherwise unused fields.
    #[inline]
    fn cache_spine(&self, mut n: Node) -> Node {
        if n.tag == T_APP {
            let (h, k) = self.app_head(Expr(n.a));
            n.c = h.0;
            n.d = k + 1;
        }
        n
    }
    /// The head of `e` and its number of arguments.
    #[inline]
    pub fn app_head(&self, e: Expr) -> (Expr, u32) {
        if e.0 >= self.base_len {
            let n = self.nodes.at((e.0 - self.base_len) as usize);
            return if u32::from(n.tag) == T_APP { (Expr(n.c), n.d) } else { (e, 0) };
        }
        let (mut e, mut k) = (e, 0);
        while let E::App(f, _) = self.get(e) {
            e = f;
            k += 1;
        }
        (e, k)
    }
    /// The number of terms in the persistent segment.
    pub fn persisted_len(&self) -> usize {
        self.nodes.plen
    }
    /// Whether `e` outlives the declaration: it is in the environment, made before the checkpoint, or persisted.
    pub fn is_lasting(&self, e: Expr) -> bool {
        e.0 < self.base_len + self.checkpoint.0 as u32 || e.0 >= self.persist_start()
    }
    /// Whether `e` was made before the checkpoint (by the environment or before the declarations).
    pub fn is_before_checkpoint(&self, e: Expr) -> bool {
        e.0 < self.base_len + self.checkpoint.0 as u32
    }
    pub fn len(&self) -> usize {
        self.base_len as usize + self.nodes.len()
    }
    /// The size of the base's table.
    pub fn base_table_len(&self) -> usize {
        self.base_table.len()
    }
    /// Write canonical snapshot nodes in id order, excluding application spine caches.
    pub fn write_nodes(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(&self.base_nodes))?;
        let mut buffer = Vec::with_capacity(4096);
        for chunk in self.nodes.local().chunks(4096) {
            buffer.clear();
            buffer.extend(chunk.iter().map(|n| n.unpack().canonical()));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    /// Write the base's info followed by the local hashes and properties in term-ID order.
    pub fn write_info(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        out.write_all(bytemuck::cast_slice(self.base_info))?;
        let mut buffer = Vec::with_capacity(4096);
        for (hashes, properties) in self.local_hashes().chunks(4096).zip(self.properties.local().chunks(4096)) {
            buffer.clear();
            buffer.extend(hashes.iter().zip(properties).map(|(&hash, &data)| Info { hash, data }));
            out.write_all(bytemuck::cast_slice(&buffer))?;
        }
        Ok(())
    }
    pub fn local_hashes(&self) -> &[u32] {
        self.local_hashes.local()
    }
    pub fn snapshot_table(&self) -> Vec<u32> {
        let hashes = self.base_info.iter().map(|info| info.hash).chain(self.local_hashes().iter().copied());
        build_table(self.len(), hashes)
    }
    pub fn local_len(&self) -> usize {
        self.nodes.len()
    }
    pub fn is_base(&self, e: Expr) -> bool {
        e.0 < self.base_len
    }
    #[inline]
    pub fn lbr(&self, e: Expr) -> u32 {
        self.properties(e).lbr()
    }
    #[inline]
    pub fn flags(&self, e: Expr) -> u32 {
        self.properties(e).flags()
    }
    pub fn has_fvar(&self, e: Expr) -> bool {
        self.flags(e) & F_FVAR != 0
    }
    pub fn has_mvar(&self, e: Expr) -> bool {
        self.flags(e) & F_MVAR != 0
    }
    pub fn has_lmvar(&self, e: Expr) -> bool {
        self.flags(e) & F_LMVAR != 0
    }
    pub fn has_any_mvar(&self, e: Expr) -> bool {
        self.flags(e) & (F_MVAR | F_LMVAR) != 0
    }
    pub fn has_lparam(&self, e: Expr) -> bool {
        self.flags(e) & F_LPARAM != 0
    }
    pub fn closed(&self, e: Expr) -> bool {
        self.lbr(e) == 0
    }

    /// The cached data of a node from its children's.
    fn compute_properties(&self, lv: &LevelStore, n: &Node) -> u32 {
        let lflags = |f: u8| {
            (if f & level::HAS_MVAR != 0 { F_LMVAR } else { 0 }) | (if f & level::HAS_PARAM != 0 { F_LPARAM } else { 0 })
        };
        let (lbr, flags) = match n.view() {
            E::BVar(i) => (i + 1, 0),
            E::FVar(_) => (0, F_FVAR),
            E::MVar(_) => (0, F_MVAR),
            E::Sort(l) => (0, lflags(lv.flags(l))),
            E::Const(_, us) => (0, lflags(lv.list_flags(us))),
            E::App(f, a) => {
                let (x, y) = (self.properties(f), self.properties(a));
                (x.lbr().max(y.lbr()), x.flags() | y.flags())
            }
            E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                let (x, y) = (self.properties(t), self.properties(b));
                (x.lbr().max(y.lbr().saturating_sub(1)), x.flags() | y.flags())
            }
            E::Let(_, t, v, b, _) => {
                let (x, y, z) = (self.properties(t), self.properties(v), self.properties(b));
                (x.lbr().max(y.lbr()).max(z.lbr().saturating_sub(1)), x.flags() | y.flags() | z.flags() | F_LET)
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => (0, 0),
            E::Proj(_, _, x) => {
                let x = self.properties(x);
                (x.lbr(), x.flags() | F_PROJ)
            }
            E::MData(_, x) => {
                let x = self.properties(x);
                (x.lbr(), x.flags() | F_MDATA)
            }
        };
        (lbr.min(0xff_ffff) << 8) | flags
    }

    fn base_find(&self, n: &Node, h: u32) -> Option<Expr> {
        let t = self.base_table;
        if t.is_empty() {
            return None;
        }
        let mask = t.len() - 1;
        let fingerprint = h & !self.base_id_mask;
        let mut i = h as usize & mask;
        loop {
            let s = t[i];
            if s == 0 {
                return None;
            }
            // A different fingerprint decodes beyond the base, so the node's bound check rejects it.
            let id = (s ^ fingerprint).wrapping_sub(1) as usize;
            if id < self.base_nodes.len() && self.base_nodes[id] == *n {
                return Some(Expr(id as u32));
            }
            i = (i + 1) & mask;
        }
    }

    /// Whether `n` can be a node of the base (all its parts are).
    #[inline]
    fn may_be_base(&self, n: &Node) -> bool {
        let b = self.base_len;
        let [names, levels, lists, nats, strs] = self.base_limits;
        match n.tag & 0xff {
            T_BVAR | T_NAT => true,
            T_FVAR | T_MVAR => false,
            T_SORT => n.a < levels,
            T_CONST => n.a < names && n.b < lists,
            T_APP => n.a < b && n.b < b,
            T_LAM | T_PI => n.a < names && n.b < b && n.c < b,
            T_LET => n.a < names && n.b < b && n.c < b && n.d < b,
            T_BIGNAT => n.a < nats,
            T_STR => n.a < strs,
            T_PROJ => n.a < names && n.c < b,
            T_MDATA => false,
            _ => true,
        }
    }

    #[inline]
    pub fn intern(&mut self, lv: &LevelStore, n: Node) -> Expr {
        let h = hash_node(&n);
        let slot = (h >> (32 - FRONT_BITS)) as usize;
        let f = self.front[slot];
        if f != 0 && self.same_term(Expr(f - 1), &n) {
            return Expr(f - 1);
        }
        let e = self.intern_slow(lv, n, h);
        self.front[slot] = e.0 + 1;
        e
    }

    #[inline(never)]
    fn intern_slow(&mut self, lv: &LevelStore, n: Node, h: u32) -> Expr {
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return e;
        }
        if self.nodes.plen > 0
            && self.pbits[(h >> (32 - PBITS)) as usize >> 6] & (1 << ((h >> (32 - PBITS)) & 63)) != 0
            && !self.has_local_child(&n)
            && let Ok(idx) = self.ptable.find(h, &n, self.nodes.persisted())
        {
            return Expr(self.persist_start() + idx);
        }
        let slot = match self.local.find(h, &n, self.nodes.local()) {
            Ok(idx) => return Expr(self.base_len + idx),
            Err(slot) => slot,
        };
        let properties = self.compute_properties(lv, &n);
        let idx = self.nodes.len() as u32;
        self.nodes.push(StoredNode::pack(self.cache_spine(n)));
        self.properties.push(properties);
        self.local_hashes.push(h);
        self.local.insert(slot, h, idx, self.local_hashes.local().iter().copied());
        Expr(self.base_len + idx)
    }

    /// Whether a child of `n` is a term of the current declaration (so `n` is not persisted).
    #[inline]
    fn has_local_child(&self, n: &Node) -> bool {
        let local = |x: u32| x >= self.base_len && x < self.persist_start();
        match n.tag & 0xff {
            T_APP => local(n.a) || local(n.b),
            T_LAM | T_PI => local(n.b) || local(n.c),
            T_LET => local(n.b) || local(n.c) || local(n.d),
            T_PROJ => local(n.c),
            T_MDATA => (n.a as usize >= self.checkpoint.3 && n.a < PERSIST_BASE) || local(n.b),
            _ => false,
        }
    }

    /// The persisted node equal to `n`, whose children are all lasting, added if missing; `None` when the
    /// segment is full.
    pub(crate) fn intern_persisted(&mut self, lv: &LevelStore, n: Node) -> Option<Expr> {
        let h = hash_node(&n);
        if self.may_be_base(&n)
            && let Some(e) = self.base_find(&n, h)
        {
            return Some(e);
        }
        let slot = match self.ptable.find(h, &n, self.nodes.persisted()) {
            Ok(idx) => return Some(Expr(self.persist_start() + idx)),
            Err(slot) => slot,
        };
        if self.nodes.plen == self.nodes.persistent_capacity {
            return None;
        }
        let properties = self.compute_properties(lv, &n);
        let idx = self.nodes.plen as u32;
        self.nodes.persist(StoredNode::pack(self.cache_spine(n)));
        self.properties.persist(properties);
        let hashes = self.nodes.persisted().iter().map(|node| hash_node(&node.unpack().canonical()));
        self.ptable.insert(slot, h, idx, hashes);
        self.pbits[(h >> (32 - PBITS)) as usize >> 6] |= 1 << ((h >> (32 - PBITS)) & 63);
        let e = Expr(self.persist_start() + idx);
        // A local copy may sit in the front cache: from now on interning finds the persisted one.
        self.front[(h >> (32 - FRONT_BITS)) as usize] = e.0 + 1;
        Some(e)
    }
    /// The id of the first persisted term.
    #[inline]
    fn persist_start(&self) -> u32 {
        self.base_len + LOCAL_CAP as u32
    }
    pub(crate) fn persist_bignat(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.1 {
            return i;
        }
        let v = self.bignats[i as usize].clone();
        self.bignats.persist(v)
    }
    pub(crate) fn persist_str(&mut self, i: u32) -> u32 {
        if i >= PERSIST_BASE || (i as usize) < self.checkpoint.2 {
            return i;
        }
        let v = self.strs[i as usize].clone();
        self.strs.persist(v)
    }
    pub(crate) fn persist_kv(&mut self, kv: KV) -> KV {
        if kv.0 >= PERSIST_BASE || (kv.0 as usize) < self.checkpoint.3 {
            return kv;
        }
        let v = self.kvs[kv.0 as usize].clone();
        KV(self.kvs.persist(v))
    }

    /// The first term id made after the checkpoint, and the numbers of big numbers and strings at it.
    pub fn checkpoint_lens(&self) -> (u32, u32, u32) {
        (self.base_len + self.checkpoint.0 as u32, self.checkpoint.1 as u32, self.checkpoint.2 as u32)
    }
    pub fn set_checkpoint(&mut self) {
        self.checkpoint = (self.nodes.len(), self.bignats.len(), self.strs.len(), self.kvs.len());
    }
    /// Forget the terms made since the checkpoint.
    pub fn rewind(&mut self) {
        let (n, b, s, k) = self.checkpoint;
        self.nodes.truncate(n);
        self.properties.truncate(n);
        self.local_hashes.truncate(n);
        // Keep the table's size unless it is far larger than what remains needs.
        let cap = ((self.nodes.len() + 1) * 4).next_power_of_two().max(1 << 12);
        let cap = if self.local.slots.len() > 4 * cap { cap } else { self.local.slots.len() };
        self.local.rebuild(cap, self.local_hashes.local().iter().copied());
        self.front.fill(0);
        self.inst1_gen = self.inst1_gen.wrapping_add(1);
        if self.inst1_gen == 0 {
            self.inst1.fill([0; 4]);
            self.inst1_gen = 1;
        }
        self.bignats.truncate(b);
        self.strs.truncate(s);
        self.kvs.truncate(k);
    }

    /// Back persisted file-build terms with an unlinked file of this process's own, holding those persisted so far, so
    /// old proof pages can be reclaimed. A lane forked from the process that loaded the dependencies backs them afresh,
    /// so that neither writes the other's file.
    pub(crate) fn back_persisted_terms(&mut self, dir: &std::path::Path) -> std::io::Result<()> {
        use std::os::{fd::FromRawFd, unix::ffi::OsStrExt};
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) };
        assert!(page > 0, "the OS page size");
        let page = page as usize;
        let properties = self.nodes.persisted_capacity_bytes().next_multiple_of(page);
        let mut name = std::ffi::CString::new(dir.join(".leap-terms-XXXXXX").as_os_str().as_bytes())?
            .into_bytes_with_nul();
        // SAFETY: mkostemp replaces the six Xs in this writable, NUL-terminated name.
        #[cfg(target_os = "macos")]
        let fd = unsafe { libc::mkstemp(name.as_mut_ptr().cast()) };
        #[cfg(target_os = "linux")]
        let fd = unsafe { libc::mkostemp(name.as_mut_ptr().cast(), libc::O_CLOEXEC) };
        if fd < 0 { return Err(std::io::Error::last_os_error()); }
        let file = unsafe { std::fs::File::from_raw_fd(fd) };
        std::fs::remove_file(std::ffi::OsStr::from_bytes(&name[..name.len() - 1]))?;
        #[cfg(target_os = "macos")]
        if unsafe { libc::fcntl(fd, libc::F_SETFD, libc::FD_CLOEXEC) } == -1 {
            return Err(std::io::Error::last_os_error());
        }
        file.set_len((properties + self.properties.persisted_capacity_bytes()) as u64)?;
        self.nodes.map_persisted(&file, 0)?;
        self.properties.map_persisted(&file, properties)?;
        self.persistent_page_size = Some(page);
        Ok(())
    }

    pub(crate) fn release_file_pages(&mut self) {
        self.base_nodes.release_pages();
        let Some(page) = self.persistent_page_size else { return; };
        self.nodes.release_persisted(page);
        self.properties.release_persisted(page);
    }

    /// Return unused local term pages at a module or kernel-request boundary, keeping live and persisted terms.
    pub fn release_unused_pages(&mut self) {
        self.nodes.release_unused();
        self.properties.release_unused();
        self.local_hashes.release_unused();
    }
}

fn index_mask(len: u32) -> u32 { u32::MAX >> len.leading_zeros().min(31) }

/// Encode hash fingerprints in the index's spare ID bits, keeping its size and probe order.
pub(crate) fn encode_index(raw: &[u32], info: &[Info]) -> Vec<u32> {
    let id_mask = index_mask(u32::try_from(info.len()).expect("dependency term count fits in an ID"));
    raw.iter().map(|&s| {
        if s == 0 { 0 }
        else { s | (info[s as usize - 1].hash & !id_mask) }
    }).collect()
}

const FRONT_BITS: u32 = 18;
const INST1_BITS: u32 = 18;
const INST1_SIZE: usize = 1 << INST1_BITS;
const PBITS: u32 = 24;
const PBITS_WORDS: usize = (1 << PBITS) / 64;
const FRONT_SIZE: usize = 1 << FRONT_BITS;
/// The end of the expression id space.
const EXPR_ID_END: u32 = u32::MAX;

/// Build the open-addressing table from term hashes in ID order.
pub fn build_table(len: usize, hashes: impl Iterator<Item = u32>) -> Vec<u32> {
    let mut t = vec![0u32; table_cap(len)];
    for (id, hash) in hashes.enumerate() {
        table_insert(&mut t, id as u32, hash);
    }
    t
}

/// The size of the table of `len` nodes.
pub fn table_cap(len: usize) -> usize {
    // Large immutable dependency indexes use their fingerprints to reject collisions before touching
    // nodes. Keep them below three-quarter occupancy without reserving another large array early.
    let slots = if len >= 1 << 24 { len.div_ceil(3) * 4 } else { len * 2 };
    slots.next_power_of_two().max(16)
}

/// Add node `id`, whose hash is `hash`, to a table built by inserting ids in order.
pub fn table_insert(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != 0 {
        i = (i + 1) & mask;
    }
    t[i] = id + 1;
}

/// Undo `table_insert` of the last id inserted: the table is then the one built without it.
pub fn table_remove_last(t: &mut [u32], id: u32, hash: u32) {
    let mask = t.len() - 1;
    let mut i = hash as usize & mask;
    while t[i] != id + 1 {
        i = (i + 1) & mask;
    }
    t[i] = 0;
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn literal_pool_indexes_values_without_cloning_and_preserves_persisted_shadows() {
        struct Value(u32, std::rc::Rc<std::cell::Cell<usize>>);
        impl Clone for Value {
            fn clone(&self) -> Self { self.1.set(self.1.get() + 1); Self(self.0, self.1.clone()) }
        }
        impl PartialEq for Value { fn eq(&self, other: &Self) -> bool { self.0 == other.0 } }
        impl Eq for Value {}
        impl std::hash::Hash for Value {
            fn hash<H: std::hash::Hasher>(&self, state: &mut H) { state.write_u32(0); }
        }
        let clones = std::rc::Rc::new(std::cell::Cell::new(0));
        let value = |n| Value(n, clones.clone());
        let mut initial: Vec<_> = (0..512).map(value).collect();
        initial.push(value(12));
        let mut pool = Pool::new(initial);
        assert_eq!(pool.intern(value(12)), 512);
        assert_eq!(pool.persist(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 513);
        pool.truncate(512);
        assert_eq!(pool.intern(value(12)), PERSIST_BASE);
        assert_eq!(pool.intern(value(1000)), 512);
        assert_eq!(pool.persist(value(1000)), PERSIST_BASE + 1);
        pool.truncate(512);
        assert_eq!(pool.intern(value(1000)), PERSIST_BASE + 1);
        assert_eq!(pool.persist(value(12)), PERSIST_BASE);
        assert_eq!(pool[PERSIST_BASE as usize].0, 12);
        assert_eq!(pool[(PERSIST_BASE + 1) as usize].0, 1000);
        for n in 2000..2500 { assert_eq!(pool.intern(value(n)), 512 + n - 2000); }
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), 512);
        assert_eq!(pool.persist(value(2300)), PERSIST_BASE + 2);
        pool.truncate(512);
        assert_eq!(pool.intern(value(2300)), PERSIST_BASE + 2);
        let mut cold = Pool::new((0..10).map(value).collect());
        cold.truncate(3);
        assert_eq!(cold.intern(value(8)), 3);
        assert_eq!(clones.get(), 0);
    }

    #[test]
    fn dependency_fingerprints_preserve_collisions_empty_slots_and_missing_nodes() {
        let nodes: Vec<_> = (0..3072).map(|n| Node::of(E::Nat(n))).collect();
        let infos: Vec<_> = (0..nodes.len()).map(|i| Info {
            hash: [0, u32::MAX, 0x4000_0000, 0x8000_0000][i % 4], data: 0,
        }).collect();
        let nodes = Vec::leak(nodes);
        let infos = Vec::leak(infos);
        for capacity in [table_cap(nodes.len()), 4096] {
            let mut raw = vec![0; capacity];
            for (i, info) in infos.iter().enumerate() { table_insert(&mut raw, i as u32, info.hash); }
            let encoded = encode_index(&raw, infos);
            assert_eq!(raw.len(), encoded.len());
            for (&s, &e) in raw.iter().zip(&encoded) { assert_eq!(s == 0, e == 0); }
            let ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: Vec::leak(vec![0; infos.len()]), table: Vec::leak(encoded) }, Vec::new(), Vec::new(), Vec::new());
            for (i, n) in nodes.iter().enumerate() {
                assert_eq!(ex.base_find(n, infos[i].hash), Some(Expr(i as u32)));
                assert_eq!(ex.base_find(&Node::of(E::Nat(i as u64 + nodes.len() as u64)), infos[i].hash), None);
            }
        }
        for len in [1, 2, 255, 256, 1 << 26, 1 << 28, u32::MAX] {
            let mask = index_mask(len);
            for s in [1, len] {
                for h in [0u32, u32::MAX, 0x1234_5678] {
                    let encoded = s | (h & !mask);
                    assert_eq!(encoded & mask, s);
                }
            }
        }
    }

    #[test]
    fn application_spines_share_node_storage_and_preserve_canonical_snapshot_bytes() {
        let lv = LevelStore::new();
        let nodes = Box::leak(vec![Node::of(E::Nat(7)), Node::of(E::App(Expr(0), Expr(0)))].into_boxed_slice());
        let infos = Box::leak(vec![Info::default(); nodes.len()].into_boxed_slice());
        let mut ex = Exprs::new(Base { nodes: BaseNodes::from_static(nodes), info: infos, properties: &[0, 0], table: &[] }, Vec::new(), Vec::new(), Vec::new());
        assert_eq!(ex.app_head(Expr(1)), (Expr(0), 1));
        let kept = ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0))));
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        ex.set_checkpoint();
        let mut expected = nodes.to_vec();
        expected.push(Node::of(ex.get(kept)));
        let mut e = kept;
        for k in 3..8192 {
            let n = Node::of(E::App(e, Expr(0)));
            expected.push(n);
            e = ex.intern(&lv, n);
            assert_eq!(ex.app_head(e), (Expr(0), k));
            assert_eq!(ex.get(e), n.view());
        }
        let mut bytes = Vec::new();
        ex.write_nodes(&mut bytes).unwrap();
        assert_eq!(bytes, bytemuck::cast_slice::<Node, u8>(&expected));
        for (i, n) in expected.iter().enumerate().skip(nodes.len()) {
            assert_eq!(ex.intern(&lv, *n), Expr(i as u32));
        }
        ex.rewind();
        ex.release_unused_pages();
        assert_eq!(ex.app_head(kept), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), kept);
        let persisted = ex.intern_persisted(&lv, Node::of(E::App(Expr(1), Expr(0)))).unwrap();
        assert_eq!(ex.app_head(persisted), (Expr(0), 2));
        assert_eq!(ex.intern(&lv, Node::of(E::App(Expr(1), Expr(0)))), persisted);
        let next = ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))).unwrap();
        ex.rewind();
        assert_eq!(ex.app_head(next), (Expr(0), 3));
        assert_eq!(ex.intern_persisted(&lv, Node::of(E::App(persisted, Expr(0)))), Some(next));
    }

    #[test]
    fn file_backed_persisted_pages_keep_term_ids_and_properties_after_release() {
        let mut st = crate::env::Store::empty();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        let nodes: Vec<_> = (0..4096).map(|i| {
            st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()
        }).collect();
        st.ex.release_file_pages();
        for (i, e) in nodes.into_iter().enumerate() {
            let i = i as u32;
            assert_eq!(st.ex.get(e), E::BVar(i));
            assert_eq!(st.ex.lbr(e), i + 1);
            assert_eq!(st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))), Some(e));
        }
        let node = Node::of(E::BVar(4096));
        let e = st.ex.intern_persisted(&st.lv, node).unwrap();
        st.ex.release_file_pages();
        assert_eq!(st.ex.lbr(e), 4097);
    }

    /// Backing the persisted terms with a file, and again with another, as a forked lane does, keeps every entry.
    #[test]
    fn backing_persisted_terms_again_keeps_every_entry() {
        let mut st = crate::env::Store::empty();
        let before: Vec<_> = (0..3000).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        let earlier = st.ex.nodes.ptr;
        let backed: Vec<_> = (3000..6000).map(|i| st.ex.intern_persisted(&st.lv, Node::of(E::BVar(i))).unwrap()).collect();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        assert_eq!(st.ex.nodes.ptr, earlier, "the slab keeps its addresses");
        st.ex.release_file_pages();
        for (i, e) in before.into_iter().chain(backed).enumerate() {
            assert_eq!(st.ex.get(e), E::BVar(i as u32));
            assert_eq!(st.ex.lbr(e), i as u32 + 1);
        }
        let after = st.ex.intern_persisted(&st.lv, Node::of(E::BVar(6000))).unwrap();
        st.ex.release_file_pages();
        assert_eq!(st.ex.get(after), E::BVar(6000));
    }

    #[test]
    fn file_backing_covers_the_last_persistent_expression_id() {
        let mut st = crate::env::Store::empty();
        st.ex.back_persisted_terms(&std::env::temp_dir()).unwrap();
        let i = LOCAL_CAP + st.ex.nodes.persistent_capacity - 1;
        assert_eq!(st.ex.persist_start() as usize + i - LOCAL_CAP, (EXPR_ID_END - 1) as usize);
        // Only these pages are touched. The slab still has an empty logical persistent prefix.
        unsafe {
            let node = st.ex.nodes.ptr.add(i);
            let property = st.ex.properties.ptr.add(i);
            node.write(StoredNode::pack(Node::of(E::BVar(7))));
            property.write(8);
            assert_eq!(node.read().unpack().view(), E::BVar(7));
            assert_eq!(property.read(), 8);
        }
    }

    #[test]
    fn persisted_applications_keep_large_bound_variable_ranges_across_index_growth() {
        let mut st = crate::env::Store::empty();
        let variable = st.bvar(1024);
        let proof = st.app(variable, variable);
        let persisted = st.persist(proof).unwrap();
        for literal in 0..8192 {
            let term = st.nat_lit(literal);
            st.persist(term).unwrap();
        }
        st.ex.rewind();
        st.ex.release_unused_pages();
        assert_eq!(st.ex.lbr(persisted), 1025);
        let variable = st.bvar(1024);
        assert_eq!(st.app(variable, variable), persisted);
        assert_eq!(st.ex.app_head(persisted), (variable, 1));
    }

    #[test]
    fn stored_terms_preserve_tag_flags_and_all_payload_bits() {
        assert_eq!(std::mem::size_of::<StoredNode>(), 18);
        let n = Node::of(E::Let(Name(u32::MAX), Expr(17), Expr(91), Expr(u32::MAX), true));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node::of(E::Lam(Name(4), BI::Inst, Expr(3), Expr(u32::MAX)));
        assert_eq!(StoredNode::pack(n).unpack(), n);
        let n = Node { tag: T_APP, a: 5, b: 7, c: u32::MAX, d: u32::MAX };
        assert_eq!(StoredNode::pack(n).unpack(), n);
    }

    #[test]
    fn local_table_resolves_fingerprint_collisions_through_growth_and_rebuild() {
        let mut table = LocalTable::new();
        let mut nodes = Vec::new();
        let mut infos = Vec::new();
        for i in 0..32768 {
            let n = Node::of(E::Nat(i));
            // The first chain collides even in the full hash, including the zero fingerprint.
            let h = if i < 64 { 0 } else { hash_node(&n) };
            let slot = table.find(h, &n, &nodes).unwrap_err();
            nodes.push(StoredNode::pack(n));
            infos.push(Info { hash: h, data: 0 });
            table.insert(slot, h, i as u32, infos.iter().map(|info| info.hash));
        }
        for _ in 0..2 {
            for (i, (n, info)) in nodes.iter().zip(&infos).enumerate() {
                assert_eq!(table.find(info.hash, &n.unpack(), &nodes), Ok(i as u32));
            }
            assert!(table.find(0, &Node::of(E::Nat(u64::MAX)), &nodes).is_err());
            table.rebuild(table.slots.len() * 2, infos.iter().map(|info| info.hash));
        }
    }

    #[test]
    fn slab_reclamation_preserves_live_partial_pages_and_persisted_terms() {
        let mut slab = Slab::<u64>::new(1);
        let count = (4 << 20) / 8;
        let kept = (2 << 20) / 8 + 3;
        for i in 0..count { slab.push(i as u64 + 1); }
        slab.persist(0x123456789);
        slab.truncate(kept);
        slab.release_unused();
        for i in 0..kept { assert_eq!(*slab.at(i), i as u64 + 1); }
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
        let page = unsafe { libc::sysconf(libc::_SC_PAGESIZE) } as usize;
        let discarded = (kept * 8).div_ceil(page) * page / 8;
        // The discarded page remains mapped and is demand-zero memory.
        assert_eq!(unsafe { *slab.ptr.add(discarded) }, 0);
        for i in kept..count { slab.push(i as u64 + 2); }
        slab.release_unused();
        for i in kept..count { assert_eq!(*slab.at(i), i as u64 + 2); }
        slab.truncate(0);
        slab.release_unused();
        assert_eq!(*slab.at(LOCAL_CAP), 0x123456789);
    }
}
