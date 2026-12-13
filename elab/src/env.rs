//! The environment: constants with their kernel data, the store holding
//! their terms, and the snapshot that maps it from disk.
#![forbid(unsafe_code)]
use crate::expr::{self, Base, Expr, Exprs, Info, KVal, Node};
use crate::level::{LNode, Level, LevelStore, Levels};
use crate::name::{MapPrefix, MapVec, Name, Names};
use num_bigint::BigUint;
use std::path::Path;
use std::rc::Rc;
use std::sync::{Arc, OnceLock};
use std::sync::atomic::{AtomicU32, Ordering};
mod index;

/// The environment in which an inductive declaration installs the kernel's generated nested recursors.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum NestedRecursors {
    Elaborator,
    Kernel,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Hints {
    Opaque,
    Abbrev,
    Regular(u32),
}

#[derive(Clone, Debug)]
pub struct RecRule {
    pub ctor: Name,
    pub nfields: u32,
    pub rhs: Expr,
}

/// The mutual block of a definition, theorem or opaque constant (Lean's `all`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Block {
    /// The constant alone: `all = [name]`.
    Alone,
    /// The names of the block in order, the constant's among them; more than one.
    Mutual(Vec<Name>),
}

impl Block {
    /// The block `all` of the constant `name`.
    pub fn of(name: Name, all: Vec<Name>) -> Block {
        if all.len() == 1 && all[0] == name { Block::Alone } else { Block::Mutual(all) }
    }
}

/// A theorem's proof term: either already interned in the store (`expr != u32::MAX`) or a lazy handle into a mapped
/// module artifact (`source = (mapped_mod_idx, local_node_idx)`), decoded on first read.
#[derive(Debug)]
pub struct LazyExpr {
    expr: AtomicU32,
    source: (u32, u32),
}

impl Clone for LazyExpr {
    fn clone(&self) -> Self {
        Self { expr: AtomicU32::new(self.expr.load(Ordering::Acquire)), source: self.source }
    }
}

impl From<Expr> for LazyExpr {
    #[inline]
    fn from(e: Expr) -> Self { Self::ready(e) }
}

impl LazyExpr {
    #[inline]
    pub fn ready(e: Expr) -> Self {
        Self { expr: AtomicU32::new(e.0), source: (u32::MAX, 0) }
    }
    #[inline]
    pub fn lazy(module: u32, node: u32) -> Self {
        Self { expr: AtomicU32::new(u32::MAX), source: (module, node) }
    }
    #[inline]
    pub fn get_ready(&self) -> Option<Expr> {
        let e = self.expr.load(Ordering::Acquire);
        (e != u32::MAX).then_some(Expr(e))
    }
    #[inline]
    pub fn expect_ready(&self) -> Expr {
        self.get_ready().expect("lazy theorem proof not materialized")
    }
    #[inline]
    pub fn source(&self) -> Option<(u32, u32)> {
        (self.source.0 != u32::MAX).then_some(self.source)
    }
    #[inline]
    pub(crate) fn set(&self, e: Expr) {
        self.expr.store(e.0, Ordering::Release);
    }
    /// Identity for caching without forcing lazy proof decoding.
    #[inline]
    pub fn identity(&self) -> (u32, u32) {
        let e = self.expr.load(Ordering::Acquire);
        if e != u32::MAX { (e, u32::MAX) } else { self.source }
    }
}

#[derive(Clone, Debug)]
pub enum Kind {
    Axiom,
    /// `partial`: Lean's `DefinitionSafety.partial` (the constant is then not `unsafe_`).
    Def { value: Expr, hints: Hints, all: Block, partial: bool },
    Thm { value: LazyExpr, all: Block },
    Opaque { value: Expr, all: Block },
    /// 0 type, 1 ctor, 2 lift, 3 ind
    Quot(u8),
    Induct { nparams: u32, nindices: u32, all: Vec<Name>, ctors: Vec<Name>, is_rec: bool, reflexive: bool, nnested: u32 },
    Ctor { induct: Name, cidx: u32, nparams: u32, nfields: u32 },
    Rec { all: Vec<Name>, nparams: u32, nindices: u32, nmotives: u32, nminors: u32, rules: Vec<RecRule>, k: bool },
}

impl Kind {
    pub const AXIOM: u8 = 0;
    pub const DEFINITION: u8 = 1;
    pub const THEOREM: u8 = 2;
    pub const OPAQUE: u8 = 3;
    pub const QUOT: u8 = 4;
    pub const INDUCT: u8 = 5;
    pub const CTOR: u8 = 6;
    pub const RECURSOR: u8 = 7;
    /// The kind's tag in an artifact's constant record: 0 axiom, 1 definition, 2 theorem, 3 opaque, 4 quotient,
    /// 5 inductive, 6 constructor, 7 recursor.
    pub fn tag(&self) -> u8 {
        match self {
            Kind::Axiom => 0,
            Kind::Def { .. } => 1,
            Kind::Thm { .. } => 2,
            Kind::Opaque { .. } => 3,
            Kind::Quot(_) => 4,
            Kind::Induct { .. } => 5,
            Kind::Ctor { .. } => 6,
            Kind::Rec { .. } => 7,
        }
    }
}

#[derive(Clone, Debug)]
pub struct Const {
    pub name: Name,
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub kind: Kind,
    pub unsafe_: bool,
}

impl Const {
    /// Whether this constant carries a value (definition, theorem, or opaque), without forcing lazy proof decoding.
    #[inline]
    pub fn has_value(&self) -> bool {
        matches!(self.kind, Kind::Def { .. } | Kind::Thm { .. } | Kind::Opaque { .. })
    }
    /// The constant's value when it is already materialized (always `Some` for `Def`/`Opaque`, and for `Thm` whose
    /// proof has been decoded or elaborated locally; `None` for lazy unmaterialized theorems and valueless kinds).
    #[inline]
    pub fn value_if_ready(&self) -> Option<Expr> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => value.get_ready(),
            _ => None,
        }
    }
    /// The constant's value, panicking if called on an unmaterialized lazy theorem (use `Env::value` when the constant
    /// may be a lazy imported theorem).
    #[inline]
    pub fn ready_value(&self) -> Option<Expr> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => Some(value.expect_ready()),
            _ => None,
        }
    }
    /// Value identity for version/cache keys without forcing lazy proof decoding.
    #[inline]
    pub fn value_identity(&self) -> Option<(u32, u32)> {
        match &self.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some((value.0, u32::MAX)),
            Kind::Thm { value, .. } => Some(value.identity()),
            _ => None,
        }
    }
    /// Lean's `ConstantInfo.all`.
    pub fn all(&self) -> &[Name] {
        match &self.kind {
            Kind::Def { all: Block::Mutual(all), .. } | Kind::Thm { all: Block::Mutual(all), .. } | Kind::Opaque { all: Block::Mutual(all), .. } => all,
            Kind::Induct { all, .. } => all,
            _ => std::slice::from_ref(&self.name),
        }
    }
    pub fn height(&self) -> u32 {
        match self.kind {
            Kind::Def { hints: Hints::Regular(h), .. } => h,
            Kind::Def { hints: Hints::Abbrev, .. } => u32::MAX,
            _ => 0,
        }
    }

    /// The axiom view of a declaration whose value is hidden by `Lean.addDeclCore`.
    #[inline]
    pub(crate) fn exported_axiom_unsafe(&self) -> bool {
        match self.kind {
            Kind::Thm { .. } => false,
            Kind::Def { partial, .. } => self.unsafe_ || partial,
            _ => self.unsafe_,
        }
    }

    pub(crate) fn exported_axiom(&self) -> Self {
        Self { name: self.name, lparams: self.lparams.clone(), ty: self.ty, kind: Kind::Axiom, unsafe_: self.exported_axiom_unsafe() }
    }
}

/// Terms, levels and names, shared by the whole elaborator.
pub struct Store {
    pub names: Names,
    pub lv: LevelStore,
    pub ex: Exprs,
    /// Reusable traversal caches.
    pub pool: MapPool,
    /// Free variables that stand for an older one (the root): Lean declared the same ID again with another type
    /// (`replaceLocalDeclDefEq`), so abstracting either abstracts both.
    pub fvar_alias: rustc_hash::FxHashMap<u32, u32>,
    /// Roots that currently have at least one alias, mapped to a lower bound on `Expr.0` for any node containing
    /// that root or any of its aliases.
    pub aliased_roots: rustc_hash::FxHashMap<u32, u32>,
    /// Monotonic version incremented whenever `aliased_roots` gains a key or lowers an entry's bound.
    pub fvar_alias_ver: u64,
    /// Append-only log of `(fvar_alias_ver, root)` events (`root == 0` forces full recomputation) for O(1) ancestor cache validation.
    pub aliased_root_events: Vec<(u64, u32)>,
}

impl Store {
    /// Mark the terms and levels made so far as lasting (the declarations' are made after, and `rewind` forgets
    /// them), and make every closed term and level from now on in the persistent segment
    /// ([`Exprs::persist_closed`], [`LevelStore::persist_closed`]).
    pub fn set_checkpoint(&mut self) {
        self.lv.checkpoint();
        self.ex.set_checkpoint();
        self.lv.persist_closed();
        self.ex.persist_closed();
    }
    /// The free variable `x` stands for (itself unless it is an alias).
    #[inline]
    pub fn fvar_root(&self, x: u32) -> u32 {
        self.fvar_alias.get(&x).copied().unwrap_or(x)
    }
    #[inline]
    pub fn same_fvar(&self, x: u32, y: u32) -> bool {
        x == y || !self.fvar_alias.is_empty() && self.fvar_root(x) == self.fvar_root(y)
    }

    /// Record that `alias` stands for `root` and maintain `aliased_roots`.
    pub fn add_fvar_alias(&mut self, alias: u32, root: u32) {
        self.fvar_alias.insert(alias, root);
        let next = self.ex.next_local_id();
        let e_root = self.ex.find_fvar(root).map_or(next, |e| e.0);
        let e_alias = self.ex.find_fvar(alias).map_or(next, |e| e.0);
        let lo = e_root.min(e_alias);
        let changed = match self.aliased_roots.entry(root) {
            std::collections::hash_map::Entry::Vacant(v) => { v.insert(lo); true }
            std::collections::hash_map::Entry::Occupied(mut o) => {
                if lo < *o.get() { *o.get_mut() = lo; true } else { false }
            }
        };
        if changed {
            self.fvar_alias_ver = self.fvar_alias_ver.wrapping_add(1);
            let ev_root = if root <= alias { root } else { 0 };
            self.aliased_root_events.push((self.fvar_alias_ver, ev_root));
        }
    }
    /// Clear all free-variable aliases and their root bounds.
    pub fn clear_fvar_aliases(&mut self) {
        if !self.fvar_alias.is_empty() {
            crate::shared::clear_map(&mut self.fvar_alias);
            crate::shared::clear_map(&mut self.aliased_roots);
            self.aliased_root_events.clear();
            self.fvar_alias_ver = self.fvar_alias_ver.wrapping_add(1);
        }
    }
    /// A lower bound on `Expr.0` for any node structurally containing `x` or an alias of `x`.
    /// Returns `u32::MAX` when no existing node can contain `x` (or any alias of it).
    #[inline]
    pub fn fvar_lower_bound(&self, x: u32) -> u32 {
        if !self.fvar_alias.is_empty() {
            let root = self.fvar_root(x);
            if let Some(&lo) = self.aliased_roots.get(&root) {
                return lo;
            }
        }
        self.ex.find_fvar(x).map_or(u32::MAX, |e| e.0)
    }
    /// The position in `xs` of the last free variable `x` is or stands for.
    #[inline]
    pub fn fvar_pos(&self, xs: &[u32], x: u32) -> Option<usize> {
        if self.fvar_alias.is_empty() {
            return xs.iter().rposition(|&y| y == x);
        }
        let r = self.fvar_root(x);
        xs.iter().rposition(|&y| self.fvar_root(y) == r)
    }
    /// The sealed names, levels and terms, viewed; fresh traversal caches.
    #[allow(dead_code)]
    pub(crate) fn view(sealed: &'static Self) -> Self {
        assert!(sealed.fvar_alias.is_empty() && sealed.aliased_roots.is_empty(), "free variable aliases at the seal");
        Store {
            names: Names::view(&sealed.names),
            lv: LevelStore::view(&sealed.lv),
            ex: Exprs::view(&sealed.ex),
            pool: Default::default(),
            fvar_alias: Default::default(),
            aliased_roots: Default::default(),
            fvar_alias_ver: sealed.fvar_alias_ver,
            aliased_root_events: Vec::new(),
        }
    }
    /// A store with no names, levels or terms beyond the ones every store has.
    pub fn empty() -> Store {
        let ex = crate::expr::Exprs::new(crate::expr::Base::default(), Vec::new(), Vec::new(), Vec::new());
        Store { names: crate::name::Names::new(), lv: crate::level::LevelStore::new(), ex, pool: Default::default(), fvar_alias: Default::default(), aliased_roots: Default::default(), fvar_alias_ver: 0, aliased_root_events: Vec::new() }
    }
}

/// Traversal caches handed out to term traversals, so that each traversal neither allocates nor clears one.
#[derive(Default)]
pub struct MapPool {
    free: Vec<Box<TCache>>,
}

impl MapPool {
    pub fn take(&mut self) -> Box<TCache> {
        let mut c = self.free.pop().unwrap_or_else(TCache::new);
        c.begin();
        c
    }
    pub fn give(&mut self, c: Box<TCache>) {
        if c.slots.len() <= 1 << TCACHE_KEEP_BITS {
            self.free.push(c);
        }
    }
}

/// The bits of the largest traversal cache the pool keeps for reuse, so that one large traversal does not hold its
/// memory afterwards.
const TCACHE_KEEP_BITS: u32 = 14;
/// The bits of a new traversal cache, as large as most traversals need, so that it seldom grows; it grows twofold.
const TCACHE_MIN_BITS: u32 = 10;

/// A memo from a term and a caller-supplied key to a term, by linear probing. The key identifies the binder offset
/// during a traversal or the receiving context during free-variable translation. A generation invalidates old
/// entries. The memo is exact: it keeps every entry of the current traversal, so that what a traversal visits, and
/// the units it counts, depend on the term alone, not on term numbering or earlier traversals (ideas/heartbeats.md,
/// rule 6). It grows when a key's probe runs past [`TCACHE_PROBE`] slots.
pub struct TCache {
    slots: Box<[(u64, u32, u32)]>,
    shift: u32,
    generation: u32,
    /// Level lists already substituted in this traversal (universe instantiation).
    pub lists: Vec<(u32, u32)>,
}

/// The slots a key's probe may take before a small (< 1 MiB) cache grows.
const TCACHE_PROBE_SMALL: usize = 8;
/// The slots a key's probe may take once the cache reaches 1 MiB (`bits >= 16`), so large traversal caches
/// fill to high load instead of ballooning on collision clusters.
const TCACHE_PROBE_LARGE: usize = 32;
const TCACHE_LARGE_SHIFT: u32 = 64 - 16;

impl TCache {
    fn new() -> Box<TCache> {
        Box::new(TCache { slots: vec![(0, 0, 0); 1 << TCACHE_MIN_BITS].into_boxed_slice(), shift: 64 - TCACHE_MIN_BITS, generation: 0, lists: Vec::new() })
    }
    fn begin(&mut self) {
        self.lists.clear();
        self.generation = self.generation.wrapping_add(1);
        if self.generation == 0 {
            self.slots.fill((0, 0, 0));
            self.generation = 1;
        }
    }
    #[inline]
    fn slot(&self, key: u64) -> usize {
        (key.wrapping_mul(0x9E37_79B9_7F4A_7C15) >> self.shift) as usize
    }
    #[inline]
    pub fn get(&self, e: Expr, off: u32) -> Option<Expr> {
        crate::units::unit(crate::units::Path::Traverse);
        let key = (e.0 as u64) | (off as u64) << 32;
        let i = self.slot(key);
        let (k, v, g) = self.slots[i];
        if g != self.generation {
            return None;
        }
        if k == key {
            return Some(Expr(v));
        }
        self.get_after(i, key)
    }
    /// [`TCache::get`] past a first slot that holds another key, within the probe's reach, where `put` places keys.
    #[inline]
    fn probe_limit(&self) -> usize {
        if self.shift <= TCACHE_LARGE_SHIFT { TCACHE_PROBE_LARGE } else { TCACHE_PROBE_SMALL }
    }
    #[inline(never)]
    fn get_after(&self, mut i: usize, key: u64) -> Option<Expr> {
        let mask = self.slots.len() - 1;
        for _ in 1..self.probe_limit() {
            i = (i + 1) & mask;
            let (k, v, g) = self.slots[i];
            if g != self.generation {
                return None;
            }
            if k == key {
                return Some(Expr(v));
            }
        }
        None
    }
    #[inline]
    pub fn put(&mut self, e: Expr, off: u32, r: Expr) {
        let key = (e.0 as u64) | (off as u64) << 32;
        let i = self.slot(key);
        let (k, _, g) = self.slots[i];
        if g != self.generation || k == key {
            self.slots[i] = (key, r.0, self.generation);
        } else {
            self.put_after(i, key, r.0);
        }
    }
    /// [`TCache::put`] past a first slot that holds another key: the next free slot within the probe's reach, else
    /// the cache grows.
    #[inline(never)]
    fn put_after(&mut self, mut i: usize, key: u64, v: u32) {
        let mask = self.slots.len() - 1;
        for _ in 1..self.probe_limit() {
            i = (i + 1) & mask;
            let (k, _, g) = self.slots[i];
            if g != self.generation || k == key {
                self.slots[i] = (key, v, self.generation);
                return;
            }
        }
        self.grow();
        let i = self.slot(key);
        let (k, _, g) = self.slots[i];
        if g != self.generation || k == key {
            self.slots[i] = (key, v, self.generation);
        } else {
            self.put_after(i, key, v);
        }
    }
    #[inline(never)]
    fn grow(&mut self) {
        let bits = 64 - self.shift + 1;
        let old = std::mem::replace(&mut self.slots, vec![(0, 0, 0); 1 << bits].into_boxed_slice());
        self.shift = 64 - bits;
        let generation = self.generation;
        self.generation = 1;
        for (k, v, g) in old.iter().copied() {
            if g == generation {
                self.put(Expr(k as u32), (k >> 32) as u32, Expr(v));
            }
        }
    }
}

/// A function defined by well-founded recursion as Lean's `WF.EqnInfo` records it, for its equation lemmas: the
/// definition after `cleanPreDef` (`ty`, `value`, with recursive calls to the clique's functions), the clique, the
/// non-recursive definition, and the fixed parameters (their number, each function's map from its parameters to
/// them, the dependencies among them); with the module that defined it.
#[derive(Clone, Debug)]
pub struct WfEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub non_rec: Name,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// The pre-definition registered by `Structural.eqnInfoExt`, before smart unfolding removes unused lets.
#[derive(Clone, Debug)]
pub struct StructuralEqnInfo {
    pub lparams: Vec<Name>,
    pub ty: Expr,
    pub value: Expr,
    pub decl_names: Vec<Name>,
    pub rec_arg_pos: u32,
    pub num_fixed: u32,
    pub perms: Vec<Vec<Option<u32>>>,
    pub rev_deps: Vec<Vec<Vec<u32>>>,
    pub module: u32,
}

/// The constant records of the snapshot in `dir`, after its format word.
fn const_records(dir: &Path) -> &'static [u8] {
    let path = dir.join("consts.bin");
    let bytes = map(&path);
    let format = bytes.get(..4).map(|w| u32::from_le_bytes(w.try_into().unwrap()));
    assert!(format == Some(crate::info::CONSTS_FORMAT), "{} has constant records of another layout than this elaborator's; rebuild the snapshot (build-env from a fresh directory)", path.display());
    &bytes[4..]
}

#[derive(Clone, Copy)]
struct LazyImportedMeta {
    name: Name,
    mod_idx: u32,
    const_idx: u32,
    lparams: u32,
}

/// Snapshot declarations retain their wire representation (or lazy artifact handle) until a caller needs their kernel data.
#[derive(Default)]
struct ImportedConstants {
    bytes: &'static [u8],
    starts: Vec<usize>,
    lazy: Option<Box<[LazyImportedMeta]>>,
    decoded: Box<[std::sync::OnceLock<Box<Const>>]>,
}

impl ImportedConstants {
    fn read(bytes: &'static [u8]) -> Self {
        let mut starts = Vec::new();
        let mut r = R(bytes, 0);
        while !r.done() {
            starts.push(r.1);
            read_const::<false>(&mut r);
        }
        let decoded = (0..starts.len()).map(|_| std::sync::OnceLock::new()).collect();
        Self { bytes, starts, lazy: None, decoded }
    }

    fn from_lazy(entries: Vec<LazyImportedMeta>) -> Self {
        let decoded = (0..entries.len()).map(|_| std::sync::OnceLock::new()).collect();
        Self { bytes: &[], starts: Vec::new(), lazy: Some(entries.into_boxed_slice()), decoded }
    }

    #[inline]
    fn len(&self) -> usize {
        match &self.lazy {
            Some(l) => l.len(),
            None => self.starts.len(),
        }
    }

    #[inline]
    fn name_at(&self, i: usize) -> Name {
        match &self.lazy {
            Some(l) => l[i].name,
            None => Name(R(self.bytes, self.starts[i]).u32()),
        }
    }

    fn get(&self, i: usize) -> &Const {
        self.decoded[i].get_or_init(|| {
            assert!(self.lazy.is_none(), "eager access to undecoded lazy dependency constant {i}");
            Box::new(read_const::<true>(&mut R(self.bytes, self.starts[i])))
        })
    }

    #[inline]
    fn get_if_decoded(&self, i: usize) -> Option<&Const> {
        self.decoded[i].get().map(|b| &**b)
    }

    #[cold]
    #[inline(never)]
    fn decode_value(&self, i: usize, mapped: &crate::shared::AppendVec<crate::shared::FrozenRc<MappedModule>>, st: &Store, lane_memos: Option<&LaneMemos>) -> Const {
        match &self.lazy {
            Some(l) => {
                let meta = l[i];
                mapped[meta.mod_idx as usize].decode_const(meta.mod_idx, meta.const_idx, st, lane_memos)
            }
            None => read_const::<true>(&mut R(self.bytes, self.starts[i])),
        }
    }

    #[inline]
    fn get_with(&self, i: usize, mapped: &crate::shared::AppendVec<crate::shared::FrozenRc<MappedModule>>, st: &Store) -> &Const {
        self.decoded[i].get_or_init(|| Box::new(self.decode_value(i, mapped, st, None)))
    }

    #[inline]
    fn lparam_count(&self, i: usize) -> usize {
        match &self.lazy {
            Some(l) => l[i].lparams as usize,
            None => R(self.bytes, self.starts[i] + 4).u32() as usize,
        }
    }
}

/// The constant index's writes that take it from revision `from` to revision `to`: each name with the value written and
/// the value it replaces, in order. The revision log only grows, so the writes of a pair of revisions never change.
#[derive(Clone)]
pub(crate) struct Walk {
    from: usize,
    to: usize,
    steps: std::rc::Rc<[(Name, u32, u32)]>,
}

const ZYGOTE_CONST_BASE: usize = 0x5c00_0000_0000;
const ZYGOTE_CONST_CAP: usize = 16 << 30;

static ZYGOTE_CONST_ARENA: OnceLock<std::sync::Mutex<Result<lean_rt::region::RegionArena, ()>>> = OnceLock::new();

pub(crate) fn release_zygote_const_pack_pages() -> bool {
    let Some(mu) = ZYGOTE_CONST_ARENA.get() else { return false };
    let Ok(guard) = mu.lock() else { return false };
    let Ok(arena) = guard.as_ref() else { return false };
    if let Some(range) = arena.used_range() {
        range.release_pages();
    }
    true
}

fn zygote_const_append(file: &std::fs::File, offset: usize, len: usize) -> Option<&'static [u8]> {
    if crate::build::recovery::in_lane()
        || !crate::elab::lean_meta::is_multi_module_build()
        || std::env::var_os("LEAP_NO_REGION_PACK").is_some()
    {
        return None;
    }
    let mu = ZYGOTE_CONST_ARENA.get_or_init(|| {
        let _host = leap_sys::allocator::enter_process_heap();
        let dir = crate::elab::lean_meta::cache_dir().join("region-packs");
        std::sync::Mutex::new(lean_rt::region::RegionArena::open_bytes(&dir, ZYGOTE_CONST_BASE, ZYGOTE_CONST_CAP)
            .map_err(|e| eprintln!("zygote constant pack: not opened, each process maps the build's constants itself: {e}")))
    });
    let mut guard = mu.lock().ok()?;
    let Ok(arena) = guard.as_mut() else { return None };
    arena.append_bytes(file, offset, len).unwrap_or_else(|e| {
        eprintln!("zygote constant pack: a section not appended, each process maps it itself: {e}");
        None
    })
}

enum MappedSlice {
    Mmap { mmap: memmap2::Mmap, prefix: usize, len: usize },
    Arena(&'static [u8]),
}

impl MappedSlice {
    #[inline]
    fn data(&self) -> &[u8] {
        match self {
            Self::Mmap { mmap, prefix, len } => &mmap[*prefix..*prefix + *len],
            Self::Arena(bytes) => bytes,
        }
    }

    fn release_pages(&self) {
        match self {
            Self::Mmap { mmap, .. } => { let _ = crate::expr::release_mmap_pages(mmap); }
            Self::Arena(bytes) => lean_rt::region::release_arena_slice(bytes),
        }
    }
}

fn map_const_slice(file: &std::fs::File, offset: usize, len: usize) -> std::io::Result<MappedSlice> {
    assert!(len > 0, "empty constants section");
    if leap_sys::allocator::in_module_thread() {
        return Ok(MappedSlice::Arena(lean_rt::region::map_module_slice(file, offset, len)?));
    }
    if let Some(bytes) = zygote_const_append(file, offset, len) {
        return Ok(MappedSlice::Arena(bytes));
    }
    let (mmap, prefix) = crate::artifact::map_immutable_range(file, offset, len)?;
    let _ = mmap.advise(memmap2::Advice::Random);
    Ok(MappedSlice::Mmap { mmap, prefix, len })
}

enum MappedBacking {
    Eager(MappedSlice),
    Deferred {
        path: std::path::PathBuf,
        offset: usize,
        len: usize,
        slice: OnceLock<MappedSlice>,
    },
}

/// Process-wide table interning artifact hashes to compact `u32` ids for [`MappedModule`] and lazy expression roots.
const ARTIFACT_TABLE_CHUNK: usize = 32;

struct ArtifactTable {
    base_hashes: Option<&'static [crate::artifact::Hash]>,
    chunks: Vec<&'static [crate::artifact::Hash]>,
    chunks_epoch: u64,
    tail: Vec<crate::artifact::Hash>,
    base_by_hash: Option<&'static rustc_hash::FxHashMap<crate::artifact::Hash, u32>>,
    /// Three inline published tiers (`[0]=big`, `[1]=mid`, `[2]=small`), capping lookups at 3 probes.
    pub_by_hash: [Option<&'static rustc_hash::FxHashMap<crate::artifact::Hash, u32>>; 3],
    by_hash: rustc_hash::FxHashMap<crate::artifact::Hash, u32>,
    epoch: u64,
}

impl ArtifactTable {
    fn len(&self) -> usize {
        self.base_hashes.map_or(0, <[crate::artifact::Hash]>::len)
            + self.chunks.len() * ARTIFACT_TABLE_CHUNK
            + self.tail.len()
    }

    fn get_hash(&self, id: usize) -> crate::artifact::Hash {
        let base_len = self.base_hashes.map_or(0, <[crate::artifact::Hash]>::len);
        if id < base_len {
            return self.base_hashes.unwrap()[id];
        }
        let off = id - base_len;
        let chunk = off / ARTIFACT_TABLE_CHUNK;
        let idx = off % ARTIFACT_TABLE_CHUNK;
        if chunk < self.chunks.len() {
            self.chunks[chunk][idx]
        } else {
            self.tail[idx]
        }
    }

    fn get_id(&self, hash: &crate::artifact::Hash) -> Option<u32> {
        if let Some(&id) = self.by_hash.get(hash) {
            return Some(id);
        }
        for layer in self.pub_by_hash.into_iter().flatten() {
            if let Some(&id) = layer.get(hash) {
                return Some(id);
            }
        }
        self.base_by_hash.and_then(|b| b.get(hash).copied())
    }

    fn ensure_epoch(&mut self) {
        const SMALL_CAP: usize = 64;
        #[inline]
        fn mid_cap(big_len: usize) -> usize {
            512usize.max(big_len.isqrt().saturating_mul(4))
        }
        fn retire_map(m: &'static rustc_hash::FxHashMap<crate::artifact::Hash, u32>) {
            if let Some((k, _)) = m.iter().next() {
                crate::shared::retire_published_generation(
                    k as *const crate::artifact::Hash as usize,
                    m.capacity() * std::mem::size_of::<(crate::artifact::Hash, u32)>(),
                    true,
                );
            }
            crate::shared::retire_published_generation(
                m as *const rustc_hash::FxHashMap<crate::artifact::Hash, u32> as usize,
                std::mem::size_of::<rustc_hash::FxHashMap<crate::artifact::Hash, u32>>(),
                true,
            );
        }
        if leap_sys::allocator::zygote_routing() {
            let cur = leap_sys::allocator::publish_epoch();
            if self.epoch < cur {
                if self.tail.capacity() > 0 {
                    let fresh = {
                        let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                        self.tail.clone()
                    };
                    let old = std::mem::replace(&mut self.tail, fresh);
                    crate::shared::retire_published_slice(&old, true);
                    std::mem::forget(old);
                }
                if !self.by_hash.is_empty() {
                    let old_m = std::mem::take(&mut self.by_hash);
                    let [big, mid, small] = self.pub_by_hash;
                    let s_total = old_m.len() + small.map_or(0, rustc_hash::FxHashMap::len);
                    if small.is_none() && old_m.len() <= SMALL_CAP {
                        let boxed: &'static rustc_hash::FxHashMap<crate::artifact::Hash, u32> = {
                            let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                            Box::leak(Box::new(old_m))
                        };
                        self.pub_by_hash[2] = Some(boxed);
                    } else {
                        let (target_tier, total, merge_mid, merge_big) = if s_total <= SMALL_CAP {
                            (2usize, s_total, false, false)
                        } else {
                            let m_total = s_total + mid.map_or(0, rustc_hash::FxHashMap::len);
                            if m_total <= mid_cap(big.map_or(0, rustc_hash::FxHashMap::len)) {
                                (1usize, m_total, true, false)
                            } else {
                                (0usize, m_total + big.map_or(0, rustc_hash::FxHashMap::len), true, true)
                            }
                        };
                        let mut merged = {
                            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                            rustc_hash::FxHashMap::with_capacity_and_hasher(total, Default::default())
                        };
                        if merge_big && let Some(t) = big {
                            for (&k, &v) in t { merged.insert(k, v); }
                        }
                        if merge_mid && let Some(t) = mid {
                            for (&k, &v) in t { merged.insert(k, v); }
                        }
                        if let Some(t) = small {
                            for (&k, &v) in t { merged.insert(k, v); }
                        }
                        for (&k, &v) in &old_m { merged.insert(k, v); }
                        let old_m_ptr = old_m.iter().next().map_or(0, |(k, _)| k as *const crate::artifact::Hash as usize);
                        let old_m_bytes = old_m.capacity() * std::mem::size_of::<(crate::artifact::Hash, u32)>();
                        std::mem::forget(old_m);
                        let boxed: &'static rustc_hash::FxHashMap<crate::artifact::Hash, u32> = {
                            let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                            Box::leak(Box::new(merged))
                        };
                        match target_tier {
                            2 => self.pub_by_hash[2] = Some(boxed),
                            1 => {
                                self.pub_by_hash[1] = Some(boxed);
                                self.pub_by_hash[2] = None;
                            }
                            _ => {
                                self.pub_by_hash[0] = Some(boxed);
                                self.pub_by_hash[1] = None;
                                self.pub_by_hash[2] = None;
                            }
                        }
                        if old_m_ptr != 0 {
                            crate::shared::retire_published_generation(old_m_ptr, old_m_bytes, true);
                        }
                        if let Some(t) = small { retire_map(t); }
                        if merge_mid && let Some(t) = mid { retire_map(t); }
                        if merge_big && let Some(t) = big { retire_map(t); }
                    }
                } else if self.by_hash.capacity() > 0 {
                    let old = std::mem::take(&mut self.by_hash);
                    std::mem::forget(old);
                }
                self.epoch = cur;
            }
        }
    }
}

fn artifact_table() -> &'static std::sync::Mutex<ArtifactTable> {
    static TABLE: OnceLock<std::sync::Mutex<ArtifactTable>> = OnceLock::new();
    TABLE.get_or_init(|| std::sync::Mutex::new(ArtifactTable {
        base_hashes: None,
        chunks: Vec::new(),
        chunks_epoch: 0,
        tail: Vec::new(),
        base_by_hash: None,
        pub_by_hash: [None; 3],
        by_hash: Default::default(),
        epoch: 0,
    }))
}

fn intern_artifact(hash: crate::artifact::Hash) -> u32 {
    let mut t = artifact_table().lock().expect("artifact table");
    if let Some(id) = t.get_id(&hash) {
        return id;
    }
    let _host = leap_sys::allocator::enter_process_heap();
    let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
    t.ensure_epoch();
    let id = u32::try_from(t.len()).expect("artifact table overflow");
    {
        let _eph = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_ephemeral);
        t.tail.push(hash);
    }
    if t.tail.len() == ARTIFACT_TABLE_CHUNK {
        let full = std::mem::take(&mut t.tail);
        let frozen_chunk: &'static [crate::artifact::Hash] = if leap_sys::allocator::zygote_routing() {
            let copied = {
                let _dense = leap_sys::allocator::enter_zygote_dense();
                full.as_slice().to_vec().into_boxed_slice()
            };
            crate::shared::retire_published_slice(&full, true);
            std::mem::forget(full);
            Box::leak(copied)
        } else {
            Box::leak(full.into_boxed_slice())
        };
        if leap_sys::allocator::zygote_routing() {
            let cur = leap_sys::allocator::publish_epoch();
            if t.chunks_epoch < cur {
                if t.chunks.capacity() > 0 {
                    let fresh = {
                        let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                        t.chunks.clone()
                    };
                    let old = std::mem::replace(&mut t.chunks, fresh);
                    crate::shared::retire_published_slice(&old, true);
                    std::mem::forget(old);
                }
                t.chunks_epoch = cur;
            }
        }
        let _eph = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_ephemeral);
        t.chunks.push(frozen_chunk);
    }
    {
        let _ded = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dedicated_pages);
        t.by_hash.insert(hash, id);
    }
    id
}

pub(crate) fn artifact_hash(id: u32) -> crate::artifact::Hash {
    artifact_table().lock().expect("artifact table").get_hash(id as usize)
}

pub(crate) fn reseat_artifact_table() {
    let mut t = artifact_table().lock().expect("artifact table");
    let total = t.len();
    let mut flat = Vec::with_capacity(total);
    for i in 0..total {
        flat.push(t.get_hash(i));
    }
    let mut flat_map = rustc_hash::FxHashMap::with_capacity_and_hasher(total, Default::default());
    for (i, &h) in flat.iter().enumerate() {
        flat_map.insert(h, i as u32);
    }
    t.base_hashes = if flat.is_empty() { None } else { Some(Box::leak(flat.into_boxed_slice())) };
    t.base_by_hash = if flat_map.is_empty() { None } else { Some(Box::leak(Box::new(flat_map))) };
    t.pub_by_hash = [None; 3];
    let old = (
        std::mem::take(&mut t.chunks),
        std::mem::take(&mut t.tail),
        std::mem::take(&mut t.by_hash),
    );
    std::mem::forget(old);
    t.epoch = leap_sys::allocator::publish_epoch();
}

pub(crate) fn layer_artifact_table_for_lane() {
    let mut t = artifact_table().lock().expect("artifact table");
    let fresh_chunks = t.chunks.clone();
    let fresh_tail = t.tail.clone();
    let fresh_map = t.by_hash.clone();
    let old = (
        std::mem::replace(&mut t.chunks, fresh_chunks),
        std::mem::replace(&mut t.tail, fresh_tail),
        std::mem::replace(&mut t.by_hash, fresh_map),
    );
    std::mem::forget(old);
    t.epoch = 0;
}

/// A mapped artifact's `Section::Constants`, held for on-demand constant, `wf`, `structural`, and proof decoding.
type LaneMemos = std::cell::RefCell<rustc_hash::FxHashMap<u32, Box<crate::build::const_section::DecodeMemo>>>;

thread_local! {
    static LANE_MAPPED_FROZEN: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static LANE_MAPPED_SLICES: std::cell::RefCell<rustc_hash::FxHashMap<usize, &'static MappedSlice>> = std::cell::RefCell::new(rustc_hash::FxHashMap::default());
    static LANE_MAPPED_LAYOUTS: std::cell::RefCell<rustc_hash::FxHashMap<usize, crate::build::const_section::ConstSectionLayout>> = std::cell::RefCell::new(rustc_hash::FxHashMap::default());
}

/// Touch lazy TLS destructors in the zygote before `fork()` so forked lanes do not call
/// `__cxa_thread_atexit_impl` on first use.
pub fn touch_tls() {
    LANE_MAPPED_SLICES.with(|_| {});
    LANE_MAPPED_LAYOUTS.with(|_| {});
}

static THREADS_SHARED_LAYOUTS: OnceLock<std::sync::RwLock<rustc_hash::FxHashMap<([u8; 32], usize, usize), crate::build::const_section::ConstSectionLayout>>> =
    OnceLock::new();

/// Drop module-thread mapped-section tables before unmapping the module's file mappings.
pub(crate) fn clear_module_mapped_tls() {
    LANE_MAPPED_SLICES.with(|m| m.borrow_mut().clear());
    LANE_MAPPED_LAYOUTS.with(|m| m.borrow_mut().clear());
    LANE_MAPPED_FROZEN.with(|f| f.set(false));
}

/// Clear shared constant-section layout cache at build end in threaded mode.
pub(crate) fn drain_shared_const_layouts() {
    if let Some(table) = THREADS_SHARED_LAYOUTS.get() {
        let _host = leap_sys::allocator::enter_process_heap();
        table.write().unwrap_or_else(|e| e.into_inner()).clear();
    }
}

pub struct MappedModule {
    backing: MappedBacking,
    /// The hash naming the artifact the section is part of.
    artifact: crate::artifact::Hash,
    /// Compact process-wide id for `artifact` (shared with lazy expression roots).
    artifact_id: u32,
    /// Validated `ConstSection` header offsets, parsed once on first access.
    layout: OnceLock<crate::build::const_section::ConstSectionLayout>,
    /// Per-module decode memo in this process (lane), allocated on first constant decode.
    memo: std::cell::RefCell<Option<Box<crate::build::const_section::DecodeMemo>>>,
}

impl MappedModule {
    /// Map `Section::Constants` (`offset..offset+len`) from `file` with `MADV_RANDOM` so sparse lookups do not
    /// trigger sequential readahead of unused constants or theorem proofs.
    pub fn open(file: &std::fs::File, offset: usize, len: usize, artifact: crate::artifact::Hash) -> std::io::Result<Self> {
        Ok(Self {
            backing: MappedBacking::Eager(map_const_slice(file, offset, len)?),
            artifact,
            artifact_id: intern_artifact(artifact),
            layout: OnceLock::new(),
            memo: std::cell::RefCell::new(None),
        })
    }

    /// Defer opening and mapping `Section::Constants` at `path[offset..offset+len]` until the first constant, proof,
    /// `wf`, or `structural` lookup in this module (holds zero file descriptors and zero mappings when unused).
    pub fn deferred(path: std::path::PathBuf, offset: usize, len: usize, artifact: crate::artifact::Hash) -> Self {
        Self {
            backing: MappedBacking::Deferred { path, offset, len, slice: OnceLock::new() },
            artifact,
            artifact_id: intern_artifact(artifact),
            layout: OnceLock::new(),
            memo: std::cell::RefCell::new(None),
        }
    }

    fn data(&self) -> &[u8] {
        match &self.backing {
            MappedBacking::Eager(s) => s.data(),
            MappedBacking::Deferred { path, offset, len, slice } => {
                if let Some(s) = slice.get() {
                    return s.data();
                }
                if LANE_MAPPED_FROZEN.with(|f| f.get()) {
                    let key = self as *const Self as usize;
                    let s: &'static MappedSlice = LANE_MAPPED_SLICES.with(|m| {
                        let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                        let mut m = m.borrow_mut();
                        *m.entry(key).or_insert_with(|| {
                            let mapped = if leap_sys::allocator::in_module_thread() {
                                let bytes = leap_sys::mmap::map_shared_file_slice((self.artifact, *offset, *len), path, *offset, *len, 4096)
                                    .unwrap_or_else(|e| panic!("map lazy dependency artifact {}: {e}", path.display()));
                                MappedSlice::Arena(bytes)
                            } else {
                                let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("open lazy dependency artifact {}: {e}", path.display()));
                                map_const_slice(&file, *offset, *len).unwrap_or_else(|e| panic!("map lazy dependency artifact {}: {e}", path.display()))
                            };
                            Box::leak(Box::new(mapped))
                        })
                    });
                    return s.data();
                }
                assert!(!leap_sys::allocator::in_module_thread(), "MappedModule::data wrote shared OnceLock from a module thread");
                slice.get_or_init(|| {
                    let file = std::fs::File::open(path).unwrap_or_else(|e| panic!("open lazy dependency artifact {}: {e}", path.display()));
                    map_const_slice(&file, *offset, *len).unwrap_or_else(|e| panic!("map lazy dependency artifact {}: {e}", path.display()))
                }).data()
            }
        }
    }

    /// Release clean mapped `Section::Constants` pages from this process's page tables (`MADV_DONTNEED`).
    pub(crate) fn release_pages(&self, skip_arena: bool) {
        let slice = match &self.backing {
            MappedBacking::Eager(s) => Some(s),
            MappedBacking::Deferred { slice, .. } => slice.get(),
        };
        if let Some(s) = slice {
            if skip_arena && matches!(s, MappedSlice::Arena(_)) {
                return;
            }
            s.release_pages();
        }
    }

    pub(crate) fn section(&self) -> crate::build::const_section::ConstSection<'_> {
        let data = self.data();
        let layout = if let Some(&l) = self.layout.get() {
            l
        } else if LANE_MAPPED_FROZEN.with(|f| f.get()) {
            let key = self as *const Self as usize;
            LANE_MAPPED_LAYOUTS.with(|m| {
                let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                *m.borrow_mut().entry(key).or_insert_with(|| {
                    if leap_sys::allocator::in_module_thread() {
                        if let MappedBacking::Deferred { offset, len, .. } = &self.backing {
                            let skey = (self.artifact, *offset, *len);
                            let table = THREADS_SHARED_LAYOUTS.get_or_init(|| {
                                let _host = leap_sys::allocator::enter_process_heap();
                                std::sync::RwLock::new(rustc_hash::FxHashMap::default())
                            });
                            if let Some(&cached) = table.read().unwrap_or_else(|e| e.into_inner()).get(&skey) {
                                return cached;
                            }
                            let parsed = crate::build::const_section::ConstSectionLayout::parse(data).expect("mapped constants section");
                            let _host = leap_sys::allocator::enter_process_heap();
                            table.write().unwrap_or_else(|e| e.into_inner()).insert(skey, parsed);
                            return parsed;
                        }
                    }
                    crate::build::const_section::ConstSectionLayout::parse(data).expect("mapped constants section")
                })
            })
        } else {
            assert!(!leap_sys::allocator::in_module_thread(), "MappedModule::section wrote shared OnceLock from a module thread");
            *self.layout.get_or_init(|| {
                crate::build::const_section::ConstSectionLayout::parse(data).expect("mapped constants section")
            })
        };
        crate::build::const_section::ConstSection::from_layout(data, layout)
    }

    fn kind_tag(&self, const_idx: u32) -> u8 {
        self.section().kind_tag(const_idx as usize)
    }

    /// The hash naming the artifact the section is part of.
    pub fn artifact(&self) -> &crate::artifact::Hash {
        &self.artifact
    }

    /// Compact process-wide id for [`MappedModule::artifact`].
    #[inline]
    pub fn artifact_id(&self) -> u32 {
        self.artifact_id
    }

    #[inline]
    fn with_memo<R>(
        &self,
        mod_idx: u32,
        lane_memos: Option<&LaneMemos>,
        f: impl FnOnce(&mut crate::build::const_section::DecodeMemo) -> R,
    ) -> R {
        if let Some(map) = lane_memos {
            let mut map = map.borrow_mut();
            let memo = {
                let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                map.entry(mod_idx).or_insert_with(|| Box::new(crate::build::const_section::DecodeMemo::default()))
            };
            return f(memo);
        }
        let mut guard = self.memo.borrow_mut();
        let memo = guard.get_or_insert_with(|| Box::new(crate::build::const_section::DecodeMemo::default()));
        f(memo)
    }

    /// Constant `const_idx` with its definition's or opaque's value left to its node, and unless `typed` its type too
    /// ([`crate::build::const_section::ConstSection::decode_const_shell`]): nothing of it is kept here.
    fn decode_const_shell(&self, mod_idx: u32, const_idx: u32, typed: bool, st: &Store, lane_memos: Option<&LaneMemos>) -> (Const, Option<u32>) {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_const_shell(const_idx as usize, Some(mod_idx), typed, &mut sink, memo)
        })
    }

    /// Constant `const_idx` without decoding its type or definition/opaque value, returning their artifact node ids.
    fn decode_lazy_shell(&self, mod_idx: u32, const_idx: u32, st: &Store, lane_memos: Option<&LaneMemos>) -> (Const, u32, Option<u32>) {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_lazy_shell(const_idx as usize, Some(mod_idx), &mut sink, memo)
        })
    }

    fn decode_const(&self, mod_idx: u32, const_idx: u32, st: &Store, lane_memos: Option<&LaneMemos>) -> Const {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_const(const_idx as usize, Some(mod_idx), &mut sink, memo)
        })
    }

    fn decode_expr(&self, mod_idx: u32, node_idx: u32, st: &Store, lane_memos: Option<&LaneMemos>) -> Expr {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_expr(node_idx, &mut sink, memo)
        })
    }

    fn decode_wf(&self, mod_idx: u32, wf_idx: u32, module: u32, st: &Store, lane_memos: Option<&LaneMemos>) -> WfEqnInfo {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_wf(wf_idx as usize, module, &mut sink, memo).1
        })
    }

    fn decode_structural(&self, mod_idx: u32, struct_idx: u32, module: u32, st: &Store, lane_memos: Option<&LaneMemos>) -> StructuralEqnInfo {
        let sec = self.section();
        self.with_memo(mod_idx, lane_memos, |memo| {
            let mut sink = crate::build::const_section::SharedStoreSink { st };
            sec.decode_structural(struct_idx as usize, module, &mut sink, memo).1
        })
    }
}

/// A lazy artifact-backed `WfEqnInfo`, decoded on first lookup in a lane.
#[derive(Clone, Debug)]
pub struct LazyWf {
    source: (u32, u32, u32),
    decoded: OnceLock<Box<WfEqnInfo>>,
}

/// A lazy artifact-backed `StructuralEqnInfo`, decoded on first lookup in a lane.
#[derive(Clone, Debug)]
pub struct LazyStructural {
    source: (u32, u32, u32),
    decoded: OnceLock<Box<StructuralEqnInfo>>,
}

const CONSTANT_CHUNK: usize = 256;
const CONSTANT_BLOCK_SHIFT: usize = 6;
const CONSTANT_BLOCK_LEN: usize = 1 << CONSTANT_BLOCK_SHIFT;
const CONSTANT_BLOCK_MASK: usize = CONSTANT_BLOCK_LEN - 1;

#[derive(Clone, Debug)]
enum ConstEntry {
    Owned(Box<Const>),
    Static(&'static Const),
}

impl ConstEntry {
    fn new(constant: Const) -> Self {
        if leap_sys::allocator::zygote_routing() {
            let _dense = leap_sys::allocator::enter_zygote_dense();
            Self::Static(Box::leak(Box::new(constant)))
        } else {
            Self::Owned(Box::new(constant))
        }
    }
    #[inline]
    fn as_ref(&self) -> &Const {
        match self {
            Self::Owned(b) => b,
            Self::Static(r) => r,
        }
    }
}

impl std::ops::Deref for ConstEntry {
    type Target = Const;
    #[inline]
    fn deref(&self) -> &Const {
        self.as_ref()
    }
}

#[derive(Clone)]
enum ConstChunk {
    Live(Arc<[OnceLock<ConstEntry>]>),
    Frozen(&'static [OnceLock<ConstEntry>]),
    /// Publisher-side partial chunk allocated in `pub_ded`; retired when replaced on the next epoch or frozen to `pub_dense`.
    Pub(&'static [OnceLock<ConstEntry>]),
}

impl std::ops::Deref for ConstChunk {
    type Target = [OnceLock<ConstEntry>];
    #[inline]
    fn deref(&self) -> &[OnceLock<ConstEntry>] {
        match self {
            Self::Live(a) => a,
            Self::Frozen(s) | Self::Pub(s) => s,
        }
    }
}

#[derive(Clone)]
enum ConstBlock {
    Live(Arc<[OnceLock<ConstChunk>]>),
    Frozen(&'static [OnceLock<ConstChunk>]),
}

impl std::ops::Deref for ConstBlock {
    type Target = [OnceLock<ConstChunk>];
    #[inline]
    fn deref(&self) -> &[OnceLock<ConstChunk>] {
        match self {
            Self::Live(a) => a,
            Self::Frozen(s) => s,
        }
    }
}

/// 2-level constant chunk directory: full 64-chunk blocks stay frozen (`&'static`), so epoch
/// transitions copy at most `< 64` tail slots (~2 KiB) instead of the entire 2,300+ slot vector.
#[derive(Clone, Default)]
struct ConstantPrefix {
    blocks: Vec<ConstBlock>,
    tail: Arc<Vec<OnceLock<ConstChunk>>>,
    len: usize,
    frozen_tail: usize,
}

impl ConstantPrefix {
    fn alloc_chunk() -> ConstChunk {
        if leap_sys::allocator::zygote_routing() {
            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
            let v: Vec<OnceLock<ConstEntry>> = (0..CONSTANT_CHUNK).map(|_| OnceLock::new()).collect();
            ConstChunk::Pub(Box::leak(v.into_boxed_slice()))
        } else {
            ConstChunk::Live((0..CONSTANT_CHUNK).map(|_| OnceLock::new()).collect::<Vec<_>>().into())
        }
    }
    #[inline]
    fn chunk_cell(&self, chunk_idx: usize) -> &OnceLock<ConstChunk> {
        let blk = chunk_idx >> CONSTANT_BLOCK_SHIFT;
        let off = chunk_idx & CONSTANT_BLOCK_MASK;
        if blk < self.blocks.len() {
            &self.blocks[blk][off]
        } else {
            &self.tail[off]
        }
    }
    #[inline]
    fn get_slot(&self, index: usize) -> Option<&OnceLock<ConstEntry>> {
        assert!(index < self.len, "constant outside the published prefix");
        let chunk = self.chunk_cell(index / CONSTANT_CHUNK).get()?;
        Some(&chunk[index % CONSTANT_CHUNK])
    }
    #[inline]
    fn slot(&self, index: usize) -> &OnceLock<ConstEntry> {
        assert!(index < self.len, "constant outside the published prefix");
        let chunk = self.chunk_cell(index / CONSTANT_CHUNK).get_or_init(Self::alloc_chunk);
        &chunk[index % CONSTANT_CHUNK]
    }
    #[inline]
    fn at(&self, index: usize) -> &Const {
        self.get_slot(index).and_then(|s| s.get()).expect("published constant")
    }
    fn push_chunk_slot(&mut self) {
        if self.tail.len() == CONSTANT_BLOCK_LEN {
            let mut old_tail = std::mem::take(&mut self.tail);
            let mut cells: Vec<OnceLock<ConstChunk>> = Vec::with_capacity(CONSTANT_BLOCK_LEN);
            if let Some(vec) = Arc::get_mut(&mut old_tail) {
                cells.append(vec);
            } else {
                for cell in old_tail.iter() {
                    let next = OnceLock::new();
                    if let Some(chunk) = cell.get() {
                        let _ = next.set(chunk.clone());
                    }
                    cells.push(next);
                }
            }
            for cell in &mut cells {
                match cell.get() {
                    Some(ConstChunk::Live(a)) => {
                        let leaked: &'static Arc<[OnceLock<ConstEntry>]> = Box::leak(Box::new(Arc::clone(a)));
                        *cell = OnceLock::from(ConstChunk::Frozen(&leaked[..]));
                    }
                    Some(ConstChunk::Pub(s)) => {
                        let old_slice = *s;
                        let dense: &'static [OnceLock<ConstEntry>] = {
                            let _dense = leap_sys::allocator::enter_zygote_dense();
                            let v: Vec<OnceLock<ConstEntry>> = old_slice.iter().map(|slot| {
                                let out = OnceLock::new();
                                if let Some(c) = slot.get() {
                                    let _ = out.set(c.clone());
                                }
                                out
                            }).collect();
                            Box::leak(v.into_boxed_slice())
                        };
                        *cell = OnceLock::from(ConstChunk::Frozen(dense));
                        leap_sys::allocator::retire_published_generation(
                            old_slice.as_ptr() as usize,
                            std::mem::size_of_val(old_slice),
                            true,
                        );
                    }
                    _ => {}
                }
            }
            let block = if leap_sys::allocator::zygote_routing() || crate::shared::in_zygote_mode() {
                let _dense = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dense);
                let leaked: &'static [OnceLock<ConstChunk>] = Box::leak(cells.into_boxed_slice());
                ConstBlock::Frozen(leaked)
            } else {
                ConstBlock::Live(cells.into())
            };
            {
                let _ded = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dedicated_pages);
                self.blocks.push(block);
            }
            self.frozen_tail = 0;
        }
        let _ded = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dedicated_pages);
        Arc::make_mut(&mut self.tail).push(OnceLock::new());
    }
    fn iter_chunk_cells(&self) -> impl Iterator<Item = &OnceLock<ConstChunk>> {
        self.blocks.iter().flat_map(|b| b.iter()).chain(self.tail.iter())
    }
    fn freeze_for_fork(&mut self) {
        for block in &mut self.blocks {
            if let ConstBlock::Live(a) = block {
                let leaked: &'static Arc<[OnceLock<ConstChunk>]> = Box::leak(Box::new(Arc::clone(a)));
                *block = ConstBlock::Frozen(&leaked[..]);
            }
        }
        let start = self.frozen_tail.min(self.tail.len());
        let full_chunks = self.len / CONSTANT_CHUNK;
        let base_chunk = self.blocks.len() << CONSTANT_BLOCK_SHIFT;
        let has_work = self.tail[start..].iter().enumerate().any(|(i, c)| {
            match c.get() {
                Some(ConstChunk::Live(_)) => true,
                Some(ConstChunk::Pub(_)) => base_chunk + start + i < full_chunks,
                _ => false,
            }
        });
        if has_work {
            let tail = Arc::make_mut(&mut self.tail);
            for (i, cell) in tail[start..].iter_mut().enumerate() {
                match cell.get() {
                    Some(ConstChunk::Live(a)) => {
                        let leaked: &'static Arc<[OnceLock<ConstEntry>]> = Box::leak(Box::new(Arc::clone(a)));
                        *cell = OnceLock::from(ConstChunk::Frozen(&leaked[..]));
                    }
                    Some(ConstChunk::Pub(s)) if base_chunk + start + i < full_chunks => {
                        let old_slice = *s;
                        let dense: &'static [OnceLock<ConstEntry>] = {
                            let _dense = leap_sys::allocator::enter_zygote_dense();
                            let v: Vec<OnceLock<ConstEntry>> = old_slice.iter().map(|slot| {
                                let out = OnceLock::new();
                                if let Some(c) = slot.get() {
                                    let _ = out.set(c.clone());
                                }
                                out
                            }).collect();
                            Box::leak(v.into_boxed_slice())
                        };
                        *cell = OnceLock::from(ConstChunk::Frozen(dense));
                        leap_sys::allocator::retire_published_generation(
                            old_slice.as_ptr() as usize,
                            std::mem::size_of_val(old_slice),
                            true,
                        );
                    }
                    _ => {}
                }
            }
        }
        while self.frozen_tail < self.tail.len() && matches!(self.tail[self.frozen_tail].get(), Some(ConstChunk::Frozen(_))) {
            self.frozen_tail += 1;
        }
    }
    fn layer_for_lane(&mut self) {
        if leap_sys::allocator::zygote_routing() {
            let (fresh, retired_partial) = self.lane_copy_pub();
            let old = std::mem::replace(self, fresh);
            let old_blocks_ptr = old.blocks.as_ptr() as usize;
            let old_blocks_bytes = old.blocks.capacity() * std::mem::size_of::<ConstBlock>();
            let old_tail_ptr = old.tail.as_ptr() as usize;
            let old_tail_bytes = old.tail.capacity() * std::mem::size_of::<OnceLock<ConstChunk>>();
            std::mem::forget(old);
            if old_blocks_bytes > 0 {
                leap_sys::allocator::retire_published_generation(old_blocks_ptr, old_blocks_bytes, true);
            }
            if old_tail_bytes > 0 {
                leap_sys::allocator::retire_published_generation(old_tail_ptr, old_tail_bytes, true);
            }
            if let Some((ptr, bytes)) = retired_partial {
                leap_sys::allocator::retire_published_generation(ptr, bytes, true);
            }
            return;
        }
        let fresh = self.lane_copy();
        std::mem::forget(std::mem::replace(self, fresh));
    }
    /// Publisher-side epoch copy: places retired `blocks`, `tail` `Vec` buffers, and any partial
    /// `ConstChunk::Pub` slice in `pub_ded`, while shallow-cloning `ConstEntry::Static` pointers so
    /// no `Const` is ever deep-cloned and every replaced partial chunk is retired on the next epoch.
    fn lane_copy_pub(&self) -> (Self, Option<(usize, usize)>) {
        let mut blocks = {
            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
            Vec::with_capacity(self.blocks.len())
        };
        blocks.extend(self.blocks.iter().cloned());
        let mut frozen_tail = self.frozen_tail;
        let mut fresh_tail: Vec<OnceLock<ConstChunk>> = {
            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
            Vec::with_capacity(self.tail.len())
        };
        for cell in self.tail.iter() {
            let next = OnceLock::new();
            if let Some(chunk) = cell.get() {
                let _ = next.set(chunk.clone());
            }
            fresh_tail.push(next);
        }
        let mut retired_partial = None;
        let rem = self.len % CONSTANT_CHUNK;
        if rem > 0 {
            let last_chunk = self.len / CONSTANT_CHUNK;
            let blk = last_chunk >> CONSTANT_BLOCK_SHIFT;
            let off = last_chunk & CONSTANT_BLOCK_MASK;
            if blk == blocks.len() && let Some(old_chunk) = fresh_tail[off].get() {
                if let ConstChunk::Pub(s) = old_chunk {
                    retired_partial = Some((s.as_ptr() as usize, std::mem::size_of_val(*s)));
                }
                let new_slice: &'static [OnceLock<ConstEntry>] = {
                    let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                    let v: Vec<OnceLock<ConstEntry>> = (0..CONSTANT_CHUNK).map(|i| {
                        let slot = OnceLock::new();
                        if i < rem && let Some(c) = old_chunk[i].get() {
                            let _ = slot.set(c.clone());
                        }
                        slot
                    }).collect();
                    Box::leak(v.into_boxed_slice())
                };
                fresh_tail[off] = OnceLock::from(ConstChunk::Pub(new_slice));
                frozen_tail = frozen_tail.min(off);
            }
        }
        let tail = {
            let _dense = leap_sys::allocator::enter_zygote_dense();
            Arc::new(fresh_tail)
        };
        (Self { blocks, tail, len: self.len, frozen_tail }, retired_partial)
    }
    /// A prefix of its own over this one's constants: the blocks and chunks shared, the last partial chunk copied.
    fn lane_copy(&self) -> Self {
        let blocks = self.blocks.clone();
        let mut frozen_tail = self.frozen_tail;
        let mut fresh_tail: Vec<OnceLock<ConstChunk>> = self.tail.iter().map(|cell| {
            let next = OnceLock::new();
            if let Some(chunk) = cell.get() {
                // A live chunk's clone is an atomic count write on the publisher's allocation, to become a &'static borrow with the read-only base.
                let _ = next.set(chunk.clone());
            }
            next
        }).collect();
        let rem = self.len % CONSTANT_CHUNK;
        if rem > 0 {
            let last_chunk = self.len / CONSTANT_CHUNK;
            let blk = last_chunk >> CONSTANT_BLOCK_SHIFT;
            let off = last_chunk & CONSTANT_BLOCK_MASK;
            if blk == blocks.len() && let Some(old_chunk) = fresh_tail[off].get() {
                let new_chunk: Arc<[OnceLock<ConstEntry>]> = (0..CONSTANT_CHUNK).map(|i| {
                    let slot = OnceLock::new();
                    if i < rem && let Some(c) = old_chunk[i].get() {
                        let _ = slot.set(c.clone());
                    }
                    slot
                }).collect::<Vec<_>>().into();
                fresh_tail[off] = OnceLock::from(ConstChunk::Live(new_chunk));
                frozen_tail = frozen_tail.min(off);
            }
        }
        Self { blocks, tail: Arc::new(fresh_tail), len: self.len, frozen_tail }
    }
}

const LOCAL_META_CHUNK: usize = 256;
const LOCAL_META_MOD_MASK: u32 = 0x00FF_FFFF;
const LOCAL_META_EAGER_MOD: u32 = LOCAL_META_MOD_MASK;
const LOCAL_META_WIDE_LPARAMS: u32 = 0xFF;

#[derive(Clone, Copy)]
struct LocalMeta {
    name: Name,
    /// `const_idx` when lazy; `0` when eager.
    const_idx: u32,
    /// Low 24 bits: `mapped_mod_idx` (`LOCAL_META_EAGER_MOD` when eager).
    /// High 8 bits: `lparams` (`LOCAL_META_WIDE_LPARAMS` when escaped to `wide_lparams`).
    mod_and_lparams: u32,
}

impl LocalMeta {
    #[inline]
    fn new(name: Name, mod_idx: u32, const_idx: u32, lparams: u32) -> (Self, bool) {
        assert!(mod_idx <= LOCAL_META_MOD_MASK, "mapped module index {mod_idx} exceeds 24-bit LocalMeta limit");
        let wide = lparams >= LOCAL_META_WIDE_LPARAMS;
        let lp = if wide { LOCAL_META_WIDE_LPARAMS } else { lparams };
        (Self { name, const_idx, mod_and_lparams: mod_idx | (lp << 24) }, wide)
    }

    #[inline]
    fn source(self) -> (u32, u32) {
        let mod_idx = self.mod_and_lparams & LOCAL_META_MOD_MASK;
        (if mod_idx == LOCAL_META_EAGER_MOD { u32::MAX } else { mod_idx }, self.const_idx)
    }

    #[inline]
    fn inline_lparams(self) -> u32 {
        self.mod_and_lparams >> 24
    }
}

#[derive(Default)]
struct LocalConstants {
    prefix: ConstantPrefix,
    /// Fixed-size 64-entry persistent chunks of packed 12-byte `LocalMeta` records (zero-copy across forks and epochs).
    meta: crate::shared::AppendVec<LocalMeta>,
    wide_lparams: crate::shared::FrozenMap<usize, u32>,
    epoch: u64,
}

impl LocalConstants {
    fn freeze_for_fork(&mut self) {
        self.prefix.freeze_for_fork();
        self.meta.freeze();
        self.wide_lparams.freeze();
        self.wide_lparams.enable_reclaim();
    }

    fn freeze_incremental(&mut self) {
        self.prefix.freeze_for_fork();
        self.meta.layer_for_lane();
        self.wide_lparams.layer_for_lane();
    }

    fn layer_for_lane(&mut self) {
        self.prefix.layer_for_lane();
        self.meta.layer_for_lane();
        self.wide_lparams.layer_for_lane();
        self.epoch = leap_sys::allocator::publish_epoch();
    }

    fn view(sealed: &'static Self) -> Self {
        Self {
            prefix: sealed.prefix.lane_copy(),
            meta: crate::shared::AppendVec::view(&sealed.meta),
            wide_lparams: crate::shared::FrozenMap::view(&sealed.wide_lparams),
            epoch: leap_sys::allocator::publish_epoch(),
        }
    }

    fn ensure_epoch(&mut self) {
        if leap_sys::allocator::zygote_routing() {
            let cur = leap_sys::allocator::publish_epoch();
            if self.epoch < cur {
                let _shared = leap_sys::allocator::enter_zygote_shared();
                self.prefix.layer_for_lane();
                self.epoch = cur;
            }
        }
    }

    fn reserve_slot(&mut self) -> usize {
        self.ensure_epoch();
        let index = self.prefix.len;
        if index % CONSTANT_CHUNK == 0 {
            self.prefix.push_chunk_slot();
        }
        self.prefix.len += 1;
        index
    }

    #[inline]
    fn push_meta(&mut self, index: usize, name: Name, mod_idx: u32, const_idx: u32, lparams: u32) {
        let (meta, wide) = LocalMeta::new(name, mod_idx, const_idx, lparams);
        if wide {
            self.wide_lparams.insert(index, lparams);
        }
        self.meta.push(meta);
    }

    #[inline]
    fn meta_at(&self, index: usize) -> LocalMeta {
        self.meta[index]
    }

    fn push(&mut self, constant: Const) {
        let name = constant.name;
        let lparams = constant.lparams.len() as u32;
        let index = self.reserve_slot();
        self.push_meta(index, name, LOCAL_META_EAGER_MOD, 0, lparams);
        self.prefix.slot(index).set(ConstEntry::new(constant)).expect("a new constant position");
    }

    fn push_lazy(&mut self, name: Name, source: (u32, u32), lparams: u32) {
        assert!(source.0 < LOCAL_META_EAGER_MOD, "lazy mapped module index {} exceeds 24-bit LocalMeta limit", source.0);
        let index = self.reserve_slot();
        self.push_meta(index, name, source.0, source.1, lparams);
    }

    #[inline]
    fn len(&self) -> usize { self.prefix.len }

    #[inline]
    fn name_at(&self, index: usize) -> Name { self.meta_at(index).name }

    #[inline]
    fn lparam_count(&self, index: usize) -> usize {
        let lp = self.meta_at(index).inline_lparams();
        if lp == LOCAL_META_WIDE_LPARAMS {
            self.wide_lparams[&index] as usize
        } else {
            lp as usize
        }
    }

    #[inline]
    fn get_if_decoded(&self, index: usize) -> Option<&Const> {
        self.prefix.get_slot(index)?.get().map(ConstEntry::as_ref)
    }

    #[cold]
    #[inline(never)]
    fn decode_value(&self, index: usize, mapped: &crate::shared::AppendVec<crate::shared::FrozenRc<MappedModule>>, st: &Store, lane_memos: Option<&LaneMemos>) -> Const {
        let (mod_idx, const_idx) = self.meta_at(index).source();
        assert!(mod_idx != u32::MAX, "uninitialized eager constant slot {index}");
        mapped[mod_idx as usize].decode_const(mod_idx, const_idx, st, lane_memos)
    }

    #[inline]
    fn at(&self, index: usize, mapped: &crate::shared::AppendVec<crate::shared::FrozenRc<MappedModule>>, st: &Store) -> &Const {
        let slot = self.prefix.slot(index);
        if let Some(c) = slot.get() {
            return c;
        }
        self.decode_lazy(index, slot, mapped, st)
    }

    #[cold]
    #[inline(never)]
    fn decode_lazy<'a>(&self, index: usize, slot: &'a OnceLock<ConstEntry>, mapped: &crate::shared::AppendVec<crate::shared::FrozenRc<MappedModule>>, st: &Store) -> &'a Const {
        let (mod_idx, const_idx) = self.meta_at(index).source();
        assert!(mod_idx != u32::MAX, "uninitialized eager constant slot {index}");
        slot.get_or_init(|| ConstEntry::new(mapped[mod_idx as usize].decode_const(mod_idx, const_idx, st, None))).as_ref()
    }

    fn iter<'a>(&'a self, mapped: &'a crate::shared::AppendVec<crate::shared::FrozenRc<MappedModule>>, st: &'a Store) -> impl Iterator<Item = &'a Const> {
        (0..self.len()).map(move |i| self.at(i, mapped, st))
    }
}

impl FromIterator<Const> for LocalConstants {
    fn from_iter<T: IntoIterator<Item = Const>>(constants: T) -> Self {
        let mut out = Self::default();
        for constant in constants { out.push(constant); }
        out
    }
}

#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
#[repr(C)]
struct ConstantRevision {
    parent: u32,
    depth: u32,
    name: Name,
    old: u32,
    value: u32,
}

enum IndexBase {
    File(std::fs::File),
    Constants(usize),
}

/// Declaration records and name visibility at one environment boundary.
pub(crate) struct PublishedConstants {
    imported: Arc<ImportedConstants>,
    local: ConstantPrefix,
    base: Arc<IndexBase>,
    revisions: MapPrefix<ConstantRevision>,
    revision: usize,
}

/// The reader's name index replays the writer's changes from the same initial snapshot.
pub(crate) struct ConstantReader {
    base: Arc<IndexBase>,
    index: MapVec<u32>,
    revisions: MapPrefix<ConstantRevision>,
    revision: usize,
}

impl ConstantReader {
    pub(crate) fn select(&mut self, view: &PublishedConstants) {
        assert!(Arc::ptr_eq(&self.base, &view.base), "a constant reader belongs to one environment");
        if view.revisions.as_slice().len() > self.revisions.as_slice().len() {
            self.revisions = view.revisions.clone();
        }
        let walk = constant_walk(self.revisions.as_slice(), self.revision, view.revision);
        for &(name, value, _) in walk.steps.iter() {
            Self::write(&mut self.index, name, value);
        }
        self.revision = view.revision;
    }

    pub(crate) fn find(&self, name: Name) -> Option<usize> {
        let position = *self.index.as_slice().get(name.0 as usize)?;
        (position != u32::MAX).then_some(position as usize)
    }

    fn write(index: &mut MapVec<u32>, name: Name, value: u32) {
        let position = name.0 as usize;
        while index.len() <= position { index.push(u32::MAX); }
        index.set(position, value);
    }
}

impl PublishedConstants {
    pub(crate) fn reader(&self) -> ConstantReader {
        let index = match self.base.as_ref() {
            IndexBase::File(file) => MapVec::from_file(file),
            IndexBase::Constants(count) => {
                let mut index = MapVec::default();
                for position in 0..*count {
                    ConstantReader::write(&mut index, self.local.at(position).name, position as u32);
                }
                index
            }
        };
        let mut reader = ConstantReader {
            base: self.base.clone(), index, revisions: self.revisions.clone(), revision: 0,
        };
        reader.select(self);
        reader
    }

    pub(crate) fn at(&self, index: usize) -> Option<&Const> {
        let imported = self.imported.len();
        if index < imported { return Some(self.imported.get(index)); }
        let local = index - imported;
        (local < self.local.len).then(|| self.local.at(local))
    }
}

/// Append-only per-lane side cache for lazily decoded entries, avoiding writes into inherited zygote
/// `AtomicPtr`/`OnceLock` pages after `fork()`.
struct LaneCache<K, V> {
    entries: crate::expr::ChunkedArena<V, 8>,
    map: std::cell::RefCell<rustc_hash::FxHashMap<K, usize>>,
}

impl<K: Eq + std::hash::Hash, V> LaneCache<K, V> {
    fn new() -> Self { Self { entries: crate::expr::ChunkedArena::new(), map: Default::default() } }

    #[inline]
    fn get(&self, key: &K) -> Option<&V> {
        let slot = *self.map.borrow().get(key)?;
        Some(self.entries.get(slot))
    }

    fn get_or_init(&self, key: K, init: impl FnOnce() -> V) -> &V {
        if let Some(v) = self.get(&key) {
            return v;
        }
        let val = init();
        if let Some(v) = self.get(&key) {
            return v;
        }
        let slot = self.entries.push_shared(val);
        self.map.borrow_mut().insert(key, slot);
        self.entries.get(slot)
    }
}

/// Two-level sparse pointer table (512 slots / 4 KiB per touched block) for per-lane lazy constant decoding:
/// O(1) array lookup without hashing, and zero writes into inherited zygote slot pages after `fork()`.
struct LaneSlotCache<V> {
    pages: Box<[std::cell::OnceCell<Box<[std::cell::OnceCell<Box<V>>; 512]>>]>,
    overflow: LaneCache<usize, V>,
    /// The slots filled.
    filled: std::cell::Cell<usize>,
}

impl<V> LaneSlotCache<V> {
    fn with_len(len: usize) -> Self {
        let page_count = len.div_ceil(512);
        Self {
            pages: (0..page_count).map(|_| std::cell::OnceCell::new()).collect(),
            overflow: LaneCache::new(),
            filled: std::cell::Cell::new(0),
        }
    }

    #[inline(always)]
    fn get(&self, i: usize) -> Option<&V> {
        if let Some(page) = self.pages.get(i >> 9) {
            return page.get()?[i & 511].get().map(|b| &**b);
        }
        self.get_overflow(i)
    }

    #[cold]
    #[inline(never)]
    fn get_overflow(&self, i: usize) -> Option<&V> {
        self.overflow.get(&i)
    }

    #[cold]
    #[inline(never)]
    fn get_or_init(&self, i: usize, init: impl FnOnce() -> V) -> &V {
        if let Some(v) = self.get(i) {
            return v;
        }
        if let Some(page_cell) = self.pages.get(i >> 9) {
            // Compute before populating the slot so recursive lookups during `init` are safe.
            let val = Box::new(init());
            let page = page_cell.get_or_init(|| Box::new([const { std::cell::OnceCell::new() }; 512]));
            let slot = &page[i & 511];
            if slot.set(val).is_ok() {
                self.filled.set(self.filled.get() + 1);
            }
            return slot.get().unwrap();
        }
        let before = self.overflow.entries.len();
        let v = self.overflow.get_or_init(i, init);
        if self.overflow.entries.len() > before {
            self.filled.set(self.filled.get() + 1);
        }
        v
    }
}

const ZYGOTE_IDX_CHUNK_SHIFT: usize = 7;
const ZYGOTE_IDX_CHUNK: usize = 1 << ZYGOTE_IDX_CHUNK_SHIFT;
const ZYGOTE_IDX_CHUNK_MASK: usize = ZYGOTE_IDX_CHUNK - 1;

/// Flat 2-level post-base name->constant index owned uniquely by [`Env`].
/// In the zygote, writes stage in `priv_arena` (`cur_chunks`) and flush before fork into
/// `pub_eph` 512-byte chunks + a `pub_ded` directory slice, retiring every superseded chunk
/// and directory. In forked lanes, `cur_chunks` is empty and lookups are two flat array loads.
#[derive(Default)]
struct ZygoteNameIndex {
    pub_dir: Option<&'static [Option<&'static [u32; ZYGOTE_IDX_CHUNK]>]>,
    cur_chunks: rustc_hash::FxHashMap<usize, Box<[u32; ZYGOTE_IDX_CHUNK]>>,
    len_chunks: usize,
}

impl ZygoteNameIndex {
    #[inline(always)]
    fn is_empty(&self) -> bool {
        self.pub_dir.is_none() && self.cur_chunks.is_empty()
    }

    #[inline(always)]
    fn get(&self, off: usize) -> Option<u32> {
        let c = off >> ZYGOTE_IDX_CHUNK_SHIFT;
        let i = off & ZYGOTE_IDX_CHUNK_MASK;
        if !self.cur_chunks.is_empty()
            && let Some(chunk) = self.cur_chunks.get(&c)
        {
            let v = chunk[i];
            return (v != u32::MAX).then_some(v);
        }
        let dir = self.pub_dir?;
        let chunk = (*dir.get(c)?)?;
        let v = chunk[i];
        (v != u32::MAX).then_some(v)
    }

    #[inline]
    fn set(&mut self, off: usize, value: u32) {
        let c = off >> ZYGOTE_IDX_CHUNK_SHIFT;
        let i = off & ZYGOTE_IDX_CHUNK_MASK;
        let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
        if c >= self.len_chunks {
            self.len_chunks = c + 1;
        }
        let pub_dir = self.pub_dir;
        let chunk = self.cur_chunks.entry(c).or_insert_with(|| {
            if let Some(dir) = pub_dir
                && let Some(Some(existing)) = dir.get(c)
            {
                Box::new(**existing)
            } else {
                Box::new([u32::MAX; ZYGOTE_IDX_CHUNK])
            }
        });
        chunk[i] = value;
    }

    fn flush(&mut self) {
        if self.cur_chunks.is_empty() {
            return;
        }
        let old_dir = self.pub_dir;
        let mut next_dir: Vec<Option<&'static [u32; ZYGOTE_IDX_CHUNK]>> = {
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            let mut v = Vec::with_capacity(self.len_chunks);
            if let Some(d) = old_dir {
                v.extend_from_slice(d);
            }
            if v.len() < self.len_chunks {
                v.resize(self.len_chunks, None);
            }
            v
        };
        let drained: Vec<(usize, Box<[u32; ZYGOTE_IDX_CHUNK]>)> = {
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            self.cur_chunks.drain().collect()
        };
        for (c, chunk_box) in drained {
            let fresh: &'static [u32; ZYGOTE_IDX_CHUNK] = {
                let _eph = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_ephemeral);
                Box::leak(Box::new(*chunk_box))
            };
            if let Some(old_chunk) = next_dir[c].replace(fresh) {
                crate::shared::retire_published(old_chunk as *const [u32; ZYGOTE_IDX_CHUNK], true);
            }
        }
        let new_dir: &'static [Option<&'static [u32; ZYGOTE_IDX_CHUNK]>] = {
            let _ded = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dedicated_pages);
            let mut pub_vec = Vec::with_capacity(next_dir.len());
            pub_vec.extend_from_slice(&next_dir);
            Box::leak(pub_vec.into_boxed_slice())
        };
        self.pub_dir = Some(new_dir);
        if let Some(d) = old_dir && !d.is_empty() {
            crate::shared::retire_published_generation(
                d.as_ptr() as usize,
                std::mem::size_of_val(d),
                true,
            );
        }
    }

    fn layer_for_lane(&mut self) {
        let old = std::mem::take(&mut self.cur_chunks);
        std::mem::forget(old);
    }

    fn view(sealed: &'static Self) -> Self {
        assert!(sealed.cur_chunks.is_empty(), "unflushed ZygoteNameIndex chunks at the seal");
        Self {
            pub_dir: sealed.pub_dir,
            cur_chunks: rustc_hash::FxHashMap::default(),
            len_chunks: sealed.len_chunks,
        }
    }
}

pub struct Env {
    imported: Arc<ImportedConstants>,
    consts: LocalConstants,
    /// Mapped artifact `Section::Constants` backing lazy constants, `wf`, `structural`, and theorem proofs.
    mapped: crate::shared::AppendVec<crate::shared::FrozenRc<MappedModule>>,
    frozen_mapped: usize,
    /// The constant of each name id, `u32::MAX` for names without one: the snapshot's, mapped, then those
    /// [`Env::push`] adds.
    index: MapVec<u32>,
    /// Post-base flat 2-level name->constant index in the zygote (`n >= zygote_index_base`).
    zygote_index: ZygoteNameIndex,
    zygote_index_base: usize,
    index_base: Arc<IndexBase>,
    /// The functions defined by well-founded recursion, outside the constant index.
    pub wf: crate::shared::Shared<rustc_hash::FxHashMap<Name, WfEqnInfo>>,
    pub structural: crate::shared::Shared<rustc_hash::FxHashMap<Name, StructuralEqnInfo>>,
    /// Lazy artifact-backed `wf` and `structural` entries, decoded on first lookup.
    pub wf_lazy: crate::shared::FrozenMap<Name, LazyWf>,
    pub structural_lazy: crate::shared::FrozenMap<Name, LazyStructural>,
    /// Per-lane side caches enabled after `fork()` so lazy decodes never CoW inherited zygote slot arrays.
    lane_decoded: Option<LaneSlotCache<Const>>,
    consts_fork_len: usize,
    lane_memos: Option<LaneMemos>,
    lane_wf: Option<LaneCache<Name, WfEqnInfo>>,
    lane_structural: Option<LaneCache<Name, StructuralEqnInfo>>,
    lane_index_overrides: crate::shared::LaneMap<usize, u32>,
    lane_index_tail_base: usize,
    lane_index_tail: Vec<u32>,
    override_filter: Box<[u64; 256]>,
    override_filter_epoch: u64,
    revisions: MapVec<ConstantRevision>,
    revision: usize,
    /// The latest walk [`Env::enter`] took, which the next entry with the same revisions takes again.
    last_walk: Option<Walk>,
    /// Every constant of a name that modules outside each other's import closures both define (Lean allows that),
    /// in the order they were added; the index has the one the current module sees.
    repeated: crate::shared::FrozenMap<Name, crate::shared::Shared<Vec<u32>>>,
    /// Local installations kept by the kernel but absent from the declaring module's elaboration environment.
    kernel_only: crate::shared::FrozenSet<usize>,
}

impl Env {
    /// The structure census's decoded constants: in the imported table (the zygote's, which a lane inherits), among
    /// the local constants, and in the lane's own cache; and the bytes of one.
    pub fn census_decoded(&self) -> ([usize; 3], usize) {
        let imported = self.imported.decoded.iter().filter(|p| p.get().is_some()).count();
        let local = self.consts.prefix.iter_chunk_cells().flat_map(|c| c.get().into_iter().flat_map(|c| c.iter())).take(self.consts.prefix.len)
            .filter(|c| c.get().is_some()).count();
        let lane = self.lane_decoded.as_ref().map_or(0, |l| l.filled.get());
        ([imported, local, lane], std::mem::size_of::<Const>())
    }

    pub fn new(consts: Vec<Const>) -> Env {
        let len = consts.iter().map(|c| c.name.0 as usize + 1).max().unwrap_or(0);
        let mut index = crate::name::MapVec::default();
        for _ in 0..len {
            index.push(u32::MAX);
        }
        let mut repeated: crate::shared::FrozenMap<Name, crate::shared::Shared<Vec<u32>>> = Default::default();
        for (i, c) in consts.iter().enumerate() {
            let old = index[c.name.0 as usize];
            if old != u32::MAX {
                if let Some(v) = repeated.get_mut(&c.name) {
                    v.push(i as u32);
                } else {
                    repeated.insert(c.name, crate::shared::Shared::from(vec![old, i as u32]));
                }
            }
            index.set(c.name.0 as usize, i as u32);
        }
        let index_base = Arc::new(IndexBase::Constants(consts.len()));
        Env { imported: Arc::default(), consts: consts.into_iter().collect(), mapped: Default::default(), frozen_mapped: 0, index,
            zygote_index: Default::default(), zygote_index_base: usize::MAX, index_base,
            wf: Default::default(), structural: Default::default(), wf_lazy: Default::default(),
            structural_lazy: Default::default(), lane_decoded: None, consts_fork_len: 0, lane_memos: None, lane_wf: None, lane_structural: None,
            lane_index_overrides: Default::default(), lane_index_tail_base: usize::MAX, lane_index_tail: Vec::new(),
            override_filter: Box::new([0u64; 256]), override_filter_epoch: 0,
            revisions: MapVec::default(), revision: 0, last_walk: None, repeated,
            kernel_only: Default::default() }
    }

    /// Enable per-lane side caches for lazy decoding after `fork()` so lanes do not CoW inherited zygote slot arrays.
    /// Freeze shared metadata maps in the zygote before `fork()`.
    pub fn freeze_for_fork(&mut self) {
        self.consts.freeze_for_fork();
        for i in self.frozen_mapped..self.mapped.len() {
            self.mapped[i].freeze();
        }
        self.frozen_mapped = self.mapped.len();
        self.mapped.freeze();
        self.wf.freeze();
        self.structural.freeze();
        self.wf_lazy.freeze();
        self.wf_lazy.enable_reclaim();
        self.structural_lazy.freeze();
        self.structural_lazy.enable_reclaim();
        self.zygote_index.flush();
        self.lane_index_overrides.freeze_base();
        self.repeated.freeze_values(|v| v.freeze());
        self.repeated.freeze();
        self.repeated.enable_reclaim();
        self.kernel_only.freeze();
        self.kernel_only.enable_reclaim();
        if self.zygote_index_base == usize::MAX {
            self.zygote_index_base = self.index.len();
        }
        self.override_filter_epoch = 0;
    }

    /// Freeze only newly appended write-once constant chunks and mapped modules in the zygote.
    pub fn freeze_incremental(&mut self) {
        self.consts.freeze_incremental();
        for i in self.frozen_mapped..self.mapped.len() {
            self.mapped[i].freeze();
        }
        self.frozen_mapped = self.mapped.len();
        self.zygote_index.flush();
        self.repeated.layer_for_publish_values(|v| v.layer_for_lane());
        self.kernel_only.layer_for_lane();
    }

    #[inline]
    fn mark_override_bit(&mut self, n: usize) {
        if leap_sys::allocator::zygote_routing() {
            let cur = leap_sys::allocator::publish_epoch().max(1);
            if self.override_filter_epoch < cur {
                let fresh = {
                    let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                    self.override_filter.clone()
                };
                let old = std::mem::replace(&mut self.override_filter, fresh);
                let old_ptr = old.as_ptr() as *const [u64; 256];
                std::mem::forget(old);
                crate::shared::retire_published(old_ptr, true);
                self.override_filter_epoch = cur;
            }
        }
        self.override_filter[(n >> 10) & 255] |= 1u64 << ((n >> 4) & 63);
    }

    #[inline(always)]
    fn index_get(&self, n: usize) -> Option<u32> {
        if n >= self.lane_index_tail_base {
            let v = *self.lane_index_tail.get(n - self.lane_index_tail_base)?;
            return (v != u32::MAX).then_some(v);
        }
        if !self.lane_index_overrides.is_empty() {
            let bit = 1u64 << ((n >> 4) & 63);
            if (self.override_filter[(n >> 10) & 255] & bit) != 0
                && let Some(&v) = self.lane_index_overrides.get(&n)
            {
                return Some(v);
            }
        }
        if n >= self.zygote_index_base && !self.zygote_index.is_empty() {
            if let Some(v) = self.zygote_index.get(n - self.zygote_index_base) {
                return Some(v);
            }
        }
        self.index.get(n).copied()
    }

    #[inline]
    fn index_set(&mut self, n: usize, value: u32) {
        if leap_sys::allocator::zygote_routing() && self.zygote_index_base != usize::MAX {
            if n < self.zygote_index_base {
                self.lane_index_overrides.insert(n, value);
                self.mark_override_bit(n);
            } else {
                self.zygote_index.set(n - self.zygote_index_base, value);
            }
            return;
        }
        if n >= self.lane_index_tail_base {
            let off = n - self.lane_index_tail_base;
            if off >= self.lane_index_tail.len() {
                self.lane_index_tail.resize(off + 1, u32::MAX);
            }
            self.lane_index_tail[off] = value;
            return;
        }
        if n < self.index.base_len() || (n >= self.zygote_index_base && !self.zygote_index.is_empty()) {
            self.lane_index_overrides.insert(n, value);
            self.mark_override_bit(n);
        } else {
            while self.index.len() <= n {
                self.index.push(u32::MAX);
            }
            self.index.set(n, value);
        }
    }

    pub fn layer_for_lane(&mut self) {
        LANE_MAPPED_FROZEN.with(|f| f.set(true));
        {
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            LANE_MAPPED_SLICES.with(|m| {
                let old = m.replace(Default::default());
                std::mem::forget(old);
            });
            LANE_MAPPED_LAYOUTS.with(|m| {
                let old = m.replace(Default::default());
                std::mem::forget(old);
            });
        }
        if !crate::shared::in_zygote_mode() {
            layer_artifact_table_for_lane();
        }
        self.consts.layer_for_lane();
        self.index.layer_for_lane();
        self.revisions.layer_for_lane();
        self.mapped.layer_for_lane();
        self.repeated.layer_for_lane();
        self.kernel_only.layer_for_lane();
        self.zygote_index.layer_for_lane();
        self.lane_index_overrides.layer_for_lane();
        self.consts_fork_len = self.consts.len();
        let old_filter = if !leap_sys::allocator::zygote_routing() {
            let fresh_filter = self.override_filter.clone();
            Some(std::mem::replace(&mut self.override_filter, fresh_filter))
        } else {
            None
        };
        let (old_lw, old_ld, old_lm, old_lwf, old_lst, old_tail) = {
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            let tail_base = if !leap_sys::allocator::zygote_routing() {
                if self.zygote_index_base != usize::MAX {
                    (self.zygote_index_base + self.zygote_index.len_chunks * ZYGOTE_IDX_CHUNK).max(self.index.len())
                } else {
                    self.index.len()
                }
            } else {
                usize::MAX
            };
            self.lane_index_tail_base = tail_base;
            (
                std::mem::take(&mut self.last_walk),
                self.lane_decoded.replace(LaneSlotCache::with_len(self.len())),
                self.lane_memos.replace(Default::default()),
                self.lane_wf.replace(LaneCache::new()),
                self.lane_structural.replace(LaneCache::new()),
                std::mem::take(&mut self.lane_index_tail),
            )
        };
        self.wf.layer_for_lane();
        self.structural.layer_for_lane();
        self.wf_lazy.layer_for_lane();
        self.structural_lazy.layer_for_lane();
        std::mem::forget((old_lw, old_ld, old_lm, old_lwf, old_lst, old_tail, old_filter));
    }

    /// A module thread's environment over the publisher's as sealed. The thread-local mapped-section tables and the
    /// artifact table `layer_for_lane` also resets are not part of it.
    #[allow(dead_code)]
    pub(crate) fn view(sealed: &'static Self) -> Self {
        LANE_MAPPED_FROZEN.with(|f| f.set(true));
        let lane_index_overrides = crate::shared::LaneMap::view(&sealed.lane_index_overrides);
        Env {
            // An atomic count write on the publisher's allocation, to become a &'static borrow with the read-only base.
            imported: Arc::clone(&sealed.imported),
            consts: LocalConstants::view(&sealed.consts),
            mapped: crate::shared::AppendVec::view(&sealed.mapped),
            frozen_mapped: sealed.frozen_mapped,
            index: MapVec::view(&sealed.index),
            zygote_index: ZygoteNameIndex::view(&sealed.zygote_index),
            zygote_index_base: sealed.zygote_index_base,
            // An atomic count write on the publisher's allocation, to become a &'static borrow with the read-only base.
            index_base: Arc::clone(&sealed.index_base),
            wf: crate::shared::Shared::view(&sealed.wf),
            structural: crate::shared::Shared::view(&sealed.structural),
            wf_lazy: crate::shared::FrozenMap::view(&sealed.wf_lazy),
            structural_lazy: crate::shared::FrozenMap::view(&sealed.structural_lazy),
            lane_decoded: Some(LaneSlotCache::with_len(sealed.len())),
            consts_fork_len: sealed.consts.len(),
            lane_memos: Some(Default::default()),
            lane_wf: Some(LaneCache::new()),
            lane_structural: Some(LaneCache::new()),
            lane_index_overrides,
            lane_index_tail_base: if sealed.zygote_index_base != usize::MAX {
                (sealed.zygote_index_base + sealed.zygote_index.len_chunks * ZYGOTE_IDX_CHUNK).max(sealed.index.len())
            } else {
                sealed.index.len()
            },
            lane_index_tail: Vec::new(),
            override_filter: sealed.override_filter.clone(),
            override_filter_epoch: 0,
            revisions: MapVec::view(&sealed.revisions),
            revision: sealed.revision,
            last_walk: None,
            repeated: crate::shared::FrozenMap::view(&sealed.repeated),
            kernel_only: crate::shared::FrozenSet::view(&sealed.kernel_only),
        }
    }

    pub(crate) fn add_mapped_module(&mut self, module: MappedModule) -> u32 {
        let idx = u32::try_from(self.mapped.len()).expect("mapped module count fits in u32");
        let mut rc = crate::shared::FrozenRc::from(module);
        if crate::shared::in_zygote_mode() {
            rc.freeze();
        }
        self.mapped.push(rc);
        idx
    }

    pub(crate) fn mapped_count(&self) -> usize {
        self.mapped.len()
    }

    pub(crate) fn decode_mapped_const(&self, mod_idx: u32, const_idx: u32, st: &Store) -> Const {
        self.mapped[mod_idx as usize].decode_const(mod_idx, const_idx, st, self.lane_memos.as_ref())
    }

    pub(crate) fn push_lazy_wf(&mut self, name: Name, mapped_mod: u32, wf_idx: u32, module: u32) {
        self.wf_lazy.insert(name, LazyWf { source: (mapped_mod, wf_idx, module), decoded: OnceLock::new() });
    }

    pub(crate) fn push_lazy_structural(&mut self, name: Name, mapped_mod: u32, struct_idx: u32, module: u32) {
        self.structural_lazy.insert(name, LazyStructural { source: (mapped_mod, struct_idx, module), decoded: OnceLock::new() });
    }

    pub fn wf_get(&self, st: &Store, name: Name) -> Option<&WfEqnInfo> {
        if let Some(w) = self.wf.get(&name) {
            return Some(w);
        }
        let lazy = self.wf_lazy.get(&name)?;
        if let Some(w) = lazy.decoded.get() {
            return Some(w);
        }
        if let Some(lane) = &self.lane_wf {
            let (m, idx, module) = lazy.source;
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            return Some(lane.get_or_init(name, || self.mapped[m as usize].decode_wf(m, idx, module, st, self.lane_memos.as_ref())));
        }
        Some(lazy.decoded.get_or_init(|| {
            let (m, idx, module) = lazy.source;
            Box::new(self.mapped[m as usize].decode_wf(m, idx, module, st, None))
        }))
    }

    pub fn structural_get(&self, st: &Store, name: Name) -> Option<&StructuralEqnInfo> {
        if let Some(s) = self.structural.get(&name) {
            return Some(s);
        }
        let lazy = self.structural_lazy.get(&name)?;
        if let Some(s) = lazy.decoded.get() {
            return Some(s);
        }
        if let Some(lane) = &self.lane_structural {
            let (m, idx, module) = lazy.source;
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            return Some(lane.get_or_init(name, || self.mapped[m as usize].decode_structural(m, idx, module, st, self.lane_memos.as_ref())));
        }
        Some(lazy.decoded.get_or_init(|| {
            let (m, idx, module) = lazy.source;
            Box::new(self.mapped[m as usize].decode_structural(m, idx, module, st, None))
        }))
    }

    /// Register a lazy artifact-backed constant without decoding its terms.
    pub(crate) fn push_lazy(&mut self, name: Name, source: (u32, u32), lparams: u32) -> usize {
        let (i, n) = (self.len(), name.0 as usize);
        if !(leap_sys::allocator::zygote_routing() && self.zygote_index_base != usize::MAX) {
            while self.index.len() <= n {
                self.index.push(u32::MAX);
            }
        }
        assert!(self.index_get(n).is_none_or(|v| v == u32::MAX), "a second constant of one name");
        self.revise(name, i as u32);
        self.consts.push_lazy(name, source, lparams);
        i
    }

    /// Register a lazy artifact-backed constant whose name already exists outside the current import closure.
    pub(crate) fn push_repeated_lazy(&mut self, name: Name, source: (u32, u32), lparams: u32) -> usize {
        let i = self.len();
        let old = self.index_of(name).expect("a constant of the name") as u32;
        if let Some(v) = self.repeated.get_mut(&name) {
            v.push(i as u32);
        } else {
            self.repeated.insert(name, crate::shared::Shared::from(vec![old, i as u32]));
        }
        self.revise(name, i as u32);
        self.consts.push_lazy(name, source, lparams);
        i
    }

    /// Number of universe parameters of `n`, without decoding `n`'s constant or terms.
    #[inline]
    pub fn lparam_count(&self, n: Name) -> Option<usize> {
        let i = self.index_of(n)?;
        let count = self.imported.len();
        Some(if i < count { self.imported.lparam_count(i) } else { self.consts.lparam_count(i - count) })
    }

    /// Resolve a theorem's proof term, decoding from its mapped artifact on first access.
    #[inline]
    pub fn thm_value(&self, st: &Store, value: &LazyExpr) -> Expr {
        if let Some(e) = value.get_ready() {
            return e;
        }
        let (mod_idx, node_idx) = value.source().expect("lazy theorem proof source");
        let e = self.decode_lazy_expr(st, mod_idx, node_idx);
        value.set(e);
        e
    }

    /// Decode an expression node from a mapped module artifact into the persistent segment of `st`.
    #[cold]
    #[inline(never)]
    pub(crate) fn decode_lazy_expr(&self, st: &Store, mod_idx: u32, node_idx: u32) -> Expr {
        self.mapped[mod_idx as usize].decode_expr(mod_idx, node_idx, st, self.lane_memos.as_ref())
    }

    /// The value of `c`, decoding a lazy theorem proof on demand if needed.
    #[inline]
    pub fn value(&self, st: &Store, c: &Const) -> Option<Expr> {
        match &c.kind {
            Kind::Def { value, .. } | Kind::Opaque { value, .. } => Some(*value),
            Kind::Thm { value, .. } => Some(self.thm_value(st, value)),
            _ => None,
        }
    }

    pub(crate) fn mark_kernel_only(&mut self, i: usize) {
        self.kernel_only.insert(i);
    }

    pub(crate) fn is_kernel_only(&self, i: usize) -> bool {
        self.has_kernel_only() && self.kernel_only.contains(&i)
    }

    pub(crate) fn has_kernel_only(&self) -> bool {
        !self.kernel_only.is_empty()
    }
    #[inline(always)]
    pub(crate) fn kernel_only_len(&self) -> usize {
        self.kernel_only.len()
    }

    /// Add a constant, after the environment's; its terms must outlive the declaration (persisted). Its
    /// position among the constants is returned.
    pub fn push(&mut self, c: Const) -> usize {
        let (i, n) = (self.len(), c.name.0 as usize);
        if !(leap_sys::allocator::zygote_routing() && self.zygote_index_base != usize::MAX) {
            while self.index.len() <= n {
                self.index.push(u32::MAX);
            }
        }
        assert!(self.index_get(n).is_none_or(|v| v == u32::MAX), "a second constant of one name");
        self.revise(c.name, i as u32);
        self.consts.push(c);
        i
    }
    /// Add a constant whose name a constant the current module does not see already has: both are kept, and the
    /// index has the new one ([`Env::point`] selects another).
    pub fn push_repeated(&mut self, c: Const) -> usize {
        let i = self.len();
        let old = self.index_of(c.name).expect("a constant of the name") as u32;
        if let Some(v) = self.repeated.get_mut(&c.name) {
            v.push(i as u32);
        } else {
            self.repeated.insert(c.name, crate::shared::Shared::from(vec![old, i as u32]));
        }
        self.revise(c.name, i as u32);
        self.consts.push(c);
        i
    }
    /// How many constants the snapshot has (the dependencies', the kernel's base).
    pub fn imported_len(&self) -> usize {
        self.imported.len()
    }
    /// Whether more than one constant has name `n`.
    pub fn is_repeated(&self, n: Name) -> bool {
        self.repeated.contains_key(&n)
    }
    /// The positions of the constants named `n` when more than one constant has it.
    pub fn copies(&self, n: Name) -> Option<&[u32]> {
        self.repeated.get(&n).map(|is| is.as_slice())
    }
    /// The names more than one constant has, with those constants' positions.
    pub fn repeated(&self) -> impl Iterator<Item = (Name, &[u32])> {
        self.repeated.iter().map(|(&n, is)| (n, is.as_slice()))
    }
    /// The constants of name `n` that `keep` keeps stay the ones the name has besides the indexed one (`repeated`).
    pub fn unlist(&mut self, n: Name, keep: impl Fn(usize) -> bool) {
        let remove = if let Some(is) = self.repeated.get_mut(&n) {
            is.retain(|&i| keep(i as usize));
            is.len() < 2
        } else {
            false
        };
        if remove { self.repeated.remove(&n); }
    }
    /// Make the `i`-th constant the one of its name.
    pub fn point(&mut self, i: usize) {
        let n = self.name_at(i);
        if self.index_of(n) != Some(i) {
            self.revise(n, i as u32);
        }
    }
    pub fn len(&self) -> usize {
        self.imported.len() + self.consts.len()
    }
    #[inline(always)]
    pub fn at(&self, st: &Store, i: usize) -> &Const {
        let count = self.imported.len();
        if i < count {
            if let Some(c) = self.imported.get_if_decoded(i) { return c; }
            if let Some(lane) = &self.lane_decoded && let Some(c) = lane.get(i) { return c; }
            self.decode_imported_at(st, i)
        } else {
            let local = i - count;
            if let Some(lane) = &self.lane_decoded {
                if local < self.consts_fork_len {
                    if let Some(c) = lane.get(i) { return c; }
                    if let Some(c) = self.consts.get_if_decoded(local) { return c; }
                    return self.decode_local_at(st, i, local);
                }
                if let Some(c) = self.consts.get_if_decoded(local) { return c; }
                return self.decode_local_at(st, i, local);
            }
            if let Some(c) = self.consts.get_if_decoded(local) { return c; }
            self.decode_local_at(st, i, local)
        }
    }
    #[cold]
    #[inline(never)]
    fn decode_imported_at(&self, st: &Store, i: usize) -> &Const {
        if let Some(lane) = &self.lane_decoded {
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            return lane.get_or_init(i, || self.imported.decode_value(i, &self.mapped, st, self.lane_memos.as_ref()));
        }
        self.imported.get_with(i, &self.mapped, st)
    }
    #[cold]
    #[inline(never)]
    fn decode_local_at(&self, st: &Store, i: usize, local: usize) -> &Const {
        if let Some(lane) = &self.lane_decoded {
            let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
            return lane.get_or_init(i, || self.consts.decode_value(local, &self.mapped, st, self.lane_memos.as_ref()));
        }
        self.consts.at(local, &self.mapped, st)
    }
    /// Read an already-materialized constant (snapshot or current-module declaration) without a `Store`.
    #[inline]
    pub(crate) fn at_eager(&self, i: usize) -> &Const {
        let count = self.imported.len();
        if i < count {
            if let Some(c) = self.imported.get_if_decoded(i) { return c; }
            if let Some(lane) = &self.lane_decoded && let Some(c) = lane.get(i) { return c; }
            self.imported.get(i)
        } else {
            if let Some(c) = self.consts.get_if_decoded(i - count) { return c; }
            if let Some(lane) = &self.lane_decoded && let Some(c) = lane.get(i) { return c; }
            self.consts.prefix.at(i - count)
        }
    }
    #[inline]
    pub(crate) fn get_eager(&self, n: Name) -> Option<&Const> {
        let i = self.index_of(n)?;
        Some(self.at_eager(i))
    }
    #[inline]
    pub(crate) fn get_indexed_eager(&self, n: Name) -> Option<(usize, &Const)> {
        let i = self.index_of(n)?;
        Some((i, self.at_eager(i)))
    }
    pub fn name_at(&self, i: usize) -> Name {
        let count = self.imported.len();
        if i < count { self.imported.name_at(i) } else { self.consts.name_at(i - count) }
    }
    pub(crate) fn publish(&self) -> PublishedConstants {
        // SAFETY: the journal only appends. Selecting a branch changes the current index and cursor.
        let revisions = self.revisions.publish_prefix(self.revisions.len());
        PublishedConstants { imported: self.imported.clone(), local: self.consts.prefix.clone(),
            base: self.index_base.clone(), revisions, revision: self.revision }
    }

    /// The constants from the `i`-th on, in the order they were added.
    pub fn since<'a>(&'a self, st: &'a Store, i: usize) -> impl ExactSizeIterator<Item = &'a Const> {
        assert!(i <= self.len());
        (i..self.len()).map(move |j| self.at(st, j))
    }
    /// The names of constants from the `i`-th on, without decoding lazy constants.
    pub fn names_since(&self, i: usize) -> impl ExactSizeIterator<Item = Name> + '_ {
        assert!(i <= self.len());
        (i..self.len()).map(move |j| self.name_at(j))
    }
    /// Drop the constant named `n` from the index: `get` no longer finds it, and a constant of its name may be added.
    pub fn forget(&mut self, n: Name) {
        self.revise(n, u32::MAX);
    }
    fn revise(&mut self, n: Name, value: u32) {
        let old = self.index_get(n.0 as usize).unwrap_or(u32::MAX);
        let parent = u32::try_from(self.revision).expect("constant revision count fits in u32");
        let depth = u32::try_from(constant_depth(&self.revisions, self.revision) + 1)
            .expect("constant revision depth fits in u32");
        self.revisions.push(ConstantRevision { parent, depth, name: n, old, value });
        self.revision = self.revisions.len();
        self.index_set(n.0 as usize, value);
    }
    /// The constant index's persistent branch. Constants themselves remain immutable in the store.
    pub(crate) fn revision(&self) -> usize { self.revision }
    /// Names whose selected installation may have left since `previous`. Appending a new name keeps
    /// every earlier installation selected.
    pub(crate) fn unselected_since(&self, mut previous: usize) -> Vec<Name> {
        let mut current = self.revision;
        let revisions = &self.revisions;
        let mut names = Vec::new();
        while previous != current {
            if constant_depth(revisions, previous) >= constant_depth(revisions, current) {
                let ConstantRevision { parent, name, value, .. } = revisions[previous - 1];
                if value != u32::MAX {
                    names.push(name);
                }
                previous = parent as usize;
            } else {
                let ConstantRevision { parent, name, old, .. } = revisions[current - 1];
                if old != u32::MAX {
                    names.push(name);
                }
                current = parent as usize;
            }
        }
        names
    }

    /// Select an earlier branch, retaining both branches for declaration-time realization environments.
    pub(crate) fn select(&mut self, mut target: usize) {
        let mut forward = Vec::new();
        while self.revision != target {
            if constant_depth(&self.revisions, self.revision) >= constant_depth(&self.revisions, target) {
                let ConstantRevision { parent, name, old, .. } = self.revisions[self.revision - 1];
                self.index_set(name.0 as usize, old);
                self.revision = parent as usize;
            } else {
                forward.push(target);
                target = self.revisions[target - 1].parent as usize;
            }
        }
        for v in forward.into_iter().rev() {
            let ConstantRevision { name, value, .. } = self.revisions[v - 1];
            self.index_set(name.0 as usize, value);
            self.revision = v;
        }
    }
    /// Select revision `target` for a computation that [`Env::leave`]s it again, sharing the walk with the latest
    /// entry between the same revisions.
    pub(crate) fn enter(&mut self, target: usize) -> Walk {
        let walk = match &self.last_walk {
            Some(w) if w.from == self.revision && w.to == target => w.clone(),
            _ => {
                let w = self.walk(target);
                self.last_walk = Some(w.clone());
                w
            }
        };
        for &(n, value, _) in walk.steps.iter() {
            self.index_set(n.0 as usize, value);
        }
        self.revision = target;
        walk
    }
    /// Return from the revision `walk` entered, and the revisions made on top of it, to the one it was entered from.
    pub(crate) fn leave(&mut self, walk: &Walk) {
        self.select(walk.to);
        for &(n, _, old) in walk.steps.iter().rev() {
            self.index_set(n.0 as usize, old);
        }
        self.revision = walk.from;
    }
    /// The writes `select(target)` makes from the current revision.
    fn walk(&self, target: usize) -> Walk {
        constant_walk(&self.revisions, self.revision, target)
    }
    #[inline]
    pub fn get(&self, st: &Store, n: Name) -> Option<&Const> {
        self.get_indexed(st, n).map(|(_, c)| c)
    }
    /// The mapped `(module, row)` of constant `i`'s artifact record while it is not decoded, where reading it decodes
    /// nothing this environment keeps; `None` once it is decoded, and for a constant without an artifact record.
    pub(crate) fn unmaterialized_source(&self, i: usize) -> Option<(u32, u32)> {
        if let Some(lane) = &self.lane_decoded && lane.get(i).is_some() { return None; }
        let count = self.imported.len();
        if i < count {
            if self.imported.get_if_decoded(i).is_some() { return None; }
            let meta = self.imported.lazy.as_ref()?[i];
            Some((meta.mod_idx, meta.const_idx))
        } else {
            let local = i - count;
            if self.consts.get_if_decoded(local).is_some() { return None; }
            let (mod_idx, const_idx) = self.consts.meta_at(local).source();
            (mod_idx != u32::MAX).then_some((mod_idx, const_idx))
        }
    }
    /// The mapped module `m`'s constants section.
    pub(crate) fn mapped_module(&self, m: u32) -> &MappedModule {
        &self.mapped[m as usize]
    }
    /// The number of mapped modules.
    pub(crate) fn mapped_len(&self) -> usize {
        self.mapped.len()
    }
    /// Release clean file-backed `Section::Constants` pages across all mapped modules from this process's page tables.
    pub(crate) fn release_mapped_pages(&self) {
        let pack_released = release_zygote_const_pack_pages();
        for m in self.mapped.iter() {
            m.release_pages(pack_released);
        }
    }
    /// The constant at mapped `(module, row)` without its type or value, with its value's node, decoded for one read and
    /// kept nowhere ([`crate::build::const_section::ConstSection::decode_const_shell`]).
    pub(crate) fn decode_shell(&self, st: &Store, (m, row): (u32, u32)) -> (Const, Option<u32>) {
        self.mapped[m as usize].decode_const_shell(m, row, false, st, self.lane_memos.as_ref())
    }
    /// [`Env::decode_shell`] returning both the undecoded type's artifact node and the optional value node.
    pub(crate) fn decode_lazy_shell(&self, st: &Store, (m, row): (u32, u32)) -> (Const, u32, Option<u32>) {
        self.mapped[m as usize].decode_lazy_shell(m, row, st, self.lane_memos.as_ref())
    }
    /// [`Env::decode_shell`] with the type decoded (into `st`'s persistent segment): only the value left to its node.
    #[allow(dead_code)]
    pub(crate) fn decode_typed_shell(&self, st: &Store, (m, row): (u32, u32)) -> (Const, Option<u32>) {
        self.mapped[m as usize].decode_const_shell(m, row, true, st, self.lane_memos.as_ref())
    }
    /// Constant `i`'s kind ([`Kind::tag`]): its decoded form's, else its artifact record's, which it does not decode.
    pub(crate) fn kind_tag(&self, st: &Store, i: usize) -> u8 {
        match self.unmaterialized_source(i) {
            Some((m, row)) => self.mapped[m as usize].kind_tag(row),
            None => self.at(st, i).kind.tag(),
        }
    }
    /// The constant named `n` with its position among the environment's constants.
    #[inline]
    pub fn get_indexed(&self, st: &Store, n: Name) -> Option<(usize, &Const)> {
        let i = self.index_of(n)?;
        Some((i, self.at(st, i)))
    }
    #[inline]
    pub fn index_of(&self, n: Name) -> Option<usize> {
        let i = self.index_get(n.0 as usize)?;
        (i != u32::MAX).then_some(i as usize)
    }
    #[inline]
    pub fn contains(&self, n: Name) -> bool {
        self.index_of(n).is_some()
    }
}

fn constant_depth<R: std::ops::Index<usize, Output = ConstantRevision> + ?Sized>(revisions: &R, revision: usize) -> usize {
    if revision == 0 { 0 } else { revisions[revision - 1].depth as usize }
}

fn constant_walk<R: std::ops::Index<usize, Output = ConstantRevision> + ?Sized>(revisions: &R, from: usize, to: usize) -> Walk {
    let (mut at, mut target) = (from, to);
    let (mut back, mut forward) = (Vec::new(), Vec::new());
    while at != target {
        if constant_depth(revisions, at) >= constant_depth(revisions, target) {
            let ConstantRevision { parent, name, old, value, .. } = revisions[at - 1];
            back.push((name, old, value));
            at = parent as usize;
        } else {
            let ConstantRevision { parent, name, old, value, .. } = revisions[target - 1];
            forward.push((name, value, old));
            target = parent as usize;
        }
    }
    back.extend(forward.into_iter().rev());
    Walk { from, to, steps: back.into() }
}

// Snapshot format: little-endian u32 streams.

/// The metadata maps `env.bin` ends with.
fn read_kvs(r: &mut R<'_>) -> Vec<Box<[(Name, KVal)]>> {
    (0..r.u32())
        .map(|_| {
            (0..r.u32())
                .map(|_| {
                    let k = Name(r.u32());
                    let v = match r.u32() {
                        0 => KVal::Str(std::str::from_utf8(r.bytes()).expect("UTF-8").into()),
                        1 => KVal::Bool(r.u32() != 0),
                        2 => KVal::Name(Name(r.u32())),
                        3 => KVal::Nat(BigUint::from_bytes_le(r.bytes())),
                        4 => KVal::Int(num_bigint::BigInt::from_signed_bytes_le(r.bytes())),
                        5 => KVal::Syntax(bincode::deserialize(r.bytes()).expect("snapshot syntax")),
                        _ => panic!("unknown metadata value"),
                    };
                    (k, v)
                })
                .collect()
        })
        .collect()
}

struct W(Vec<u8>);
impl W {
    fn u32(&mut self, x: u32) {
        self.0.extend_from_slice(&x.to_le_bytes());
    }
    fn bytes(&mut self, b: &[u8]) {
        self.u32(b.len() as u32);
        self.0.extend_from_slice(b);
    }
    fn names(&mut self, ns: &[Name]) {
        self.u32(ns.len() as u32);
        for n in ns {
            self.u32(n.0);
        }
    }
    /// A block's names, none for a constant alone.
    fn block(&mut self, b: &Block) {
        match b {
            Block::Alone => self.u32(0),
            Block::Mutual(all) => self.names(all),
        }
    }
}

struct R<'a>(&'a [u8], usize);
impl R<'_> {
    fn u32(&mut self) -> u32 {
        let x = u32::from_le_bytes(self.0[self.1..self.1 + 4].try_into().unwrap());
        self.1 += 4;
        x
    }
    fn bytes(&mut self) -> &[u8] {
        let n = self.u32() as usize;
        let b = &self.0[self.1..self.1 + n];
        self.1 += n;
        b
    }
    fn names(&mut self) -> Vec<Name> {
        let n = self.u32();
        (0..n).map(|_| Name(self.u32())).collect()
    }
    fn done(&self) -> bool {
        self.1 >= self.0.len()
    }
}

/// The snapshot's structural pre-definitions and fixed-parameter correspondence.
fn write_structural(dir: &Path, infos: &rustc_hash::FxHashMap<Name, StructuralEqnInfo>) -> std::io::Result<()> {
    let mut w = W(Vec::new());
    let mut entries: Vec<_> = infos.iter().collect();
    entries.sort_by_key(|(n, _)| n.0);
    w.u32(entries.len() as u32);
    for (n, x) in entries {
        w.u32(n.0);
        w.u32(x.module);
        w.names(&x.lparams);
        w.u32(x.ty.0);
        w.u32(x.value.0);
        w.names(&x.decl_names);
        w.u32(x.rec_arg_pos);
        w.u32(x.num_fixed);
        w.u32(x.perms.len() as u32);
        for perm in &x.perms {
            w.u32(perm.len() as u32);
            for k in perm { w.u32(k.map_or(0, |k| k + 1)); }
        }
        w.u32(x.rev_deps.len() as u32);
        for deps in &x.rev_deps {
            w.u32(deps.len() as u32);
            for dep in deps {
                w.u32(dep.len() as u32);
                for &k in dep { w.u32(k); }
            }
        }
    }
    replace(&dir.join("structural.bin"), &w.0)
}

pub fn read_structural(dir: &Path) -> Option<rustc_hash::FxHashMap<Name, StructuralEqnInfo>> {
    let data = std::fs::read(dir.join("structural.bin")).ok()?;
    let mut r = R(&data, 0);
    let mut infos = rustc_hash::FxHashMap::default();
    for _ in 0..r.u32() {
        let n = Name(r.u32());
        let module = r.u32();
        let lparams = r.names();
        let (ty, value) = (Expr(r.u32()), Expr(r.u32()));
        let decl_names = r.names();
        let (rec_arg_pos, num_fixed) = (r.u32(), r.u32());
        let perms = (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32().checked_sub(1)).collect()).collect();
        let rev_deps = (0..r.u32()).map(|_| (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32()).collect()).collect()).collect();
        infos.insert(n, StructuralEqnInfo { lparams, ty, value, decl_names, rec_arg_pos, num_fixed, perms, rev_deps, module });
    }
    Some(infos)
}

/// `wf.bin`: the snapshot's [`WfEqnInfo`]s, each its function's name and module, then its fields.
fn write_wf(dir: &Path, wf: &rustc_hash::FxHashMap<Name, WfEqnInfo>) -> std::io::Result<()> {
    let mut w = W(Vec::new());
    let mut es: Vec<(&Name, &WfEqnInfo)> = wf.iter().collect();
    es.sort_by_key(|(n, _)| n.0);
    w.u32(es.len() as u32);
    for (n, x) in es {
        w.u32(n.0);
        w.u32(x.module);
        w.names(&x.lparams);
        w.u32(x.ty.0);
        w.u32(x.value.0);
        w.names(&x.decl_names);
        w.u32(x.non_rec.0);
        w.u32(x.num_fixed);
        w.u32(x.perms.len() as u32);
        for p in &x.perms {
            w.u32(p.len() as u32);
            for k in p {
                w.u32(k.map_or(0, |k| k + 1));
            }
        }
        w.u32(x.rev_deps.len() as u32);
        for ds in &x.rev_deps {
            w.u32(ds.len() as u32);
            for d in ds {
                w.u32(d.len() as u32);
                for &k in d {
                    w.u32(k);
                }
            }
        }
    }
    replace(&dir.join("wf.bin"), &w.0)
}

/// The snapshot's [`WfEqnInfo`]s (`wf.bin`), none if it has no such file.
pub fn read_wf(dir: &Path) -> Option<rustc_hash::FxHashMap<Name, WfEqnInfo>> {
    let data = std::fs::read(dir.join("wf.bin")).ok()?;
    let mut r = R(&data, 0);
    let mut out = rustc_hash::FxHashMap::default();
    for _ in 0..r.u32() {
        let n = Name(r.u32());
        let module = r.u32();
        let lparams = r.names();
        let (ty, value) = (Expr(r.u32()), Expr(r.u32()));
        let decl_names = r.names();
        let (non_rec, num_fixed) = (Name(r.u32()), r.u32());
        let perms = (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32().checked_sub(1)).collect()).collect();
        let rev_deps = (0..r.u32()).map(|_| (0..r.u32()).map(|_| (0..r.u32()).map(|_| r.u32()).collect()).collect()).collect();
        out.insert(n, WfEqnInfo { lparams, ty, value, decl_names, non_rec, num_fixed, perms, rev_deps, module });
    }
    Some(out)
}

/// Write the snapshot to `dir`, whose terms mention the first `env_names` names; its stamp, which data built
/// against its name table records (see `load`).
/// A module of the environment as `build-env` ingested it: the hash of its export, and the numbers of names, symbols,
/// levels, level lists, terms, big numbers, strings and constants after it.
#[repr(C)]
#[derive(Clone, Copy, bytemuck::Pod, bytemuck::Zeroable)]
pub struct ModuleRec {
    pub hash: u64,
    pub bounds: [u32; 8],
}

/// The constants of the snapshot in `dir` that several modules have (`dups.bin`), as (module, constant) for each
/// module after the first.
pub fn read_dups(dir: &Path) -> Vec<[u32; 2]> {
    match std::fs::read(dir.join("dups.bin")) {
        Ok(b) => b.chunks_exact(8).map(bytemuck::pod_read_unaligned).collect(),
        Err(_) => Vec::new(),
    }
}

/// The modules the snapshot in `dir` was built from (`modules.bin`), none if it records none.
pub fn read_modules(dir: &Path) -> Vec<ModuleRec> {
    match std::fs::read(dir.join("modules.bin")) {
        Ok(b) => b.chunks_exact(size_of::<ModuleRec>()).map(bytemuck::pod_read_unaligned).collect(),
        Err(_) => Vec::new(),
    }
}

/// The snapshot state after the modules whose last record has `bounds`: the snapshot in `dir` up to them, with hash
/// tables of their own, and their constants.
pub fn load_prefix(dir: &Path, bounds: &[u32; 8]) -> (Store, Vec<Const>) {
    let [names, syms, levels, lists, nodes, nbig, nstr, nconsts] = bounds.map(|x| x as usize);
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let mut r = R(&data, 0);
    r.u32();
    let mut lv = LevelStore::new();
    for i in 0..r.u32() as usize {
        let (t, a, b) = (r.u32(), r.u32(), r.u32());
        if i + 1 < levels {
            lv.mk(match t {
                0 => LNode::Succ(Level(a)),
                1 => LNode::Max(Level(a), Level(b)),
                2 => LNode::IMax(Level(a), Level(b)),
                _ => LNode::Param(Name(a)),
            });
        }
    }
    for i in 0..r.u32() as usize {
        let ls: Vec<Level> = (0..r.u32()).map(|_| Level(r.u32())).collect();
        if i + 1 < lists {
            lv.list(&ls);
        }
    }
    let mut bignats: Vec<BigUint> = (0..r.u32()).map(|_| BigUint::from_bytes_le(r.bytes())).collect();
    let mut lit_strs: Vec<Box<str>> = (0..r.u32()).map(|_| std::str::from_utf8(r.bytes()).unwrap().into()).collect();
    let kvs = read_kvs(&mut r);
    bignats.truncate(nbig);
    lit_strs.truncate(nstr);
    assert!(lv.len() == levels && lv.list_len() == lists && bignats.len() == nbig && lit_strs.len() == nstr, "a prefix beyond the snapshot");
    let mut ex = load_exprs(dir, Some(nodes), bignats, lit_strs, kvs);
    ex.base_limits = [names as u32, levels as u32, lists as u32, nbig as u32, nstr as u32];
    let mut r = R(const_records(dir), 0);
    let consts = (0..nconsts).map(|_| read_const::<true>(&mut r)).collect();
    (Store { names: Names::map_prefix(dir, names, syms), lv, ex, pool: MapPool::default(), fvar_alias: Default::default(), aliased_roots: Default::default(), fvar_alias_ver: 0, aliased_root_events: Vec::new() }, consts)
}

/// The term table of the snapshot in `dir` as it was after its first `nodes` terms: its table, from which the later
/// terms are removed, last first. The table keeps its size.
pub fn prefix_table(dir: &Path, nodes: usize) -> Vec<u32> {
    let path = dir.join("table.bin");
    let mut f = std::fs::File::open(&path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    let mut t = vec![0u32; f.metadata().expect("table.bin").len() as usize / 4];
    std::io::Read::read_exact(&mut f, bytemuck::cast_slice_mut(&mut t)).expect("table.bin");
    let info: &[Info] = bytemuck::cast_slice(map(&dir.join("info.bin")));
    for id in (nodes..info.len()).rev() {
        expr::table_remove_last(&mut t, id as u32, info[id].hash);
    }
    t
}

/// Sparse exports assembled from individual modules may have no common writer identity.
pub(crate) fn export_format(dir: &Path) -> std::io::Result<Option<Vec<u8>>> {
    match std::fs::read(dir.join("export-format")) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(None),
        Err(e) => Err(e),
    }
}

/// Write the snapshot of `st` and `env`, built from the module exports in `export` that `modules` records, to `dir`,
/// with the export's module list and imports. Its `modules.bin` is removed first and written last, so that only a
/// complete snapshot records its modules.
pub fn save(dir: &Path, st: &Store, env: &Env, env_names: u32, export: &Path, modules: &[ModuleRec], table: &[u32], dups: &[[u32; 2]]) -> std::io::Result<u64> {
    std::fs::create_dir_all(dir)?;
    for file in ["modules.bin", "export-format"] {
        match std::fs::remove_file(dir.join(file)) {
            Err(e) if e.kind() != std::io::ErrorKind::NotFound => return Err(e),
            _ => {}
        }
    }
    let stamp = save_names(dir, &st.names)?;
    let mut w = W(Vec::new());
    w.u32(env_names);
    // Levels and level lists.
    w.u32(st.lv.len() as u32 - 1);
    for i in 1..st.lv.len() {
        match st.lv.get(Level(i as u32)) {
            LNode::Zero => unreachable!(),
            LNode::Succ(a) => {
                w.u32(0);
                w.u32(a.0);
                w.u32(0);
            }
            LNode::Max(a, b) => {
                w.u32(1);
                w.u32(a.0);
                w.u32(b.0);
            }
            LNode::IMax(a, b) => {
                w.u32(2);
                w.u32(a.0);
                w.u32(b.0);
            }
            LNode::Param(n) => {
                w.u32(3);
                w.u32(n.0);
                w.u32(0);
            }
            LNode::MVar(_) => unreachable!(),
        }
    }
    w.u32(st.lv.list_len() as u32 - 1);
    for i in 1..st.lv.list_len() {
        let ls = st.lv.list_get(Levels(i as u32));
        w.u32(ls.len() as u32);
        for l in ls {
            w.u32(l.0);
        }
    }
    // Literals.
    w.u32(st.ex.bignats.len() as u32);
    for n in &st.ex.bignats {
        w.bytes(&n.to_bytes_le());
    }
    w.u32(st.ex.strs.len() as u32);
    for s in &st.ex.strs {
        w.bytes(s.as_bytes());
    }
    // Metadata maps.
    w.u32(st.ex.kvs.len() as u32);
    for kv in &st.ex.kvs {
        w.u32(kv.len() as u32);
        for (k, v) in kv.iter() {
            w.u32(k.0);
            match v {
                KVal::Str(s) => { w.u32(0); w.bytes(s.as_bytes()) }
                KVal::Bool(b) => { w.u32(1); w.u32(*b as u32) }
                KVal::Name(n) => { w.u32(2); w.u32(n.0) }
                KVal::Nat(n) => { w.u32(3); w.bytes(&n.to_bytes_le()) }
                KVal::Int(i) => { w.u32(4); w.bytes(&i.to_signed_bytes_le()) }
                KVal::Syntax(s) => { w.u32(5); w.bytes(&bincode::serialize(s).expect("serialize syntax")) }
            }
        }
    }
    replace(&dir.join("env.bin"), &w.0)?;
    // Constants and the constant of each name.
    let mut w = W(Vec::new());
    for c in env.consts.iter(&env.mapped, st) {
        write_const(&mut w, env, st, c);
    }
    replace_parts(&dir.join("consts.bin"), &[&crate::info::CONSTS_FORMAT.to_le_bytes(), env.imported.bytes, &w.0])?;
    replace(&dir.join("const_index.bin"), bytemuck::cast_slice(env.index.as_slice()))?;

    // Expression nodes, infos and their index.
    replace_with(&dir.join("nodes.bin"), |out| st.ex.write_nodes(out))?;
    replace_with(&dir.join("info.bin"), |out| st.ex.write_info(out))?;
    replace(&dir.join("table.bin"), bytemuck::cast_slice(table))?;
    for f in ["modules.txt", "imports.txt", "visibility.jsonl"] {
        replace(&dir.join(f), &std::fs::read(export.join(f))?)?;
    }
    replace(&dir.join("dups.bin"), bytemuck::cast_slice(dups))?;
    replace(&dir.join("modules.bin"), bytemuck::cast_slice(modules))?;
    write_wf(dir, &env.wf)?;
    write_structural(dir, &env.structural)?;
    if let Some(format) = export_format(export)? {
        replace(&dir.join("export-format"), &format)?;
    }
    Ok(stamp)
}

/// Write `bytes` to `path` as a new file renamed over the old one: snapshot files are never modified in place, so
/// that processes which mapped the old file keep reading it.
pub(crate) fn replace(path: &Path, bytes: &[u8]) -> std::io::Result<()> {
    replace_parts(path, &[bytes])
}

/// `replace` with the concatenation of `parts`.
pub(crate) fn replace_parts(path: &Path, parts: &[&[u8]]) -> std::io::Result<()> {
    replace_with(path, |out| {
        for p in parts { std::io::Write::write_all(out, p)?; }
        Ok(())
    })
}

pub(crate) fn replace_with<T>(path: &Path, write: impl FnOnce(&mut std::fs::File) -> std::io::Result<T>) -> std::io::Result<T> {
    static SERIAL: std::sync::atomic::AtomicU64 = std::sync::atomic::AtomicU64::new(0);
    let mut tmp = path.as_os_str().to_owned();
    tmp.push(format!(".{}.{}.new", std::process::id(), SERIAL.fetch_add(1, std::sync::atomic::Ordering::Relaxed)));
    let result = (|| {
        let mut f = std::fs::OpenOptions::new().read(true).write(true).create_new(true).open(&tmp)?;
        let value = write(&mut f)?;
        // A cache file whose rename survives a reboot must contain the complete payload.
        f.sync_data()?;
        drop(f);
        std::fs::rename(&tmp, path)?;
        Ok(value)
    })();
    if result.is_err() {
        let _ = std::fs::remove_file(&tmp);
    }
    result
}

/// Whether `tmp` is a temporary of `replace_with` (`NAME.PID.SERIAL.new`) whose process has exited, so that no rename
/// will publish it.
fn abandoned(tmp: &Path) -> bool {
    let Some(name) = tmp.file_name().and_then(|n| n.to_str()) else { return false };
    let mut parts = name.rsplitn(4, '.');
    let (Some("new"), Some(serial), Some(pid), Some(_)) = (parts.next(), parts.next(), parts.next(), parts.next()) else { return false };
    let (Ok(_), Ok(pid)) = (serial.parse::<u64>(), pid.parse::<u32>()) else { return false };
    pid > 0 && Path::new("/proc").is_dir() && !Path::new(&format!("/proc/{pid}")).exists()
}

#[repr(align(64))]
struct AlignedEmpty([u8; 64]);
static ALIGNED_EMPTY: AlignedEmpty = AlignedEmpty([0; 64]);

fn snapshot_mapping(path: &Path) -> Option<memmap2::Mmap> {
    let f = std::fs::File::open(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    if f.metadata().unwrap_or_else(|e| panic!("{}: {e}", path.display())).len() == 0 {
        return None;
    }
    let m = crate::artifact::map_immutable(&f).expect("mmap");
    // Lookups read a snapshot's tables scattered over them: readahead around each fault would read most of each file.
    m.advise(memmap2::Advice::Random).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    Some(m)
}

pub(crate) fn map(path: &Path) -> &'static [u8] {
    snapshot_mapping(path).map_or(&ALIGNED_EMPTY.0[..0], |map| &Box::leak(Box::new(map))[..])
}

fn load_exprs(dir: &Path, prefix: Option<usize>, bignats: Vec<BigUint>, strs: Vec<Box<str>>, kvs: Vec<Box<[(Name, KVal)]>>) -> Exprs {
    let nodes = expr::BaseNodes::from_snapshot(snapshot_mapping(&dir.join("nodes.bin")), prefix);
    let (info, table, properties) = index::load(dir, nodes.len());
    Exprs::new(Base { nodes, info, table, properties }, bignats, strs, kvs)
}

/// Write the name table of the snapshot in `dir` with a new stamp, which it returns.
pub fn save_names(dir: &Path, names: &Names) -> std::io::Result<u64> {
    names.save(dir)?;
    let t = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).expect("clock");
    let stamp = (t.as_nanos() as u64) ^ (std::process::id() as u64) << 48;
    replace(&dir.join("stamp.bin"), &stamp.to_le_bytes())?;
    Ok(stamp)
}

/// The names the terms of the snapshot in `dir` mention, without those its elaboration data added.
pub fn env_names(dir: &Path) -> Names {
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let n = R(&data, 0).u32();
    let all = Names::map_base(dir);
    let mut names = Names::new();
    for i in 1..n {
        let part = match all.part(Name(i)) {
            crate::name::Part::Str(s) => crate::name::Part::Str(names.sym(all.sym_str(s))),
            p => p,
        };
        let m = names.mk(all.prefix(Name(i)), part);
        assert_eq!(m, Name(i), "names of the environment in order");
    }
    names
}

const LAZY_DEPS_FILE: &str = "lazy_deps.bin";
const LAZY_DEPS_MAGIC: &[u8; 8] = b"LDEPS001";

/// Inputs for [`save_lazy_deps`]: a dependency snapshot backed directly by `.oleap` `Section::Constants`
/// without materializing `nodes.bin`, `info.bin`, `table.bin`, `consts.bin`, or a term index.
pub struct LazyDepsSpec<'a> {
    pub fallback_artifacts_dir: &'a Path,
    pub modules: &'a [([u8; 32], u64, u64)],
    /// `(name, mapped_mod_idx, const_idx, lparams)` in build order (deduplicated).
    pub consts: &'a [(Name, u32, u32, u32)],
    /// `(name, mapped_mod_idx, wf_idx, module_idx)`.
    pub wf_lazy: &'a [(Name, u32, u32, u32)],
    /// `(name, mapped_mod_idx, struct_idx, module_idx)`.
    pub structural_lazy: &'a [(Name, u32, u32, u32)],
    pub const_index: &'a [u32],
    pub module_recs: &'a [ModuleRec],
    pub dups: &'a [[u32; 2]],
    pub modules_txt: &'a str,
    pub imports_txt: &'a str,
    pub visibility_jsonl: &'a str,
    pub export_format: &'a str,
}

/// Write a lazy dependency snapshot to `dir`, backed by `.oleap` `Section::Constants` rather than eager node/constant tables.
pub fn save_lazy_deps(dir: &Path, names: &Names, env_names: u32, spec: &LazyDepsSpec<'_>) -> std::io::Result<u64> {
    std::fs::create_dir_all(dir)?;
    let stamp = save_names(dir, names)?;
    // Minimal env.bin: env_names plus zero levels, level lists, bignats, strs, kvs.
    let mut env_w = W(Vec::with_capacity(24));
    env_w.u32(env_names);
    for _ in 0..5 { env_w.u32(0); }
    replace(&dir.join("env.bin"), &env_w.0)?;
    // Empty base term tables: `load_exprs` yields 0 base nodes and skips building `~/.cache/leap/term-index`.
    for empty in ["nodes.bin", "info.bin", "table.bin"] {
        replace(&dir.join(empty), &[])?;
    }
    replace(&dir.join("const_index.bin"), bytemuck::cast_slice(spec.const_index))?;
    replace(&dir.join("modules.bin"), bytemuck::cast_slice(spec.module_recs))?;
    replace(&dir.join("dups.bin"), bytemuck::cast_slice(spec.dups))?;
    replace(&dir.join("modules.txt"), spec.modules_txt.as_bytes())?;
    replace(&dir.join("imports.txt"), spec.imports_txt.as_bytes())?;
    replace(&dir.join("visibility.jsonl"), spec.visibility_jsonl.as_bytes())?;
    replace(&dir.join("export-format"), spec.export_format.as_bytes())?;
    write_wf(dir, &Default::default())?;
    write_structural(dir, &Default::default())?;
    let mut w = W(Vec::new());
    w.0.extend_from_slice(LAZY_DEPS_MAGIC);
    let fallback = spec.fallback_artifacts_dir.to_str().expect("UTF-8 artifacts directory").as_bytes();
    w.bytes(fallback);
    w.u32(u32::try_from(spec.modules.len()).expect("module count fits in u32"));
    for &(hash, offset, len) in spec.modules {
        w.0.extend_from_slice(&hash);
        w.0.extend_from_slice(&offset.to_le_bytes());
        w.0.extend_from_slice(&len.to_le_bytes());
    }
    w.u32(u32::try_from(spec.consts.len()).expect("constant count fits in u32"));
    for &(name, mod_idx, const_idx, lparams) in spec.consts {
        w.u32(name.0);
        w.u32(mod_idx);
        w.u32(const_idx);
        w.u32(lparams);
    }
    w.u32(u32::try_from(spec.wf_lazy.len()).expect("wf count fits in u32"));
    for &(name, mod_idx, wf_idx, module) in spec.wf_lazy {
        w.u32(name.0);
        w.u32(mod_idx);
        w.u32(wf_idx);
        w.u32(module);
    }
    w.u32(u32::try_from(spec.structural_lazy.len()).expect("structural count fits in u32"));
    for &(name, mod_idx, struct_idx, module) in spec.structural_lazy {
        w.u32(name.0);
        w.u32(mod_idx);
        w.u32(struct_idx);
        w.u32(module);
    }
    replace(&dir.join(LAZY_DEPS_FILE), &w.0)?;
    Ok(stamp)
}

fn read_lazy_deps(
    path: &Path,
    artifacts_dir: Option<&Path>,
) -> (ImportedConstants, Vec<crate::shared::FrozenRc<MappedModule>>, rustc_hash::FxHashMap<Name, LazyWf>, rustc_hash::FxHashMap<Name, LazyStructural>) {
    let data = std::fs::read(path).unwrap_or_else(|e| panic!("{}: {e}", path.display()));
    assert!(data.len() >= 8 && &data[..8] == LAZY_DEPS_MAGIC, "{}: bad lazy_deps header", path.display());
    let mut r = R(&data, 8);
    let fallback = std::path::PathBuf::from(std::str::from_utf8(r.bytes()).expect("UTF-8 artifacts dir"));
    let store_dir = artifacts_dir.unwrap_or(&fallback);
    let n_mods = r.u32() as usize;
    let mut mapped = Vec::with_capacity(n_mods);
    for _ in 0..n_mods {
        let mut hash = [0u8; 32];
        hash.copy_from_slice(&r.0[r.1..r.1 + 32]);
        r.1 += 32;
        let offset = u64::from_le_bytes(r.0[r.1..r.1 + 8].try_into().unwrap()) as usize;
        r.1 += 8;
        let len = u64::from_le_bytes(r.0[r.1..r.1 + 8].try_into().unwrap()) as usize;
        r.1 += 8;
        mapped.push(crate::shared::FrozenRc::from(MappedModule::deferred(crate::artifact::path(store_dir, &hash), offset, len, hash)));
    }
    let n_consts = r.u32() as usize;
    let mut consts = Vec::with_capacity(n_consts);
    for _ in 0..n_consts {
        consts.push(LazyImportedMeta { name: Name(r.u32()), mod_idx: r.u32(), const_idx: r.u32(), lparams: r.u32() });
    }
    let n_wf = r.u32() as usize;
    let mut wf_lazy = rustc_hash::FxHashMap::with_capacity_and_hasher(n_wf, Default::default());
    for _ in 0..n_wf {
        let name = Name(r.u32());
        let source = (r.u32(), r.u32(), r.u32());
        wf_lazy.insert(name, LazyWf { source, decoded: OnceLock::new() });
    }
    let n_struct = r.u32() as usize;
    let mut structural_lazy = rustc_hash::FxHashMap::with_capacity_and_hasher(n_struct, Default::default());
    for _ in 0..n_struct {
        let name = Name(r.u32());
        let source = (r.u32(), r.u32(), r.u32());
        structural_lazy.insert(name, LazyStructural { source, decoded: OnceLock::new() });
    }
    assert!(r.done(), "{}: trailing bytes", path.display());
    (ImportedConstants::from_lazy(consts), mapped, wf_lazy, structural_lazy)
}

/// The snapshot in `dir` and its stamp.
pub fn load(dir: &Path) -> (Store, Env, u64) {
    load_in(dir, None)
}

/// Like [`load`], resolving lazy `.oleap` dependency artifacts against `artifacts_dir` when present.
pub fn load_in(dir: &Path, artifacts_dir: Option<&Path>) -> (Store, Env, u64) {
    let data = std::fs::read(dir.join("env.bin")).expect("env.bin");
    let mut r = R(&data, 0);
    let env_names = r.u32();
    let names = Names::map_base(dir);
    let mut lv = LevelStore::new();
    let nl = r.u32();
    for _ in 0..nl {
        let (t, a, b) = (r.u32(), r.u32(), r.u32());
        lv.mk(match t {
            0 => LNode::Succ(Level(a)),
            1 => LNode::Max(Level(a), Level(b)),
            2 => LNode::IMax(Level(a), Level(b)),
            _ => LNode::Param(Name(a)),
        });
    }
    let nlists = r.u32();
    for _ in 0..nlists {
        let k = r.u32();
        let ls: Vec<Level> = (0..k).map(|_| Level(r.u32())).collect();
        lv.list(&ls);
    }
    let nb = r.u32();
    let bignats = (0..nb).map(|_| BigUint::from_bytes_le(r.bytes())).collect();
    let ns = r.u32();
    let lit_strs = (0..ns).map(|_| std::str::from_utf8(r.bytes()).unwrap().into()).collect();
    let kvs = read_kvs(&mut r);
    assert!(r.done());
    let mut ex = load_exprs(dir, None, bignats, lit_strs, kvs);
    // What the environment's terms can mention, so that interning probes the environment's table only for nodes
    // that may be there.
    ex.base_limits = [env_names, lv.len() as u32, lv.list_len() as u32, ex.bignats.len() as u32, ex.strs.len() as u32];
    let stamp = u64::from_le_bytes(std::fs::read(dir.join("stamp.bin")).expect("stamp.bin").try_into().expect("stamp"));
    let index_path = dir.join("const_index.bin");
    let index_file = std::fs::File::open(&index_path).unwrap_or_else(|e| panic!("{}: {e}", index_path.display()));
    let index = MapVec::from_file(&index_file);
    let lazy_path = dir.join(LAZY_DEPS_FILE);
    let (imported, mapped, wf_lazy, structural_lazy) = if lazy_path.is_file() {
        let (imp, mods, wf, st_lazy) = read_lazy_deps(&lazy_path, artifacts_dir);
        (Arc::new(imp), mods.into(), wf.into_iter().collect(), st_lazy.into_iter().collect())
    } else {
        (Arc::new(ImportedConstants::read(const_records(dir))), Default::default(), Default::default(), Default::default())
    };
    let env = Env { imported, consts: LocalConstants::default(),
        mapped, frozen_mapped: 0, index, zygote_index: Default::default(), zygote_index_base: usize::MAX,
        index_base: Arc::new(IndexBase::File(index_file)), wf: read_wf(dir).expect("wf.bin").into(),
        structural: read_structural(dir).expect("structural.bin").into(), wf_lazy,
        structural_lazy, lane_decoded: None, consts_fork_len: 0, lane_memos: None, lane_wf: None, lane_structural: None, lane_index_overrides: Default::default(), lane_index_tail_base: usize::MAX, lane_index_tail: Vec::new(), override_filter: Box::new([0u64; 256]), override_filter_epoch: 0, revisions: MapVec::default(),
        revision: 0, last_walk: None, repeated: Default::default(), kernel_only: Default::default() };
    (Store { names, lv, ex, pool: MapPool::default(), fvar_alias: Default::default(), aliased_roots: Default::default(), fvar_alias_ver: 0, aliased_root_events: Vec::new() }, env, stamp)
}

/// Recompute the hashes of a snapshot's nodes and its index (after a change of `hash_node`).
pub fn rehash(dir: &Path) -> std::io::Result<()> {
    let nodes: &[Node] = bytemuck::cast_slice(map(&dir.join("nodes.bin")));
    let old: &[Info] = bytemuck::cast_slice(map(&dir.join("info.bin")));
    let info: Vec<Info> = nodes.iter().zip(old).map(|(n, i)| Info { hash: expr::hash_node(n), data: i.data }).collect();
    let table = expr::build_table(info.len(), info.iter().map(|inf| inf.hash));
    replace(&dir.join("info.bin"), bytemuck::cast_slice(&info))?;
    replace(&dir.join("table.bin"), bytemuck::cast_slice(&table))
}

fn write_const(w: &mut W, env: &Env, st: &Store, c: &Const) {
    w.u32(c.name.0);
    w.names(&c.lparams);
    w.u32(c.ty.0);
    w.u32(c.unsafe_ as u32);
    match &c.kind {
        Kind::Axiom => w.u32(0),
        Kind::Def { value, hints, all, partial } => {
            w.u32(1);
            w.u32(value.0);
            match hints {
                Hints::Opaque => w.u32(0),
                Hints::Abbrev => w.u32(1),
                Hints::Regular(h) => {
                    w.u32(2);
                    w.u32(*h)
                }
            }
            w.u32(*partial as u32);
            w.block(all);
        }
        Kind::Thm { value, all } => {
            w.u32(2);
            w.u32(env.thm_value(st, value).0);
            w.block(all);
        }
        Kind::Opaque { value, all } => {
            w.u32(3);
            w.u32(value.0);
            w.block(all);
        }
        Kind::Quot(k) => {
            w.u32(4);
            w.u32(*k as u32);
        }
        Kind::Induct { nparams, nindices, all, ctors, is_rec, reflexive, nnested } => {
            w.u32(5);
            w.u32(*nparams);
            w.u32(*nindices);
            w.names(all);
            w.names(ctors);
            w.u32(*is_rec as u32);
            w.u32(*reflexive as u32);
            w.u32(*nnested);
        }
        Kind::Ctor { induct, cidx, nparams, nfields } => {
            w.u32(6);
            w.u32(induct.0);
            w.u32(*cidx);
            w.u32(*nparams);
            w.u32(*nfields);
        }
        Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k } => {
            w.u32(7);
            w.names(all);
            w.u32(*nparams);
            w.u32(*nindices);
            w.u32(*nmotives);
            w.u32(*nminors);
            w.u32(*k as u32);
            w.u32(rules.len() as u32);
            for r in rules {
                w.u32(r.ctor.0);
                w.u32(r.nfields);
                w.u32(r.rhs.0);
            }
        }
    }
}

/// Scan and decode share the record layout. Scanning advances over counted arrays without allocating them.
fn record_array<const DECODE: bool, T>(r: &mut R, words: usize, read: impl Fn(&mut R) -> T) -> Vec<T> {
    let count = r.u32() as usize;
    if DECODE { return (0..count).map(|_| read(r)).collect(); }
    r.1 += count * words * 4;
    assert!(r.1 <= r.0.len(), "truncated constant array");
    Vec::new()
}

/// A block as `W::block` writes it.
fn read_block<const DECODE: bool>(r: &mut R, name: Name) -> Block {
    let all = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
    if all.is_empty() { Block::Alone } else { Block::of(name, all) }
}

fn read_const<const DECODE: bool>(r: &mut R) -> Const {
    let name = Name(r.u32());
    let lparams = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
    let ty = Expr(r.u32());
    let unsafe_ = r.u32() != 0;
    let kind = match r.u32() {
        0 => Kind::Axiom,
        1 => {
            let value = Expr(r.u32());
            let hints = match r.u32() {
                0 => Hints::Opaque,
                1 => Hints::Abbrev,
                _ => Hints::Regular(r.u32()),
            };
            let partial = r.u32() != 0;
            Kind::Def { value, hints, all: read_block::<DECODE>(r, name), partial }
        }
        2 => Kind::Thm { value: LazyExpr::ready(Expr(r.u32())), all: read_block::<DECODE>(r, name) },
        3 => Kind::Opaque { value: Expr(r.u32()), all: read_block::<DECODE>(r, name) },
        4 => Kind::Quot(r.u32() as u8),
        5 => Kind::Induct {
            nparams: r.u32(),
            nindices: r.u32(),
            all: record_array::<DECODE, _>(r, 1, |r| Name(r.u32())),
            ctors: record_array::<DECODE, _>(r, 1, |r| Name(r.u32())),
            is_rec: r.u32() != 0,
            reflexive: r.u32() != 0,
            nnested: r.u32(),
        },
        6 => Kind::Ctor { induct: Name(r.u32()), cidx: r.u32(), nparams: r.u32(), nfields: r.u32() },
        _ => {
            let all = record_array::<DECODE, _>(r, 1, |r| Name(r.u32()));
            let nparams = r.u32();
            let nindices = r.u32();
            let nmotives = r.u32();
            let nminors = r.u32();
            let k = r.u32() != 0;
            let rules = record_array::<DECODE, _>(r, 3, |r| RecRule { ctor: Name(r.u32()), nfields: r.u32(), rhs: Expr(r.u32()) });
            Kind::Rec { all, nparams, nindices, nmotives, nminors, rules, k }
        }
    };
    Const { name, lparams, ty, kind, unsafe_ }
}

/// Retain the metadata carried by module exports throughout the expression.
pub fn strip_unexported_mdata(st: &mut Store, e: Expr) -> Expr {
    st.strip_mdata_if(e, &|st, kv| !st.is_exported_mdata(kv))
}

#[cfg(test)]
mod structural_source_tests {
    use super::*;

    #[test]
    fn published_constant_index_switches_between_branches() {
        let declaration = |id| Const {
            name: Name(id), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false,
        };
        let mut env = Env::new(vec![declaration(1)]);
        let first = env.push(declaration(2));
        let one = env.publish();
        env.select(0);
        let second = env.push(declaration(2));
        let third = env.push(declaration(3));
        let two = env.publish();
        drop(env);
        std::thread::spawn(move || {
            let mut reader = one.reader();
            assert_eq!(reader.find(Name(1)), Some(0));
            assert_eq!(reader.find(Name(2)), Some(first));
            assert_eq!(reader.find(Name(3)), None);
            reader.select(&two);
            assert_eq!(reader.find(Name(2)), Some(second));
            assert_eq!(reader.find(Name(3)), Some(third));
            reader.select(&one);
            assert_eq!(reader.find(Name(2)), Some(first));
            assert_eq!(reader.find(Name(3)), None);
        }).join().unwrap();
    }

    #[test]
    fn published_constants_hold_their_prefix_across_growth() {
        let declaration = |id| Const {
            name: Name(id), lparams: Vec::new(), ty: Expr(0), kind: Kind::Axiom, unsafe_: false,
        };
        let mut env = Env::new((1..CONSTANT_CHUNK as u32).map(declaration).collect());
        let view = env.publish();
        env.push(declaration(CONSTANT_CHUNK as u32));
        env.push(declaration(CONSTANT_CHUNK as u32 + 1));
        let st = Store::empty();
        let last = CONSTANT_CHUNK - 2;
        let address = env.at(&st, last) as *const Const as usize;
        drop(env);
        std::thread::spawn(move || {
            let constant = view.at(last).unwrap();
            assert_eq!(constant as *const Const as usize, address);
            assert_eq!(constant.name, Name(last as u32 + 1));
            assert!(view.at(last + 1).is_none());
        }).join().unwrap();
    }


    #[test]
    fn released_snapshot_pages_still_read_the_open_inode() {
        let dir = std::env::temp_dir().join(format!("leap-release-nodes-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("nodes.bin");
        let nodes: Vec<_> = (0..4096).map(|i| Node::of(expr::E::Nat(i))).collect();
        replace(&path, bytemuck::cast_slice(&nodes)).unwrap();
        let mut view = expr::BaseNodes::from_snapshot(snapshot_mapping(&path), Some(3500));
        assert_eq!(&*view, &nodes[..3500]);
        replace(&path, &[]).unwrap();
        view.release_pages();
        assert_eq!(&*view, &nodes[..3500]);
        assert!(snapshot_mapping(&path).is_none());
        std::fs::remove_dir_all(dir).unwrap();
    }

    #[test]
    fn mapped_constants_decode_only_the_selected_record() {
        let c = |n, kind| Const { name: Name(n), lparams: vec![Name(10), Name(11)], ty: Expr(13), unsafe_: false, kind };
        let cs = [
            c(1, Kind::Rec { all: vec![Name(5)], nparams: 1, nindices: 2, nmotives: 3, nminors: 4,
                rules: vec![RecRule { ctor: Name(7), nfields: 2, rhs: Expr(8) }], k: true }),
            c(2, Kind::Induct { nparams: 1, nindices: 0, all: vec![Name(5)], ctors: vec![Name(7), Name(8)],
                is_rec: true, reflexive: false, nnested: 2 }),
            c(3, Kind::Def { value: Expr(16), hints: Hints::Regular(9), all: Block::Alone, partial: false }),
            c(4, Kind::Def { value: Expr(17), hints: Hints::Opaque, all: Block::Mutual(vec![Name(4), Name(6)]), partial: true }),
            c(5, Kind::Thm { value: LazyExpr::ready(Expr(18)), all: Block::Mutual(vec![Name(9), Name(5)]) }),
            c(6, Kind::Opaque { value: Expr(19), all: Block::Alone }),
        ];
        let st = Store::empty();
        let env = Env::new(Vec::new());
        let mut wire = W(Vec::new());
        for decl in &cs { write_const(&mut wire, &env, &st, decl); }
        let base = ImportedConstants::read(wire.0.leak());
        assert_eq!(base.starts.len(), cs.len());
        assert!(base.decoded.iter().all(|cell| cell.get().is_none()));
        for i in (0..cs.len()).rev() {
            assert!(base.decoded[i].get().is_none());
            std::thread::scope(|scope| {
                let reader = scope.spawn(|| base.get(i));
                let decoded = base.get(i);
                assert!(std::ptr::eq(reader.join().unwrap(), decoded));
            });
            let mut encoded = W(Vec::new());
            write_const(&mut encoded, &env, &st, base.get(i));
            let end = base.starts.get(i + 1).copied().unwrap_or(base.bytes.len());
            assert_eq!(encoded.0, &base.bytes[base.starts[i]..end]);
            assert!(std::ptr::eq(base.get(i), base.get(i)));
            assert_eq!(base.get(i).all(), cs[i].all());
        }
        let at = |n: u32| cs.iter().position(|c| c.name == Name(n)).unwrap();
        assert!(matches!(base.get(at(4)).kind, Kind::Def { partial: true, .. }));
        assert_eq!(base.get(at(3)).all(), &[Name(3)]);
    }

    #[test]
    fn structural_equation_source_survives_snapshot_transport() {
        let mut st = Store::empty();
        let n = st.names.of("source");
        let ty = st.prop();
        let info = StructuralEqnInfo { lparams: vec![n], ty, value: ty, decl_names: vec![n],
            rec_arg_pos: 2, num_fixed: 1, perms: vec![vec![Some(0), None]],
            rev_deps: vec![vec![vec![1], vec![]]], module: 17 };
        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let dir = std::env::temp_dir().join(format!("leap-structural-{}-{nonce}", std::process::id()));
        std::fs::create_dir(&dir).unwrap();
        write_structural(&dir, &rustc_hash::FxHashMap::from_iter([(n, info.clone())])).unwrap();
        let actual = read_structural(&dir).unwrap().remove(&n).unwrap();
        std::fs::remove_dir_all(dir).unwrap();
        assert_eq!(actual.lparams, info.lparams);
        assert_eq!(actual.ty, info.ty);
        assert_eq!(actual.value, info.value);
        assert_eq!(actual.decl_names, info.decl_names);
        assert_eq!(actual.rec_arg_pos, info.rec_arg_pos);
        assert_eq!(actual.num_fixed, info.num_fixed);
        assert_eq!(actual.perms, info.perms);
        assert_eq!(actual.rev_deps, info.rev_deps);
        assert_eq!(actual.module, info.module);
    }

    #[test]
    fn an_entered_revision_is_left_as_select_leaves_it() {
        let c = |n: u32| Const { name: Name(n), lparams: Vec::new(), ty: expr::Expr(0), kind: Kind::Axiom, unsafe_: false };
        let mut env = Env::new(Vec::new());
        for n in 1..4 { env.push(c(n)); }
        let frozen = env.revision();
        env.forget(Name(2));
        for n in 4..7 { env.push(c(n)); }
        let index = |env: &Env| (0..8).map(|n| env.index_of(Name(n))).collect::<Vec<_>>();
        let module = (env.revision(), index(&env));
        let mut expected = Env::new(Vec::new());
        for n in 1..4 { expected.push(c(n)); }
        for _ in 0..2 {
            let walk = env.enter(frozen);
            assert_eq!(env.revision(), frozen);
            assert_eq!(index(&env), index(&expected));
            env.push(c(7));
            env.forget(Name(1));
            env.leave(&walk);
            assert_eq!((env.revision(), index(&env)), module);
        }
    }

    #[test]
    fn lazy_deps_snapshot_decodes_constants_and_proofs_on_demand() {
        let mut st = Store::empty();
        let u = st.names.of("u");
        let a_name = st.names.of("LazyDeps.A");
        let thm_name = st.names.of("LazyDeps.thm");
        let wf_name = st.names.of("LazyDeps.f");
        let prop = st.prop();
        let proof = st.cnst(a_name, &[]);
        let ax = Const { name: a_name, lparams: vec![u], ty: prop, kind: Kind::Axiom, unsafe_: false };
        let thm = Const { name: thm_name, lparams: vec![], ty: prop, kind: Kind::Thm { value: proof.into(), all: Block::Alone }, unsafe_: false };
        let wf = WfEqnInfo {
            lparams: vec![], ty: prop, value: proof, decl_names: vec![a_name],
            non_rec: wf_name, num_fixed: 1, perms: vec![vec![Some(0)]], rev_deps: vec![vec![vec![]]], module: 0,
        };
        let mut env = Env::new(vec![ax, thm]);
        env.wf.insert(a_name, wf.clone());
        let cs: Vec<&Const> = (0..env.len()).map(|i| env.at(&st, i)).collect();
        let const_bytes = crate::build::const_section::write(&st, &cs, &env);
        assert_eq!(crate::build::const_section::ConstSection::parse(&const_bytes).unwrap().wf_count(), 1);

        let nonce = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH).unwrap().as_nanos();
        let root = std::env::temp_dir().join(format!("leap-lazy-deps-{}-{nonce}", std::process::id()));
        let store_dir = root.join("artifacts");
        let snap_dir = root.join("snap");
        let header = crate::artifact::Header {
            module: "LazyDeps".into(), origin: crate::artifact::Origin::Built, base: [0; 32], direct: vec![],
        };
        let hash = crate::artifact::store(&store_dir, &header, &[], &[(crate::artifact::Section::Constants, &const_bytes)]).unwrap();
        let art = crate::artifact::Artifact::open(&store_dir, &hash).unwrap();
        let (off, len, _) = art.place(crate::artifact::Section::Constants).unwrap();
        drop(art);

        let max_n = a_name.0.max(thm_name.0) as usize + 1;
        let mut const_index = vec![u32::MAX; max_n];
        const_index[a_name.0 as usize] = 0;
        const_index[thm_name.0 as usize] = 1;
        let spec = LazyDepsSpec {
            fallback_artifacts_dir: &store_dir,
            modules: &[(hash, off as u64, len as u64)],
            consts: &[(a_name, 0, 0, 1), (thm_name, 0, 1, 0)],
            wf_lazy: &[(a_name, 0, 0, 0)],
            structural_lazy: &[],
            const_index: &const_index,
            module_recs: &[ModuleRec { hash: 0, bounds: [0, 0, 0, 0, 0, 0, 0, 2] }],
            dups: &[],
            modules_txt: "LazyDeps\n",
            imports_txt: "\n",
            visibility_jsonl: "{\"module\":false,\"absent\":[],\"axioms\":[]}\n",
            export_format: "leap-artifact-test\n",
        };
        save_lazy_deps(&snap_dir, &st.names, st.names.len() as u32, &spec).unwrap();
        assert_eq!(std::fs::metadata(snap_dir.join("nodes.bin")).unwrap().len(), 0);
        assert!(!snap_dir.join("consts.bin").exists());

        let (st2, env2, _) = load_in(&snap_dir, Some(&store_dir));
        assert_eq!(env2.imported_len(), 2);
        assert_eq!(env2.len(), 2);
        assert_eq!(env2.lparam_count(a_name), Some(1));
        assert_eq!(env2.lparam_count(thm_name), Some(0));
        // `Meta::contains` checks constant presence without decoding lazy `Section::Constants` payloads.
        let m2 = crate::meta::Meta::new(st2, env2, crate::info::Info::default());
        assert!(m2.contains(a_name));
        assert!(m2.env.imported.get_if_decoded(0).is_none(), "Meta::contains must not decode lazy constants");
        assert!(!m2.contains(wf_name));
        let (st2, env2) = (m2.st, m2.env);
        // Theorem decodes without materializing its proof; `thm_value` materializes it on demand.
        let c_thm = env2.get(&st2, thm_name).unwrap();
        assert!(c_thm.value_if_ready().is_none(), "lazy theorem proof must stay unmaterialized until read");
        let materialized = env2.value(&st2, c_thm).unwrap();
        assert_eq!(st2.ex.get(materialized), expr::E::Const(a_name, Levels(0)));
        assert_eq!(c_thm.value_if_ready(), Some(materialized));
        let wf2 = env2.wf_get(&st2, a_name).unwrap();
        assert_eq!(wf2.num_fixed, 1);
        assert_eq!(wf2.non_rec, wf_name);

        // In a forked lane (`layer_for_lane`), lazy decodes go to the per-lane side cache without writing
        // into the inherited `AtomicPtr`/`OnceLock` slot arrays.
        let (st3, mut env3, _) = load_in(&snap_dir, Some(&store_dir));
        env3.layer_for_lane();
        let c_a = env3.get(&st3, a_name).unwrap();
        assert_eq!(c_a.name, a_name);
        assert!(env3.imported.decoded[0].get().is_none(), "lane decode must not write inherited OnceLock");
        assert!(std::ptr::eq(c_a, env3.get(&st3, a_name).unwrap()));
        let wf3 = env3.wf_get(&st3, a_name).unwrap();
        assert_eq!(wf3.non_rec, wf_name);
        assert!(env3.wf_lazy.get(&a_name).unwrap().decoded.get().is_none(), "lane wf decode must not write inherited OnceLock");
        std::fs::remove_dir_all(root).unwrap();
    }

    #[test]
    fn tcache_grows_twofold_and_preserves_entries() {
        let mut cache = TCache::new();
        cache.begin();
        assert_eq!(cache.slots.len(), 1 << TCACHE_MIN_BITS);
        let n = 1 << (TCACHE_MIN_BITS + 1);
        for i in 0..n {
            cache.put(Expr(i as u32), i as u32, Expr((i + 1) as u32));
        }
        // Twofold growth (not fourfold) keeps capacity proportional to entries inserted.
        assert!(cache.slots.len() <= (1 << (TCACHE_MIN_BITS + 3)), "unexpectedly large TCache: {}", cache.slots.len());
        for i in 0..n {
            assert_eq!(cache.get(Expr(i as u32), i as u32), Some(Expr((i + 1) as u32)));
        }
        cache.begin();
        assert_eq!(cache.get(Expr(0), 0), None);
    }

    #[test]
    fn local_meta_is_12_bytes_chunked_and_handles_wide_lparams() {
        assert_eq!(std::mem::size_of::<LocalMeta>(), 12);
        let mut lc = LocalConstants::default();
        for i in 0..(LOCAL_META_CHUNK + 17) {
            let lparams = if i == 3 { 0 } else if i == 5 { 254 } else if i == 7 { 255 } else if i == 9 { 1024 } else { (i % 12) as u32 };
            lc.push_lazy(Name(i as u32 + 1), ((i % 999) as u32, i as u32), lparams);
        }
        assert_eq!(lc.len(), LOCAL_META_CHUNK + 17);
        assert_eq!(lc.name_at(0), Name(1));
        assert_eq!(lc.lparam_count(3), 0);
        assert_eq!(lc.lparam_count(5), 254);
        assert_eq!(lc.lparam_count(7), 255);
        assert_eq!(lc.lparam_count(9), 1024);
        assert_eq!(lc.meta_at(LOCAL_META_CHUNK + 16).source(), (((LOCAL_META_CHUNK + 16) % 999) as u32, (LOCAL_META_CHUNK + 16) as u32));
        lc.push(Const {
            name: Name(999_999),
            lparams: (0..300).map(|k| Name(k)).collect(),
            ty: Expr(0),
            kind: Kind::Axiom,
            unsafe_: false,
        });
        let eager_idx = lc.len() - 1;
        assert_eq!(lc.name_at(eager_idx), Name(999_999));
        assert_eq!(lc.lparam_count(eager_idx), 300);
        assert_eq!(lc.meta_at(eager_idx).source(), (u32::MAX, 0));
    }
}
