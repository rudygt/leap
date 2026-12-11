//! Lazy subtrees of a simp theorem or instance trie's root. An import fold alters the root map at each entry's first
//! key as Lean's `insertKeyValue` does, but the value it stores for the key is a persistent external object
//! ([`LazyTrie`], kind `K_LAZY_TRIE` for simp theorems or `K_LAZY_INST_TRIE` for instances) standing in for that key's
//! subtree: the subtree it continues and the entries to insert into it, in fold order. The subtree is built, by the
//! same insertion, when something reads the object's fields through the host's projection protocol. A module whose Lean
//! code never looks under a key never builds it.
//!
//! A fold appends to the objects it made itself until its state is kept (a checkpoint or the fold's end, [`seal`]);
//! after that, an object stands for a fixed prefix of its entries, and a later fold that adds under the key makes a new
//! object continuing the list. So does an insertion outside a fold under a key whose subtree is not built yet (a
//! module's own theorems/instances, attributes Lean code adds), its object sealed at once; under a built one it inserts
//! into the built subtree. Everything an object refers to is persistent, so reference counts, `reset` and the object
//! walkers never reach into it, and its subtree, once built, lives as long as the process.
use super::{create, insert, InstanceEntry, SimpTheorem, Value};
use super::super::H;
use crate::core::Core;
use lean_rt::containers::{External, ExternalKind, StandIn};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::Array;
use lean_rt::views::{self as lean, DiscrKey, DiscrTrie};
use std::cell::{Cell, RefCell};
use std::rc::Rc;

/// External objects standing for a lazy subtree of a simp theorem trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_TRIE: usize = 19;
/// External objects standing for a lazy subtree of an instance trie's root.
pub(in crate::elab::lean_meta) const K_LAZY_INST_TRIE: usize = 21;

pub(super) trait LazyValue: Value + Sized {
    const KIND: usize;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>);
    fn lane_built_get(tries: &LazyTries, key: usize) -> Option<Ref<'static, DiscrTrie<Self::Lean>>>;
    fn lane_built_insert(tries: &mut LazyTries, key: usize, built: Ref<'static, DiscrTrie<Self::Lean>>);
}

impl LazyValue for SimpTheorem {
    const KIND: usize = K_LAZY_TRIE;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>) {
        tries.open_simp.push(o);
    }
    fn lane_built_get(tries: &LazyTries, key: usize) -> Option<Ref<'static, DiscrTrie<Self::Lean>>> {
        tries.lane_built_simp.get(&key).copied()
    }
    fn lane_built_insert(tries: &mut LazyTries, key: usize, built: Ref<'static, DiscrTrie<Self::Lean>>) {
        tries.lane_built_simp.insert(key, built);
    }
}

impl LazyValue for InstanceEntry {
    const KIND: usize = K_LAZY_INST_TRIE;
    fn push_open(tries: &mut LazyTries, o: Ref<'static, External<LazyTrie<Self>>>) {
        tries.open_inst.push(o);
    }
    fn lane_built_get(tries: &LazyTries, key: usize) -> Option<Ref<'static, DiscrTrie<Self::Lean>>> {
        tries.lane_built_inst.get(&key).copied()
    }
    fn lane_built_insert(tries: &mut LazyTries, key: usize, built: Ref<'static, DiscrTrie<Self::Lean>>) {
        tries.lane_built_inst.insert(key, built);
    }
}

type SimpTrie = DiscrTrie<lean::MetaSimpTheorem>;
type Entry<T> = (Ref<'static, Array<DiscrKey>>, Ref<'static, T>);
type Lazy<'a, V> = Ref<'a, External<LazyTrie<V>>>;

/// Entries to insert under one root key, in fold order, shared by the objects standing for its prefixes; with the
/// subtrees built so far, by the number of entries they hold.
struct Pending<T> {
    entries: Vec<Entry<T>>,
    built: Vec<(usize, Ref<'static, DiscrTrie<T>>)>,
}

/// A lazy subtree: the first `len` entries of `pending` inserted into `base`.
pub(super) struct LazyTrie<V: LazyValue> {
    base: Option<Ref<'static, DiscrTrie<V::Lean>>>,
    pending: RefCell<Rc<RefCell<Pending<V::Lean>>>>,
    len: Cell<usize>,
    /// Whether the running fold may still append to this object.
    open: Cell<bool>,
    built: Cell<Option<Ref<'static, DiscrTrie<V::Lean>>>>,
    /// Check mode only: the subtree as the eager fold builds it.
    eager: Cell<Option<Ref<'static, DiscrTrie<V::Lean>>>>,
    /// Frozen zygote snapshot of `pending` set on `seal()` so forked lanes read without touching `RefCell`.
    frozen_pending: Cell<Option<&'static Pending<V::Lean>>>,
    /// Whether this object was allocated in a forked lane (safe to mutate in place).
    lane_owned: bool,
}

impl<V: LazyValue> ExternalKind for LazyTrie<V> {
    const KIND: usize = V::KIND;
}

impl<V: LazyValue> StandIn for LazyTrie<V> {
    type For = DiscrTrie<V::Lean>;
}

/// The state of the import fold that makes lazy subtrees, and their counts.
#[derive(Default)]
pub(in crate::elab::lean_meta) struct LazyTries {
    open_simp: Vec<Lazy<'static, SimpTheorem>>,
    open_inst: Vec<Lazy<'static, InstanceEntry>>,
    /// Whether the call running is an import fold's `addEntry`, whose root alterations defer.
    pub(in crate::elab::lean_meta) folding: bool,
    made: usize,
    forced: usize,
    /// Check mode (`LEAP_SIMP_VIEW=check`): each object also keeps the eager subtree, and is built and compared with
    /// it once its entries are fixed.
    check: Option<bool>,
    lane_mode: bool,
    lane_built_simp: rustc_hash::FxHashMap<usize, Ref<'static, DiscrTrie<lean::MetaSimpTheorem>>>,
    lane_built_inst: rustc_hash::FxHashMap<usize, Ref<'static, DiscrTrie<lean::MetaInstanceEntry>>>,
}

impl LazyTries {
    pub(in crate::elab::lean_meta) fn layer_for_lane(&mut self) {
        self.lane_mode = true;
        let old_s = std::mem::take(&mut self.open_simp);
        let old_i = std::mem::take(&mut self.open_inst);
        let old_bs = std::mem::take(&mut self.lane_built_simp);
        let old_bi = std::mem::take(&mut self.lane_built_inst);
        std::mem::forget((old_s, old_i, old_bs, old_bi));
    }

    #[allow(dead_code)]
    pub(in crate::elab::lean_meta) fn view(sealed: &'static Self) -> Self {
        assert!(!sealed.lane_mode, "a module's tries over another's");
        Self { open_simp: Vec::new(), open_inst: Vec::new(), folding: sealed.folding, made: sealed.made, forced: sealed.forced,
            check: sealed.check, lane_mode: true, lane_built_simp: Default::default(), lane_built_inst: Default::default() }
    }

    /// Lazy subtrees made and built.
    pub(in crate::elab::lean_meta) fn counts(&self) -> (usize, usize) { (self.made, self.forced) }

    fn make<V: LazyValue>(&mut self, lazy: LazyTrie<V>) -> Lazy<'static, V> {
        let open = lazy.open.get();
        let o = Obj::<External<LazyTrie<V>>>::new_persistent(lazy);
        if open { V::push_open(self, o); }
        self.made += 1;
        o
    }
}

#[inline(always)]
fn persist_ref<T>(r: Ref<T>) -> Ref<'static, T> {
    if r.is_persistent() {
        r.lasting()
    } else {
        r.to_owned().persist()
    }
}

/// Fast path during an import fold: if `child` is already an open lazy subtree (not in check mode), append
/// `(keys, value)` directly in place without touching the enclosing HAMT node.
#[inline]
pub(super) fn try_append_open<V: LazyValue>(
    child: Ref<DiscrTrie<V::Lean>>,
    keys: Ref<Array<DiscrKey>>,
    value: Ref<V::Lean>,
) -> bool {
    let Some(l) = child.external::<LazyTrie<V>>() else { return false };
    let t = l.get();
    if !t.open.get() { return false; }
    let entry = (persist_ref(keys), persist_ref(value));
    let len = t.len.get();
    let mut pending_ref = t.pending.borrow_mut();
    if pending_ref.borrow().entries.len() == len {
        pending_ref.borrow_mut().entries.push(entry);
    } else {
        let next = continued(&pending_ref, len, false);
        next.borrow_mut().entries.push(entry);
        *pending_ref = next;
    }
    t.len.set(len + 1);
    true
}

/// Whether inserting under a root value defers: always in an import fold, else into a lazy subtree not built yet.
pub(super) fn defers<V: LazyValue>(lazy: &LazyTries, child: Option<Ref<DiscrTrie<V::Lean>>>) -> bool {
    lazy.folding || child.and_then(|c| c.external::<LazyTrie<V>>()).is_some_and(|l| l.get().built.get().is_none())
}

/// The root value under the entry's first key after a deferred insertion of it ([`defers`]) into `child`, the value
/// there before (none when the key is new): a lazy subtree with the entry appended, open to further appends only in
/// an import fold.
pub(super) fn defer<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, child: Option<Obj<DiscrTrie<V::Lean>>>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>) -> R<Obj<DiscrTrie<V::Lean>>> {
    let check = checking(rt);
    let lazy_child = child.as_ref().and_then(|c| c.borrow().external::<LazyTrie<V>>());
    let eager = if check {
        let before = match lazy_child {
            Some(l) => l.get().eager.get(),
            None => child.as_ref().map(|c| c.clone().persist()),
        };
        let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
        let built = match before {
            Some(b) => insert::<C, V>(rt, keys, value, 1, b.to_owned()),
            None => Ok(create::<C, V>(rt, keys, value, 1)),
        };
        rt.host.exts.lazy_tries.folding = folding;
        Some(built?.persist())
    } else { None };
    let entry = (persist_ref(keys), persist_ref(value));
    let open = rt.host.exts.lazy_tries.folding;
    let lane_mode = rt.host.exts.lazy_tries.lane_mode;
    let next = match lazy_child {
        Some(l) => {
            let t = l.get();
            let len = t.len.get();
            let can_mutate = t.lane_owned || !lane_mode;
            if can_mutate && t.open.get() && open {
                let mut pending_ref = t.pending.borrow_mut();
                if pending_ref.borrow().entries.len() == len {
                    pending_ref.borrow_mut().entries.push(entry);
                } else {
                    let next = continued(&pending_ref, len, !can_mutate);
                    next.borrow_mut().entries.push(entry);
                    *pending_ref = next;
                }
                t.len.set(len + 1);
                t.eager.set(eager);
                None
            } else {
                let pending = if !can_mutate && let Some(p) = t.frozen_pending.get() {
                    let entries = p.entries[..len].to_vec();
                    let built = p.built.iter().filter(|(n, _)| *n <= len).copied().collect();
                    Rc::new(RefCell::new(Pending { entries, built }))
                } else {
                    continued(&t.pending.borrow(), len, !can_mutate)
                };
                pending.borrow_mut().entries.push(entry);
                Some(LazyTrie { base: t.base, pending: RefCell::new(pending), len: Cell::new(len + 1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager), frozen_pending: Cell::new(None), lane_owned: lane_mode })
            }
        }
        None => {
            let pending = Rc::new(RefCell::new(Pending { entries: vec![entry], built: Vec::new() }));
            let base = child.as_ref().map(|c| c.clone().persist());
            Some(LazyTrie { base, pending: RefCell::new(pending), len: Cell::new(1), open: Cell::new(open), built: Cell::new(None), eager: Cell::new(eager), frozen_pending: Cell::new(None), lane_owned: lane_mode })
        }
    };
    let Some(next) = next else {
        return Ok(child.expect("the lazy subtree appended to"));
    };
    let made = rt.host.exts.lazy_tries.make(next);
    if !open && check {
        compare::<C, V>(rt, made)?;
    }
    Ok(made.stand_in().to_owned())
}

/// Fast-path append into an already-open `LazyTrie` during an import fold (`!checking`),
/// avoiding any `PersistentHashMap` / `PhmNode` / `PhmEntry` mutation along the root path.
pub(super) fn append_open<V: LazyValue>(l: Lazy<'_, V>, keys: Ref<Array<DiscrKey>>, value: Ref<V::Lean>) {
    let t = l.get();
    debug_assert!(t.open.get());
    let entry = (keys.to_owned().persist(), value.to_owned().persist());
    let len = t.len.get();
    {
        let rc = t.pending.borrow();
        let mut p = rc.borrow_mut();
        if p.entries.len() == len {
            p.entries.push(entry);
            t.len.set(len + 1);
            return;
        }
    }
    let pending = continued(&t.pending.borrow(), len, false);
    pending.borrow_mut().entries.push(entry);
    *t.pending.borrow_mut() = pending;
    t.len.set(len + 1);
}

#[inline]
pub(super) fn is_open<V: LazyValue>(child: Ref<DiscrTrie<V::Lean>>) -> Option<Lazy<'_, V>> {
    let l = child.external::<LazyTrie<V>>()?;
    l.get().open.get().then_some(l)
}

pub(super) fn checking<C: Core>(rt: &mut Rt<H<C>>) -> bool {
    *rt.host.exts.lazy_tries.check.get_or_insert_with(|| std::env::var("LEAP_SIMP_VIEW").is_ok_and(|v| v == "check"))
}

/// The entry list to append to for an object of `len` entries: its own when nothing else appended past it, else a
/// copy of its prefix.
fn continued<T>(pending: &Rc<RefCell<Pending<T>>>, len: usize, force_copy: bool) -> Rc<RefCell<Pending<T>>> {
    if !force_copy && pending.borrow().entries.len() == len { return pending.clone(); }
    let p = pending.borrow();
    let entries = p.entries[..len].to_vec();
    let built = p.built.iter().filter(|(n, _)| *n <= len).copied().collect();
    Rc::new(RefCell::new(Pending { entries, built }))
}

/// The fold's state is kept: the objects it made stand for what they hold now.
pub(in crate::elab::lean_meta) fn seal<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let sealed_simp: Vec<Lazy<'static, SimpTheorem>> = rt.host.exts.lazy_tries.open_simp.drain(..).collect();
    let sealed_inst: Vec<Lazy<'static, InstanceEntry>> = rt.host.exts.lazy_tries.open_inst.drain(..).collect();
    let in_lane = rt.host.exts.lazy_tries.lane_mode;
    for l in &sealed_simp {
        let t = l.get();
        t.open.set(false);
        if !in_lane && t.frozen_pending.get().is_none() {
            let p = t.pending.borrow();
            let pb = p.borrow();
            let snap = Pending { entries: pb.entries.clone(), built: pb.built.clone() };
            t.frozen_pending.set(Some(Box::leak(Box::new(snap))));
        }
    }
    for l in &sealed_inst {
        let t = l.get();
        t.open.set(false);
        if !in_lane && t.frozen_pending.get().is_none() {
            let p = t.pending.borrow();
            let pb = p.borrow();
            let snap = Pending { entries: pb.entries.clone(), built: pb.built.clone() };
            t.frozen_pending.set(Some(Box::leak(Box::new(snap))));
        }
    }
    if checking(rt) {
        for l in sealed_simp { compare::<C, SimpTheorem>(rt, l)?; }
        for l in sealed_inst { compare::<C, InstanceEntry>(rt, l)?; }
    }
    Ok(())
}

/// Check mode: build `l`'s entries beside it and compare the subtree with the eager one.
fn compare<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, l: Lazy<'static, V>) -> R<()> {
    let t = l.get();
    let (len, eager) = (t.len.get(), t.eager.get().expect("check mode's eager subtree"));
    // A fresh object for the same entries, which the check builds without building `l`.
    let probe = LazyTrie::<V> { base: t.base, pending: RefCell::new(t.pending.borrow().clone()), len: Cell::new(len), open: Cell::new(false), built: Cell::new(None), eager: Cell::new(None), frozen_pending: Cell::new(None), lane_owned: false };
    let probe = rt.host.exts.lazy_tries.make(probe);
    let built = force::<C, V>(rt, probe)?;
    if let Some(diff) = differ(built, eager) {
        return lean_rt::interp::trap(format!("a lazy trie subtree of {len} entries differs from the eager fold: {diff}"));
    }
    Ok(())
}

/// Where two trie subtrees differ: constructor, values by identity and in order, children by key and in order.
fn differ<T>(a: Ref<DiscrTrie<T>>, b: Ref<DiscrTrie<T>>) -> Option<String> {
    match (a.try_concrete().expect("a concrete trie node"), b.try_concrete().expect("a concrete trie node")) {
        (lean_rt::containers::ConcreteDiscrTrie::Chain { key: ka, child: ca }, lean_rt::containers::ConcreteDiscrTrie::Chain { key: kb, child: cb }) => {
            if !super::map::same_key(ka, kb) { return Some("chain key".into()); }
            differ(ca, cb).map(|d| format!("chain: {d}"))
        }
        (lean_rt::containers::ConcreteDiscrTrie::Node { vs: va, children: ca }, lean_rt::containers::ConcreteDiscrTrie::Node { vs: vb, children: cb }) => {
            if va.len() != vb.len() || va.iter().zip(vb.iter()).any(|(x, y)| !x.same(y)) {
                return Some(format!("values {} against {}", va.len(), vb.len()));
            }
            if ca.len() != cb.len() { return Some(format!("children {} against {}", ca.len(), cb.len())); }
            for (j, (x, y)) in ca.iter().zip(cb.iter()).enumerate() {
                if !super::map::same_key(x.fst(), y.fst()) { return Some(format!("child {j}'s key")); }
                if let Some(d) = differ(x.snd(), y.snd()) { return Some(format!("child {j}: {d}")); }
            }
            None
        }
        _ => Some("chain against node".into()),
    }
}

/// The subtree lazy subtree `l` stands for, built on first use: the entries folded by Lean's `insertAux` onto the
/// longest prefix of them built before, else onto its base. Building is import work.
fn force<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, l: Lazy<'_, V>) -> R<Ref<'static, DiscrTrie<V::Lean>>> {
    let t = l.get();
    if let Some(b) = t.built.get() { return Ok(b); }
    let inherited = !t.lane_owned && rt.host.exts.lazy_tries.lane_mode;
    let key = t as *const LazyTrie<V> as usize;
    if inherited {
        if let Some(b) = V::lane_built_get(&rt.host.exts.lazy_tries, key) {
            return Ok(b);
        }
    }
    let len = t.len.get();
    let (start, entries) = if inherited && let Some(p) = t.frozen_pending.get() {
        let (from, start) = match p.built.iter().filter(|(n, _)| *n <= len).max_by_key(|(n, _)| *n) {
            Some(&(n, b)) => (n, Some(b)),
            None => (0, t.base),
        };
        (start, p.entries[from..len].to_vec())
    } else {
        let pending_rc = t.pending.borrow();
        let p = pending_rc.borrow();
        let (from, start) = match p.built.iter().filter(|(n, _)| *n <= len).max_by_key(|(n, _)| *n) {
            Some(&(n, b)) => (n, Some(b)),
            None => (0, t.base),
        };
        (start, p.entries[from..len].to_vec())
    };
    let folding = std::mem::replace(&mut rt.host.exts.lazy_tries.folding, false);
    let built = super::super::super::env::import_work(rt, |rt| -> R<Obj<DiscrTrie<V::Lean>>> {
        let mut node = start.map(|b| b.to_owned());
        for &(keys, value) in &entries {
            node = Some(match node {
                None => create::<C, V>(rt, keys, value, 1),
                Some(n) => insert::<C, V>(rt, keys, value, 1, n)?,
            });
        }
        Ok(node.expect("a lazy subtree's entry"))
    });
    rt.host.exts.lazy_tries.folding = folding;
    let built = built?.persist();
    if inherited {
        V::lane_built_insert(&mut rt.host.exts.lazy_tries, key, built);
    } else {
        t.pending.borrow().borrow_mut().built.push((len, built));
        t.built.set(Some(built));
    }
    rt.host.exts.lazy_tries.forced += 1;
    Ok(built)
}

/// A theorem trie's root value as Leap's typed readers take it: the subtree a lazy one stands for, built.
pub(in crate::elab::lean_meta) fn resolved<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, SimpTrie>) -> R<Ref<'a, SimpTrie>> {
    match t.external::<LazyTrie<SimpTheorem>>() {
        Some(l) => Ok(force::<C, SimpTheorem>(rt, l)?),
        None => Ok(t),
    }
}

/// [`resolved`] for a root value read with its values as any values (`getMatchCore`'s override).
pub(in crate::elab::lean_meta) fn resolved_any<'a, C: Core>(rt: &mut Rt<H<C>>, t: Ref<'a, DiscrTrie<Any>>) -> R<Ref<'a, DiscrTrie<Any>>> {
    if let Some(l) = t.external::<LazyTrie<SimpTheorem>>() {
        return Ok(force::<C, SimpTheorem>(rt, l)?.erase_values());
    }
    if let Some(l) = t.external::<LazyTrie<InstanceEntry>>() {
        return Ok(force::<C, InstanceEntry>(rt, l)?.erase_values());
    }
    Ok(t)
}

/// [`resolved`] for an owned root value.
pub(super) fn resolved_owned<C: Core, V: LazyValue>(rt: &mut Rt<H<C>>, t: Obj<DiscrTrie<V::Lean>>) -> R<Obj<DiscrTrie<V::Lean>>> {
    match t.borrow().external::<LazyTrie<V>>() {
        Some(l) => force::<C, V>(rt, l).map(|b| b.to_owned()),
        None => Ok(t),
    }
}

/// The plain value of a lazy subtree, for a compacted region: the subtree built. None for another object.
pub(in crate::elab::lean_meta) fn value<C: Core>(rt: &mut Rt<H<C>>, o: Ref) -> R<Option<Obj>> {
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return Ok(Some(force::<C, SimpTheorem>(rt, l)?.to_owned().erase()));
    }
    if let Some(l) = o.external::<LazyTrie<InstanceEntry>>() {
        return Ok(Some(force::<C, InstanceEntry>(rt, l)?.to_owned().erase()));
    }
    Ok(None)
}

/// Constructor tag of the `DiscrTree.Trie` lazy subtree `o` stands for (0 = `chain`, 1 = `node`).
pub(in crate::elab::lean_meta) fn tag<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> R<usize> {
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return Ok(force::<C, SimpTheorem>(rt, l)?.tag() as usize);
    }
    let built = force::<C, InstanceEntry>(rt, o.external::<LazyTrie<InstanceEntry>>().expect("a lazy subtree"))?;
    Ok(built.tag() as usize)
}

/// Field `i` of the `DiscrTree.Trie` lazy subtree `o` stands for, borrowed from it.
pub(in crate::elab::lean_meta) fn field<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>, i: usize) -> R<Ref<'a>> {
    fn field_of<'a, T>(built: Ref<'a, DiscrTrie<T>>, i: usize) -> R<Ref<'a>> {
        match (built.try_concrete().expect("a forced trie node"), i) {
            (lean_rt::containers::ConcreteDiscrTrie::Chain { key, .. }, 0) => Ok(key.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Chain { child, .. }, 1) => Ok(child.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. }, 0) => Ok(vs.erase()),
            (lean_rt::containers::ConcreteDiscrTrie::Node { children, .. }, 1) => Ok(children.erase()),
            _ => lean_rt::interp::trap(format!("Trie field {i}")),
        }
    }
    if let Some(l) = o.external::<LazyTrie<SimpTheorem>>() {
        return field_of(force::<C, SimpTheorem>(rt, l)?, i);
    }
    let built = force::<C, InstanceEntry>(rt, o.external::<LazyTrie<InstanceEntry>>().expect("a lazy subtree"))?;
    field_of(built, i)
}

/// A lazy subtree that continues another root value under the same key: its base, its entries, and how many of them
/// the other stands for (with the same base).
struct Continuation {
    base: Option<Ref<'static, SimpTrie>>,
    entries: Vec<Entry<lean::MetaSimpTheorem>>,
    old_len: usize,
}

/// How lazy subtree `new` continues `old`: `old` a lazy subtree of a prefix of its entries over its base, or its base
/// itself. None when it does not (or `old` is absent: the whole subtree is new).
fn continuation(old: Option<Ref<SimpTrie>>, new: Ref<SimpTrie>) -> Option<Continuation> {
    let n = new.external::<LazyTrie<SimpTheorem>>()?.get();
    let n_frozen = n.frozen_pending.get();
    let n_live = if n_frozen.is_none() { Some(n.pending.borrow().clone()) } else { None };
    let n_guard = n_live.as_ref().map(|rc| rc.borrow());
    let n_entries: &[Entry<lean::MetaSimpTheorem>] = match (n_frozen, &n_guard) {
        (Some(fp), _) => &fp.entries,
        (None, Some(g)) => &g.entries,
        _ => unreachable!(),
    };
    let new_len = n.len.get();
    let same_base = |b: Option<Ref<'static, SimpTrie>>| match (b, n.base) {
        (None, None) => true,
        (Some(a), Some(b)) => a.same(b),
        _ => false,
    };
    let old = old?;
    let old_len = match old.external::<LazyTrie<SimpTheorem>>() {
        Some(o) => {
            let o = o.get();
            let len = o.len.get();
            if !same_base(o.base) || len > new_len { return None; }
            let o_frozen = o.frozen_pending.get();
            if let (Some(ofp), Some(nfp)) = (o_frozen, n_frozen) {
                if !std::ptr::eq(ofp, nfp)
                    && !ofp.entries[..len].iter().zip(&n_entries[..len]).all(|(a, b)| a.0.same(b.0) && a.1.same(b.1))
                {
                    return None;
                }
            } else if let Some(ofp) = o_frozen {
                if !ofp.entries[..len].iter().zip(&n_entries[..len]).all(|(a, b)| a.0.same(b.0) && a.1.same(b.1)) {
                    return None;
                }
            } else {
                let op = o.pending.borrow().clone();
                let same_rc = n_live.as_ref().is_some_and(|np| Rc::ptr_eq(&op, np));
                if !same_rc {
                    let q = op.borrow();
                    if !q.entries[..len].iter().zip(&n_entries[..len]).all(|(a, b)| a.0.same(b.0) && a.1.same(b.1)) {
                        return None;
                    }
                }
            }
            len
        }
        None if n.base.is_some_and(|b| b.same(old)) => 0,
        None => return None,
    };
    Some(Continuation { base: n.base, entries: n_entries[..new_len].to_vec(), old_len })
}

/// A theorem's key path below the root key.
fn path(keys: Ref<'static, Array<DiscrKey>>) -> Vec<Ref<'static, DiscrKey>> {
    keys.iter().skip(1).collect()
}

fn same_path(a: &[Ref<DiscrKey>], b: &[Ref<DiscrKey>]) -> bool {
    a.len() == b.len() && a.iter().zip(b).all(|(x, y)| super::map::same_key(*x, *y))
}

/// The trie's order of nodes: by `Key.lt` at the first differing key, a node before the nodes below it.
fn path_order(a: &[Ref<DiscrKey>], b: &[Ref<DiscrKey>]) -> std::cmp::Ordering {
    for (x, y) in a.iter().zip(b) {
        if super::key_lt_typed(*x, *y) { return std::cmp::Ordering::Less; }
        if super::key_lt_typed(*y, *x) { return std::cmp::Ordering::Greater; }
    }
    a.len().cmp(&b.len())
}

/// The node at `path` below `t`, if it has one.
fn descend(mut t: Ref<'static, SimpTrie>, path: &[Ref<DiscrKey>]) -> Option<Ref<'static, SimpTrie>> {
    for k in path {
        t = match t.try_concrete()? {
            lean_rt::containers::ConcreteDiscrTrie::Chain { key, child } => {
                if super::map::same_key(key, *k) { child } else { return None; }
            }
            lean_rt::containers::ConcreteDiscrTrie::Node { children, .. } => {
                children.iter().find(|c| super::map::same_key(c.fst(), *k))?.snd()
            }
        };
    }
    Some(t)
}

/// The values of the node at `path` of the subtree `entries` make over `base`, as insertion leaves them: each entry
/// whose keys below the root are `path` replaces the first equal value or is appended.
fn node_values<C: Core>(rt: &mut Rt<H<C>>, base: Option<Ref<'static, SimpTrie>>, entries: &[Entry<lean::MetaSimpTheorem>], at: &[Ref<DiscrKey>]) -> R<Vec<Ref<'static, lean::MetaSimpTheorem>>> {
    let mut vs: Vec<Ref<'static, lean::MetaSimpTheorem>> = base.and_then(|b| descend(b, at)).and_then(|n| n.try_concrete()).map(|n| match n {
        lean_rt::containers::ConcreteDiscrTrie::Node { vs, .. } => vs.iter().collect(),
        lean_rt::containers::ConcreteDiscrTrie::Chain { .. } => Vec::new(),
    }).unwrap_or_default();
    for &(keys, value) in entries {
        if !same_path(&path(keys), at) { continue; }
        let mut found = None;
        for (j, &old) in vs.iter().enumerate() {
            if <SimpTheorem as super::Value>::eq(rt, value, old)? { found = Some(j); break; }
        }
        match found { Some(j) => vs[j] = value, None => vs.push(value) }
    }
    Ok(vs)
}

/// The theorems the root value `new` has that `old` lacks (by identity), in the tree's order, when `new` is a lazy
/// subtree continuing `old` ([`continuation`]): only the nodes at the added entries' key paths differ, and their values
/// follow from the entries with those paths, so neither subtree is built. None when `new` does not continue `old`.
pub(in crate::elab::lean_meta) fn added_by<C: Core>(rt: &mut Rt<H<C>>, old: Option<Ref<SimpTrie>>, new: Ref<SimpTrie>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation(old, new) else { return Ok(None) };
    let mut paths: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        if !paths.iter().any(|q| same_path(q, &p)) { paths.push(p); }
    }
    paths.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &paths {
        let before = node_values(rt, c.base, &c.entries[..c.old_len], p)?;
        let after = node_values(rt, c.base, &c.entries, p)?;
        out.extend(after.into_iter().filter(|v| !before.iter().any(|w| w.same(*v))));
    }
    Ok(Some(out))
}

/// Whether check mode is on ([`LazyTries`]).
pub(in crate::elab::lean_meta) fn check_mode<C: Core>(rt: &mut Rt<H<C>>) -> bool { checking(rt) }

/// The theorems of the nodes `new` does not share with `old` whose origins `names` lacks, in the tree's order, as
/// `Leap.simpTrieAdded` finds them, when `new` is a lazy subtree continuing `old` ([`continuation`]): the nodes at the
/// added entries' key paths and every node above them, whose values follow from the entries with those paths. None
/// when `new` does not continue `old`.
fn origins_added<C: Core>(rt: &mut Rt<H<C>>, old: Ref<SimpTrie>, new: Ref<SimpTrie>, names: Ref<lean::PersistentHashMap<lean::SimpOrigin, Any>>) -> R<Option<Vec<Ref<'static, lean::MetaSimpTheorem>>>> {
    let Some(c) = continuation(Some(old), new) else { return Ok(None) };
    let mut nodes: Vec<Vec<Ref<'static, DiscrKey>>> = Vec::new();
    for &(keys, _) in &c.entries[c.old_len..] {
        let p = path(keys);
        for k in 0..=p.len() {
            if !nodes.iter().any(|q| same_path(q, &p[..k])) { nodes.push(p[..k].to_vec()); }
        }
    }
    nodes.sort_by(|a, b| path_order(a, b));
    let mut out = Vec::new();
    for p in &nodes {
        let vs = node_values(rt, c.base, &c.entries, p)?;
        out.extend(vs.into_iter().filter(|v| !super::map::origin_in(names, v.origin())));
    }
    Ok(Some(out))
}

lean_rt::prim! {
    /// `Leap.simpTrieAdded (names₀) (t₀ t) (out)`: from the entries when `t` is a lazy subtree continuing `t₀`, else
    /// Lean's.
    fn simp_trie_added[C: Core](rt: H<C>) for lean_rt::overrides::LeapSimpTrieAdded => (names, old, new, out) -> Obj<Array<lean::MetaSimpTheorem>> {
        let fast = origins_added(rt, old.borrow(), new.borrow(), names)?;
        let Some(added) = fast else { return rt.fallback_fn((names, old, new, out)) };
        if checking(rt) {
            let from = out.borrow().len();
            let slow: Obj<Array<lean::MetaSimpTheorem>> = rt.fallback_fn((names, old.clone(), new.clone(), out.clone()))?;
            let tail: Vec<_> = slow.borrow().iter().skip(from).collect();
            if tail.len() != added.len() || tail.iter().zip(&added).any(|(a, b)| !a.same(*b)) {
                return lean_rt::interp::trap(format!("the lazy subtree diff found {} theorems where Leap.simpTrieAdded gives {}", added.len(), tail.len()));
            }
        }
        Ok(added.into_iter().fold(out, |out, v| out.push(v.to_owned())))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(simp_trie_added::<C>());
}
