//! Lean objects that can outlive a native context. Lasting native handles remain shared; handles for local
//! variables become ordinary Lean constructors, preserving their Lean names after the native context is gone.
#![forbid(unsafe_code)]
use super::*;
use super::super::env::State;
use lean_rt::obj::{ObjId, Root};

/// LIFO cycle-detection path for `Published::immutable`: a small linear slice for typical tree depths
/// (1-instruction `pop` and zero hashing), spilling into a reusable hash set only on deep graphs.
#[derive(Default)]
struct SmallPath {
    vec: Vec<usize>,
    set: rustc_hash::FxHashSet<usize>,
}

impl SmallPath {
    const INLINE_LIMIT: usize = 24;

    #[inline(always)]
    fn clear(&mut self) {
        self.vec.clear();
        if !self.set.is_empty() {
            self.set.clear();
        }
    }

    #[inline(always)]
    fn push(&mut self, addr: usize) -> bool {
        if self.set.is_empty() {
            if self.vec.contains(&addr) {
                return false;
            }
            if self.vec.len() < Self::INLINE_LIMIT {
                self.vec.push(addr);
                return true;
            }
            self.spill(addr)
        } else {
            self.set.insert(addr)
        }
    }

    #[cold]
    #[inline(never)]
    fn spill(&mut self, addr: usize) -> bool {
        self.set.extend(self.vec.drain(..));
        self.set.insert(addr)
    }

    #[inline(always)]
    fn pop(&mut self, addr: usize) {
        if self.set.is_empty() {
            let popped = self.vec.pop();
            debug_assert_eq!(popped, Some(addr));
        } else {
            self.set.remove(&addr);
        }
    }

    fn shrink(&mut self) {
        if self.vec.capacity() > 64 {
            self.vec.clear();
            self.vec.shrink_to(64);
        }
        if self.set.capacity() > 64 {
            self.set = rustc_hash::FxHashSet::default();
        }
    }
}

#[derive(Default)]
pub(crate) struct Objects {
    /// Converted inputs by address: the input and the converted result, one reference owned each.
    stable: FxHashMap<usize, (Obj, Obj)>,
    /// Converted immutable graphs made persistent by their owners; their addresses cannot be recycled.
    persistent: super::persistent::Persistent,
    published: Published,
    /// Indexed immutable subgraphs whose values contain no runtime-specific handle or closure, by address.
    handoff_pure: FxHashSet<Root>,
    pub(crate) versions: rustc_hash::FxHashSet<usize>,
    /// The extension versions whose states the declaration has made lasting, and those states' addresses. Each entry
    /// holds its version's object: a version's states change in place only while that object is exclusive, and the
    /// version's map holds its states.
    pub(crate) owned_versions: FxHashMap<usize, State>,
    pub(crate) owned_states: rustc_hash::FxHashSet<usize>,
}

impl Drop for Objects {
    fn drop(&mut self) { self.clear_memo(); }
}

/// Immutable compound values reachable from published extension states, by address. Each indexed address has
/// an owning reference, preventing pointer recycling and exclusive updates while it is recognized.
#[derive(Default)]
struct Published {
    zygote_nodes: FxHashSet<Root>,
    nodes: FxHashSet<Root>,
    live_after_sweep: usize,
    path: SmallPath,
    open: Vec<bool>,
}

/// Whether `o` is a handle of the declaration's terms.
#[inline(always)]
fn local_handle(o: Ref<'_>) -> bool {
    matches!(kind_of(o), Some((K_EXPR | K_LEVEL, HandleSlot::Local(_))))
}

/// Whether `o` is an environment's extensions object.
#[inline(always)]
fn extensions(o: Ref<'_>) -> bool {
    o.external_word().is_some_and(|(k, _)| k == super::super::env::K_EXTS)
}

impl Published {
    fn layer_for_lane(&mut self) {
        assert!(self.zygote_nodes.is_empty(), "a lane forked from a lane");
        self.zygote_nodes = std::mem::take(&mut self.nodes);
        self.live_after_sweep = 0;
    }

    fn shrink_scratch(&mut self) {
        self.path.shrink();
        if self.open.capacity() > 256 {
            self.open.clear();
            self.open.shrink_to(256);
        }
    }

    #[inline(always)]
    fn contains_id(&self, id: ObjId) -> bool {
        self.nodes.contains(&id)
            || (!self.zygote_nodes.is_empty() && self.zygote_nodes.contains(&id))
    }

    #[inline(always)]
    fn contains(&self, o: Ref<'_>) -> bool {
        self.contains_id(o.id())
    }

    #[inline]
    fn get(&self, addr: usize) -> Option<Obj> {
        let id = ObjId::from_addr(addr)?;
        self.nodes.get(&id).or_else(|| self.zygote_nodes.get(&id)).map(|r| r.clone().into_obj())
    }

    #[inline]
    fn retain(&mut self, o: Ref<'_>) {
        if !self.contains_id(o.id()) {
            self.nodes.insert(Root::of(o));
        }
    }

    /// Certify the root and shared subtrees. A compound with only one owner is reached by only one
    /// edge, so it needs no path entry and its parent keeps it alive. A cycle reachable from the
    /// root has a node with an incoming edge from within and from outside the cycle.
    fn immutable<const DELTA: bool>(&mut self, root: Ref<'_>, previous: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if DELTA {
            self.immutable_delta(root, previous, images, persistent)
        } else {
            self.immutable_fresh(root, images, persistent)
        }
    }

    fn immutable_fresh(&mut self, root: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        self.path.clear();
        self.open.clear();
        let mut pending: smallvec::SmallVec<[Ref<'_>; 64]> = smallvec::SmallVec::new();
        pending.push(root);
        let mut root_ok = true;
        while let Some(o) = pending.pop() {
            if o.is_scalar() {
                let closing = pending.pop().expect("open node");
                self.path.pop(closing.addr());
                let ok = self.open.pop().expect("open immutability frame");
                if ok {
                    if closing.is_persistent() {
                        persistent.insert(closing.addr());
                    } else {
                        self.nodes.insert(Root::of(closing));
                    }
                } else if let Some(top) = self.open.last_mut() {
                    *top = false;
                } else {
                    root_ok = false;
                }
                continue;
            }
            let addr = o.addr();
            // Check immutable image ranges and already-certified persistent addresses BEFORE reading
            // the count, so unfaulted `Section::Entries` / `Section::Ir` pages are never faulted in.
            if images.contains(addr) || persistent.contains(addr) { continue; }
            let rc = o.ref_count();
            // The index owns a reference to each node, so an indexed node is never exclusive: its count is above 1, or
            // negative for one shared between threads (as a value published through a shared reference is).
            if rc != 1 && self.contains_id(o.id()) { continue; }
            let fields = match o.graph_node() {
                lean_rt::obj::GraphNode::Compound(fields) => fields,
                lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if rc <= 0 => continue,
                lean_rt::obj::GraphNode::Promise | lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
                lean_rt::obj::GraphNode::Task => {
                    let state = o.task_state();
                    if !(state.completed && state.converted && state.stable) {
                        if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    }
                    continue;
                }
                lean_rt::obj::GraphNode::External if extensions(o) || local_handle(o) => {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
                _ => continue,
            };
            if fields.is_empty() { continue; }
            if o.same(root) || rc != 1 {
                if !self.path.push(addr) { return false; }
                pending.push(o);
                pending.push(Ref::scalar(0));
                self.open.push(true);
            }
            for &field in fields.iter().rev() {
                if !field.is_scalar() {
                    pending.push(field);
                }
            }
        }
        root_ok
    }

    fn immutable_delta(&mut self, root: Ref<'_>, previous: Ref<'_>, images: &mut super::ImageRanges, persistent: &mut super::persistent::Persistent) -> bool {
        if root.same(previous) { return true; }
        self.path.clear();
        self.open.clear();
        let mut pending: smallvec::SmallVec<[(Ref<'_>, Ref<'_>); 64]> = smallvec::SmallVec::new();
        pending.push((root, previous));
        let mut root_ok = true;
        while let Some((o, prior)) = pending.pop() {
            if o.is_scalar() {
                let closing = prior;
                self.path.pop(closing.addr());
                let ok = self.open.pop().expect("open immutability frame");
                if ok {
                    if closing.is_persistent() {
                        persistent.insert(closing.addr());
                    } else {
                        self.nodes.insert(Root::of(closing));
                    }
                } else if let Some(top) = self.open.last_mut() {
                    *top = false;
                } else {
                    root_ok = false;
                }
                continue;
            }
            let addr = o.addr();
            // Check immutable image ranges and already-certified persistent addresses BEFORE reading
            // the count, so unfaulted `Section::Entries` / `Section::Ir` pages are never faulted in.
            if images.contains(addr) || persistent.contains(addr) { continue; }
            let rc = o.ref_count();
            if rc != 1 && self.contains_id(o.id()) { continue; }
            let fields = match o.graph_node() {
                lean_rt::obj::GraphNode::Compound(fields) => fields,
                lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if rc <= 0 => continue,
                lean_rt::obj::GraphNode::Promise | lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
                lean_rt::obj::GraphNode::Task => {
                    let state = o.task_state();
                    if !(state.completed && state.converted && state.stable) {
                        if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    }
                    continue;
                }
                lean_rt::obj::GraphNode::External if extensions(o) || local_handle(o) => {
                    if let Some(top) = self.open.last_mut() { *top = false; } else { root_ok = false; }
                    continue;
                }
                _ => continue,
            };
            if fields.is_empty() { continue; }
            if o.same(root) || rc != 1 {
                if !self.path.push(addr) { return false; }
                pending.push((Ref::scalar(0), o));
                self.open.push(true);
            }
            let prior_fields = prior.children_slice();
            for (index, &field) in fields.iter().enumerate().rev() {
                if field.is_scalar() { continue; }
                let old = prior_fields.get(index).copied().unwrap_or(Ref::scalar(0));
                if field.same(old) { continue; }
                pending.push((field, old));
            }
        }
        root_ok
    }

    /// [`Self::collect`] once the index has doubled since the last one, which bounds the cost of sweeping within a
    /// module by the index's growth.
    fn collect_grown(&mut self, persistent: &mut super::persistent::Persistent) {
        if self.nodes.len() < self.live_after_sweep.saturating_mul(2).max(4096) { return; }
        self.collect(persistent);
    }

    /// Release the indexed nodes only the index still owns, and then those they alone kept. One pass over the index
    /// reads each node's header once.
    fn collect(&mut self, persistent: &mut super::persistent::Persistent) {
        let mut dead: Vec<ObjId> = Vec::new();
        self.nodes.retain(|node| {
            let b = node.ref_handle();
            let rc = b.ref_count();
            if rc == 0 {
                persistent.insert(b.addr());
                return false;
            }
            if rc == 1 || rc == -1 { dead.push(node.id()); }
            true
        });
        let mut children: Vec<ObjId> = Vec::new();
        while let Some(id) = dead.pop() {
            if let Some(root) = self.nodes.take(&id) {
                // Only indexed children remain alive after the parent is dropped.
                children.clear();
                children.extend(
                    root.ref_handle().children_slice().iter()
                        .filter(|c| !c.is_scalar())
                        .map(|c| c.id())
                        .filter(|cid| self.nodes.contains(cid)),
                );
                drop(root);
                dead.extend(children.iter().copied().filter(|cid| self.nodes.get(cid).is_some_and(|n| n.ref_handle().is_sole_reference())));
            }
        }
        self.live_after_sweep = self.nodes.len();
    }
}

enum Shape {
    Plain,
    Native { function: u32, scalar: Option<u64> },
    Compound,
    /// A cell, with whether it has a value and a function.
    Cell { value: bool, fun: bool },
    Task { convert: bool },
    Promise,
    Extensions,
}

enum Children<'s> {
    Slice(&'s [Ref<'s>]),
    Owned(smallvec::SmallVec<[Ref<'s>; 4]>),
}

impl<'s> Children<'s> {
    #[inline(always)]
    fn as_slice(&self) -> &[Ref<'s>] {
        match self {
            Self::Slice(s) => s,
            Self::Owned(v) => v.as_slice(),
        }
    }
}

struct Node<'s> {
    shape: Shape,
    children: Children<'s>,
}

/// An object's conversion: in progress, in progress with the shell a cycle refers to, or done (stable or unstable).
enum Out {
    Pending,
    Shell(lean_rt::obj::Shell),
    DoneStable(Obj),
    DoneUnstable(Obj),
}

const _: () = assert!(std::mem::size_of::<Out>() == 16);

#[inline(always)]
fn out_obj(o: Ref<'_>, values: &FxHashMap<usize, Out>) -> Obj {
    if o.is_scalar() { return o.to_owned(); }
    match values.get(&o.addr()) {
        Some(Out::DoneStable(v) | Out::DoneUnstable(v)) => v.clone(),
        Some(Out::Shell(shell)) => shell.object(),
        _ => o.to_owned(),
    }
}

impl Objects {
    fn clear_memo(&mut self) {
        for (_, (_, output)) in self.stable.drain() {
            let output = output.borrow();
            if !output.is_scalar() && output.ref_count() == 0 {
                self.persistent.insert(output.addr());
            }
        }
    }

    pub(crate) fn layer_for_lane(&mut self) {
        self.published.layer_for_lane();
    }

    pub(crate) fn end_declaration(&mut self) {
        self.owned_states.clear();
        self.owned_versions.clear();
        self.clear_memo();
        if self.published.nodes.len() >= self.published.live_after_sweep.saturating_mul(2).max(4096) {
            self.handoff_pure.retain(|o| {
                let rc = o.ref_handle().ref_count();
                rc == 0 || !matches!(rc, 2 | -2)
            });
        }
        self.published.collect_grown(&mut self.persistent);
        self.published.shrink_scratch();
        crate::shared::clear_map(&mut self.stable);
    }

    /// After a module, whose extension states the next one no longer reads: release what only the index keeps.
    pub(crate) fn end_module(&mut self) {
        self.end_declaration();
        self.handoff_pure.clear();
        self.published.collect(&mut self.persistent);
    }

    pub(crate) fn handoff_is_pure(&self, o: Ref<'_>) -> bool { self.handoff_pure.contains(&o.id()) }

    /// A published node's reference in the index certifies its lifetime and immutable edges.
    pub(crate) fn handoff_remember_pure(&mut self, o: Ref<'_>) {
        if o.ref_count() == 0 || self.published.contains(o) {
            if !self.handoff_pure.contains(&o.id()) {
                self.handoff_pure.insert(Root::of(o));
            }
        }
    }

    /// [`Objects::copy_immutable`], indexing the immutable compound values it meets as published, so that a later
    /// conversion skips them: a value a module converts many times (a realization's action, reaching much of the
    /// environment) is certified once.
    pub(crate) fn copy_immutable_indexed<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root, Ref::scalar(0))
    }

    /// [`Objects::copy_immutable`]'s value, of `root`'s type.
    pub(crate) fn copy<C: Core, T: lean_rt::verified::Shape>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, T>) -> R<Obj<T>> {
        self.copy_immutable(rt, root.erase())?.0.downcast().or_else(trap)
    }

    /// The converted value, and whether no mutable cell or extension version can introduce local handles.
    pub(crate) fn copy_immutable<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, false>(rt, root, Ref::scalar(0))
    }

    /// Convert a value that outlives the declaration (an extension state, a logged message), indexing its immutable
    /// compound values as published.
    pub(crate) fn copy_published<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref) -> R<Obj> {
        self.copy_graph::<_, true>(rt, root, Ref::scalar(0)).map(|(value, _)| value)
    }

    /// Convert a changed extension state. The previous state has already escaped the declaration,
    /// so physically shared parts can be retained, including cells with the runtime's escape barrier.
    pub(crate) fn copy_delta<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        self.copy_graph::<_, true>(rt, root, previous)
    }

    /// An earlier import fold may be usable as an immutable predecessor. Raw import
    /// caches also hold transient results, so use the predecessor only with a certificate.
    pub(crate) fn copy_import<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<Obj> {
        let previous = if self.published.contains(previous) { previous } else { Ref::scalar(0) };
        self.copy_delta(rt, root, previous).map(|(value, _)| value)
    }

    /// The value written into a cell that outlives its invocation, after the cell's `previous` value (by address; may
    /// have been freed unless certified). A value the cell kept without converting it (written before the cell escaped)
    /// can hold local handles, so the previous value is a predecessor only with a certificate.
    pub(crate) fn copy_cell<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: usize) -> R<Obj> {
        let previous = self.published.get(previous);
        self.copy_delta(rt, root, previous.as_ref().map_or_else(|| Ref::scalar(0), Obj::borrow)).map(|(value, _)| value)
    }

    fn copy_graph<C: Core, const PUBLISH: bool>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref, previous: Ref) -> R<(Obj, bool)> {
        let _meter = super::super::meters::enter(super::super::meters::Kind::Terms);
        if root.is_scalar() { return Ok((root.to_owned(), true)); }
        // This memo owns both graphs. Its entries are only a conversion shortcut; live realization values
        // and extension states keep their own references independently of the memo.
        if self.stable.len() >= 65536 { self.clear_memo(); }
        rt.host.hs.images.update(&rt.host.im);
        let key = root.addr();
        if rt.host.hs.images.contains(key) || self.persistent.contains(key) || self.published.contains(root) {
            return Ok((root.to_owned(), true));
        }
        if let Some((_, output)) = self.stable.get(&key) {
            return Ok((output.clone(), true));
        }
        if PUBLISH {
            let images = &mut rt.host.hs.images;
            let known_prior = !previous.is_scalar() && self.published.contains(previous);
            let stable = if known_prior {
                self.published.immutable::<true>(root, previous, images, &mut self.persistent)
            } else {
                self.published.immutable::<false>(root, Ref::scalar(0), images, &mut self.persistent)
            };
            if stable {
                return Ok((root.to_owned(), true));
            }
        }
        // Replacing a cell or an extension state can drop its old graph during this walk. The holder keeps
        // values extracted from mutable cells/tasks/promises alive while their addresses identify the conversion.
        let holder = lean_rt::obj::Holder::default();
        let mut values: FxHashMap<usize, Out> = FxHashMap::default();
        let mut pending: Vec<(usize, Node)> = Vec::new();
        let mut stack: smallvec::SmallVec<[(Ref<'_>, Ref<'_>); 64]> = smallvec::SmallVec::new();
        stack.push((root, previous));
        let result = (|| {
            while let Some((first, second)) = stack.pop() {
                if !first.is_scalar() {
                    let (o, prior) = (first, second);
                    let key = o.addr();
                    if let Some(out) = values.get_mut(&key) {
                        // A pending conversion is an ancestor whose immutable shell a cycle needs.
                        if matches!(out, Out::Pending) { *out = Out::Shell(lean_rt::obj::Shell::of(o)); }
                        continue;
                    }
                    if rt.host.hs.images.contains(key) || self.persistent.contains(key) || self.published.contains_id(o.id()) {
                        continue;
                    }
                    if o.same(prior) {
                        let node_kind = o.graph_node();
                        if !matches!(node_kind, lean_rt::obj::GraphNode::Task | lean_rt::obj::GraphNode::Promise) {
                            // A shared published subtree may still contain mutable cells.
                            values.insert(key, Out::DoneUnstable(o.to_owned()));
                            continue;
                        }
                    }
                    if let Some((_, output)) = self.stable.get(&key) {
                        values.insert(key, Out::DoneStable(output.clone()));
                        continue;
                    }
                    let node_kind = o.graph_node();
                    let (shape, children) = match node_kind {
                        lean_rt::obj::GraphNode::Compound(fields) if !fields.is_empty() => {
                            (Shape::Compound, Children::Slice(fields))
                        }
                        lean_rt::obj::GraphNode::External if local_handle(o) => {
                            let (kind, id) = handle_id(o)?;
                            let st = rt.elab().m.st();
                            let closed = if kind == K_EXPR {
                                !st.ex.has_fvar(Expr(id)) && !st.ex.has_any_mvar(Expr(id))
                            } else { !st.lv.has_mvar(Level(id)) };
                            if closed {
                                // Publication owns a persistent handle. The live handle keeps its slot and projected fields.
                                let output = if kind == K_EXPR {
                                    let e = st.persist(Expr(id)).expect("a closed expression");
                                    expr(&mut rt.host, e)
                                } else {
                                    let l = st.lv.persist(Level(id)).expect("a closed level");
                                    level(&mut rt.host, l).erase()
                                };
                                values.insert(key, Out::DoneStable(output));
                                continue;
                            }
                            let t = case_tag(rt, o)?;
                            let n = if kind == K_EXPR { [1, 1, 1, 1, 2, 2, 3, 3, 4, 1, 2, 3][t] }
                                else { [0, 1, 2, 2, 1, 1][t] };
                            let mut owned = smallvec::SmallVec::with_capacity(n);
                            for i in 0..n { owned.push(proj(rt, o, i)?); }
                            let scalar = (kind == K_EXPR && matches!(t, tags::LAM | tags::FORALL | tags::LET))
                                .then(|| sproj(rt, o, n, 8)).transpose()?;
                            let function = if kind == K_EXPR { rt.host.hs.expr_ctor[t] } else { rt.host.hs.level_ctor[t] };
                            (Shape::Native { function, scalar }, Children::Owned(owned))
                        }
                        lean_rt::obj::GraphNode::Promise => {
                            let mut owned = smallvec::SmallVec::new();
                            owned.extend(o.promise_task().map(|task| holder.keep(task)));
                            values.insert(key, Out::DoneUnstable(o.to_owned()));
                            (Shape::Promise, Children::Owned(owned))
                        }
                        lean_rt::obj::GraphNode::Task => {
                            let state = o.task_state();
                            if !state.completed {
                                values.insert(key, Out::DoneUnstable(o.to_owned()));
                                continue;
                            }
                            let convert = !state.converted;
                            if !convert && state.stable {
                                (Shape::Plain, Children::Slice(&[]))
                            } else {
                                if convert {
                                    assert_eq!(state.owner, rt.tasks.owner_id(), "an unpublished task belongs to this runtime");
                                }
                                let mut owned = smallvec::SmallVec::new();
                                owned.push(holder.keep(o.task_result_owned().expect("a completed task's result")));
                                values.insert(key, Out::DoneUnstable(o.to_owned()));
                                (Shape::Task { convert }, Children::Owned(owned))
                            }
                        }
                        lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk if o.ref_count() <= 0 => {
                            (Shape::Plain, Children::Slice(&[]))
                        }
                        lean_rt::obj::GraphNode::Ref | lean_rt::obj::GraphNode::Thunk => {
                            let (value, fun) = o.cell_contents().expect("an unshared cell");
                            let shape = Shape::Cell { value: value.is_some(), fun: fun.is_some() };
                            let mut owned = smallvec::SmallVec::new();
                            owned.extend([value, fun].into_iter().flatten().map(|part| holder.keep(part)));
                            // Mutable cells keep their identity, including cycles through environments and
                            // promise maps. They and their ancestors are visited on every copy.
                            values.insert(key, Out::DoneUnstable(o.to_owned()));
                            (shape, Children::Owned(owned))
                        }
                        lean_rt::obj::GraphNode::External if extensions(o) => (Shape::Extensions, Children::Slice(&[])),
                        _ => (Shape::Plain, Children::Slice(&[])),
                    };
                    if matches!(shape, Shape::Plain) {
                        values.insert(key, Out::DoneStable(o.to_owned()));
                        continue;
                    }
                    values.entry(key).or_insert(Out::Pending);
                    stack.push((Ref::scalar(0), o));
                    let prior_fields = if prior.is_scalar() { &[] } else { prior.children_slice() };
                    for (i, &child) in children.as_slice().iter().enumerate().rev() {
                        if child.is_scalar() { continue; }
                        let old = if child.same(prior) { prior } else { prior_fields.get(i).copied().unwrap_or(Ref::scalar(0)) };
                        stack.push((child, old));
                    }
                    pending.push((key, Node { shape, children }));
                    continue;
                }
                let o = second;
                let key = o.addr();
                let (pending_key, node) = pending.pop().expect("an object's children were visited");
                debug_assert_eq!(key, pending_key);
                // Mutable cells already have their identity in the value table.
                let shell = match values.get_mut(&key).expect("a visited object") {
                    out @ Out::Shell(_) if !matches!(node.shape, Shape::Cell { .. }) => match std::mem::replace(out, Out::Pending) {
                        Out::Shell(shell) => Some(shell),
                        _ => unreachable!(),
                    },
                    _ => None,
                };
                let mut stable = !matches!(node.shape, Shape::Cell { .. } | Shape::Promise | Shape::Extensions);
                let mut unchanged = true;
                let child_slice = node.children.as_slice();
                for &child in child_slice {
                    if child.is_scalar() { continue; }
                    if let Some(out) = values.get(&child.addr()) {
                        match out {
                            Out::DoneStable(v) => unchanged &= child.same(v.borrow()),
                            Out::DoneUnstable(v) => {
                                stable = false;
                                unchanged &= child.same(v.borrow());
                            }
                            Out::Shell(_) | Out::Pending => {
                                stable = false;
                                unchanged = false;
                            }
                        }
                    }
                }
                // Immutable nodes need a shell only when a child changes or a cycle needs its address.
                let compound = matches!(node.shape, Shape::Compound);
                let output = match node.shape {
                    Shape::Compound if unchanged && (stable || shell.is_none()) => o.to_owned(),
                    Shape::Compound => {
                        let mut shell = shell.unwrap_or_else(|| lean_rt::obj::Shell::of(o));
                        for (i, &child) in child_slice.iter().enumerate() {
                            let v = if !child.is_scalar() && child.addr() == key {
                                shell.object()
                            } else {
                                out_obj(child, &values)
                            };
                            shell.set(i, v);
                        }
                        shell.finish()
                    }
                    Shape::Native { function, scalar } => {
                        use lean_rt::typed::Value;
                        let mut args: smallvec::SmallVec<[Value; 5]> = smallvec::SmallVec::with_capacity(child_slice.len() + usize::from(scalar.is_some()));
                        for &child in child_slice {
                            args.push(Value::Obj(out_obj(child, &values)));
                        }
                        if let Some(s) = scalar {
                            args.push(Value::Scalar(s));
                        }
                        rt.call_ir_values_iter(function, args.into_iter())?
                    }
                    Shape::Cell { value, fun } => {
                        let mut idx = 0;
                        let v = value.then(|| { let r = out_obj(child_slice[idx], &values); idx += 1; r });
                        let f = fun.then(|| out_obj(child_slice[idx], &values));
                        o.escape_cell(v, f);
                        o.to_owned()
                    }
                    Shape::Task { convert } => {
                        let result = out_obj(child_slice[0], &values);
                        if convert {
                            o.convert_task_result(rt.tasks.owner_id(), result, stable);
                        } else {
                            assert!(o.task_result_owned().is_some_and(|r| r.borrow().same(result.borrow())), "a shared task's result has lasting children");
                        }
                        o.to_owned()
                    }
                    Shape::Promise => o.to_owned(),
                    Shape::Extensions => {
                        super::super::env::own_extension_version(rt, self, o)?;
                        o.to_owned()
                    }
                    Shape::Plain => unreachable!("an atomic object has no changed children"),
                };
                let rc = o.ref_count();
                let out = output.borrow();
                if stable && o.same(out) && rc == 0 {
                    self.persistent.insert(key);
                } else if stable && PUBLISH && compound {
                    let shared = if o.same(out) { rc > 2 || rc < 0 } else { rc > 1 || rc < 0 };
                    if o.same(root) || shared {
                        self.published.retain(out);
                    }
                } else if stable {
                    self.stable.insert(key, (o.to_owned(), output.clone()));
                }
                values.insert(key, if stable { Out::DoneStable(output) } else { Out::DoneUnstable(output) });
            }
            let out = match values.get(&root.addr()) {
                Some(Out::DoneStable(v)) => (v.clone(), true),
                Some(Out::DoneUnstable(v)) => (v.clone(), false),
                Some(Out::Shell(shell)) => (shell.object(), false),
                _ => (root.to_owned(), true),
            };
            Ok(out)
        })();
        drop(values);
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn publication_indexes_roots_and_shared_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let unique = Obj::ctor(0, [Obj::scalar(0)], 0);
        let unique_id = unique.borrow().id();
        let shared = Obj::ctor(0, [unique], 0);
        let root = Obj::ctor(0, [shared.clone()], 0);

        assert!(published.immutable::<false>(root.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&root.borrow().id()));
        assert!(published.nodes.contains(&shared.borrow().id()));
        assert!(!published.nodes.contains(&unique_id));
        assert_eq!(shared.borrow().field(0).ref_count(), 1);

        let with_cell = Obj::ctor(0, [Obj::new_cell(Obj::scalar(7))], 0);
        with_cell.mark_persistent();
        assert!(published.immutable::<false>(with_cell.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(persistent.contains(with_cell.borrow().addr()));

        let sibling = Obj::ctor(0, [Obj::scalar(0)], 0);
        sibling.mark_mt();
        let sibling_id = sibling.borrow().id();
        let mutable = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), sibling], 0);
        assert!(!published.immutable::<false>(mutable.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&mutable.borrow().id()));
        assert!(published.nodes.contains(&sibling_id));
        drop((mutable, root, shared));
        published.collect(&mut persistent);
        assert!(published.nodes.is_empty());
    }

    #[test]
    fn publication_skips_and_collects_thread_shared_certified_subtrees() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let sub = Obj::ctor(0, [Obj::scalar(0)], 0);
        let first = Obj::ctor(0, [sub.clone()], 0);
        first.mark_mt();
        assert!(sub.borrow().ref_count() < 0);
        assert!(published.immutable::<false>(first.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        assert!(published.nodes.contains(&sub.borrow().id()));
        drop(sub);
        // A later root sharing a certified subtree does not walk it again: this one holds a declaration's handle,
        // which would make the root mutable were it walked.
        let handle = lean_rt::obj::ExternalEntry::new(K_EXPR, LOCAL, 0);
        let indexed = Obj::ctor(0, [handle.object().to_owned()], 0);
        indexed.mark_mt();
        published.nodes.insert(Root::of(indexed.borrow()));
        let second = Obj::ctor(0, [indexed], 0);
        second.mark_mt();
        assert!(published.immutable::<false>(second.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        // Once only the index holds them, they are released.
        drop((first, second));
        published.collect(&mut persistent);
        assert!(published.nodes.is_empty());
    }

    #[test]
    fn publication_reuses_unindexed_children_of_its_predecessor() {
        let mut published = Published::default();
        let mut images = super::super::ImageRanges::default();
        let mut persistent = super::super::persistent::Persistent::default();
        let child = Obj::ctor(0, [Obj::scalar(0)], 0);
        let child_id = child.borrow().id();
        let prior = Obj::ctor(0, [child, Obj::scalar(0)], 0);
        assert!(published.immutable::<false>(prior.borrow(), Ref::scalar(0), &mut images, &mut persistent));
        let next = Obj::ctor(0, [prior.borrow().field(0).to_owned(), Obj::scalar(1)], 0);
        assert!(published.immutable::<true>(next.borrow(), prior.borrow(), &mut images, &mut persistent));
        assert!(!published.nodes.contains(&child_id));
        assert!(published.nodes.contains(&next.borrow().id()));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unchanged_unstable_compound_reuses_its_pointer_and_revisits_its_cell() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let mut objects = Objects::default();
            let cell = Obj::new_cell(Obj::scalar(0));
            let graph = Obj::ctor(0, [cell.clone()], 0);
            let first = objects.copy(rt, graph.borrow()).unwrap();
            let second = objects.copy(rt, first.borrow()).unwrap();
            assert!(first.borrow().same(graph.borrow()) && second.borrow().same(graph.borrow()));

            let term = rt.elab().m.st().nat_lit(19);
            cell.borrow().set_cell(expr(&mut rt.host, term));
            let third = objects.copy(rt, graph.borrow()).unwrap();
            assert!(third.borrow().same(graph.borrow()));
            assert_eq!(cell.borrow().cell_context(), ESCAPED_CONTEXT);
            let value = cell.borrow().cell_contents().unwrap().0.unwrap();
            assert_eq!(kind_of(value.borrow()).map(|(k, _)| k), Some(K_EXPR));
            drop((value, third, second, first, graph, cell));
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    fn dropping_conversion_memos_preserves_live_values_and_extension_traversals() {
        let input = Obj::string("input");
        let output = Obj::string("output");
        let mut objects = Objects::default();
        objects.stable.insert(input.borrow().addr(), (input.clone(), output.clone()));
        objects.versions.insert(7);
        objects.clear_memo();
        assert_eq!(input.borrow().ref_count(), 1);
        assert_eq!(output.borrow().ref_count(), 1);
        assert_eq!(output.borrow().str(), "output");
        assert!(objects.versions.contains(&7));
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lasting_roots_reuse_immutable_graphs_and_revisit_mutable_cells() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let mut objects = Objects::default();
            let term = rt.elab().m.st().nat_lit(19);
            let local = expr(&mut rt.host, term);
            let saved = objects.copy(rt, local.borrow()).unwrap();
            let (_, id) = handle_id(saved.borrow()).unwrap();
            objects.end_declaration();
            rt.host.hs.end_declaration();
            drop(local);
            rt.host.hs.collect_lasting();
            assert_eq!(to_expr(&mut rt.host, saved.borrow()).unwrap(), Expr(id));
            drop(saved);
            rt.host.hs.collect_lasting();
            assert!(!rt.host.hs.lasting.contains_key(&id));

            let immutable = Obj::ctor(0, [Obj::string("immutable imported state")], 0);
            let converted = objects.copy(rt, immutable.borrow()).unwrap();
            assert!(converted.borrow().same(immutable.borrow()));
            converted.mark_persistent();
            objects.end_declaration();
            assert!(objects.persistent.contains(converted.borrow().addr()));
            assert!(objects.copy(rt, immutable.borrow()).unwrap().borrow().same(immutable.borrow()));
            assert!(objects.stable.is_empty());

            let imported = Obj::ctor(0, [Obj::string("persistent immutable state")], 0);
            imported.mark_persistent();
            assert!(objects.copy(rt, imported.borrow()).unwrap().borrow().same(imported.borrow()));
            assert!(objects.persistent.contains(imported.borrow().addr()));
            assert!(objects.stable.is_empty());

            let zero = level(&mut rt.host, crate::level::LevelStore::ZERO).erase();
            let owned_zero = objects.copy(rt, zero.borrow()).unwrap();
            objects.end_declaration();
            drop((owned_zero, zero));

            let cell = Obj::new_cell(Obj::scalar(0));
            let graph = Obj::ctor(0, [immutable.clone(), cell.clone()], 0);
            // A graph with a mutable cell is not certified: a later copy revisits the cell.
            let first = objects.copy(rt, graph.borrow()).unwrap();
            objects.end_declaration();
            assert!(!objects.persistent.contains(first.borrow().addr()));
            let ty = rt.elab().m.st().prop();
            let term = rt.elab().m.new_mvar(ty, crate::meta::MKind::Natural);
            // Replacing the ref's contents releases the original record. Projecting the application
            // then allocates its metavariable handle in the same size class as that record.
            let record = Obj::ctor(0, [Obj::new_cell(Obj::scalar(0)), Obj::scalar(0), Obj::scalar(0), Obj::scalar(0),
                Obj::scalar(0), Obj::scalar(0), Obj::scalar(0)], 0);
            let argument = rt.elab().m.st().persist(ty).unwrap();
            let app = rt.elab().m.st().app(term, argument);
            let roots = Obj::ctor(0, [Obj::new_cell(record), expr(&mut rt.host, app)], 0);
            let saved = objects.copy(rt, roots.borrow()).unwrap();
            let saved_app = saved.borrow().field(1);
            assert_eq!(saved_app.field(0).tag(), tags::MVAR as u8);
            assert_eq!(to_expr(&mut rt.host, saved_app).unwrap(), app);
            drop((saved, roots));

            cell.borrow().set_cell(expr(&mut rt.host, term));
            let second = objects.copy(rt, first.borrow()).unwrap();
            assert_eq!(cell.borrow().cell_context(), ESCAPED_CONTEXT);
            let value = second.borrow().field(1).cell_contents().unwrap().0.unwrap();
            assert_eq!(value.borrow().tag(), tags::MVAR as u8);

            let recursive_cell = Obj::new_cell(Obj::scalar(0));
            let recursive = Obj::ctor(0, [recursive_cell.clone(), expr(&mut rt.host, term)], 0);
            recursive_cell.borrow().set_cell(recursive.clone());
            let copied = objects.copy(rt, recursive.borrow()).unwrap();
            assert!(!copied.borrow().same(recursive.borrow()));
            assert!(recursive_cell.borrow().cell_contents().unwrap().0.unwrap().borrow().same(copied.borrow()));
            assert!(copied.borrow().field(0).same(recursive_cell.borrow()));
            assert_eq!(copied.borrow().field(1).tag(), tags::MVAR as u8);
            recursive_cell.borrow().set_cell(Obj::scalar(0));
            drop((copied, recursive, recursive_cell));
            objects.end_declaration();
            rt.host.hs.end_declaration();
            assert_eq!(value.borrow().tag(), tags::MVAR as u8);
            drop((value, second, graph, first, cell, immutable));
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
