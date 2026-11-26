//! Core expression queries and immutable cache lookups used by the symbolic simplifier and grind.
use super::*;
use lean_rt::typed::Erased;
use lean_rt::view::{Array, Bool, IoResult, Prod, StRef};
use lean_rt::views::{AssocListView, TreeImpl, TreeImplView};

/// The value of `key` in a `NameMap` or `NameSet` (the same size-balanced tree in `Name.quickCmp` order), borrowed
/// from the tree.
fn name_tree_value<'a, V>(mut tree: Ref<'a, TreeImpl<lean::Name, V>>, key: Ref<lean::Name>) -> Option<Ref<'a, V>> {
    while let TreeImplView::Inner(n) = tree.view() {
        match key.quick_cmp(n.k()) {
            std::cmp::Ordering::Less => tree = n.l(),
            std::cmp::Ordering::Greater => tree = n.r(),
            std::cmp::Ordering::Equal => return Some(n.v()),
        }
    }
    None
}

/// A tree of names, as `NameMap α` and `NameSet` are.
type NameTree = TreeImpl<lean::Name, Any>;

lean_rt::prim! {
    /// `NameMap.find?`.
    fn name_map_find[C: Core](_rt: H<C>, _a: Erased, tree: Ref<NameTree>, key: Ref<lean::Name>) -> Obj<Opt<Any>> {
        Ok(name_tree_value(tree, key).map_or_else(Obj::none, |v| Obj::some(v.to_owned())))
    }
}
lean_rt::prim! {
    /// `NameMap.find?`'s tree lookup.
    fn name_tree_find[C: Core](_rt: H<C>, tree: Ref<NameTree>, key: Ref<lean::Name>) -> Obj<Opt<Any>> {
        Ok(name_tree_value(tree, key).map_or_else(Obj::none, |v| Obj::some(v.to_owned())))
    }
}
lean_rt::prim! {
    /// `NameMap.contains`.
    fn name_map_contains[C: Core](_rt: H<C>, _a: Erased, tree: Ref<NameTree>, key: Ref<lean::Name>) -> bool {
        Ok(name_tree_value(tree, key).is_some())
    }
}
lean_rt::prim! {
    /// `NameSet.contains`.
    fn name_set_contains[C: Core](_rt: H<C>, tree: Ref<NameTree>, key: Ref<lean::Name>) -> bool {
        Ok(name_tree_value(tree, key).is_some())
    }
}
lean_rt::prim! {
    /// `NameMap.contains`'s tree lookup.
    fn name_tree_contains[C: Core](_rt: H<C>, key: Ref<lean::Name>, tree: Ref<NameTree>) -> bool {
        Ok(name_tree_value(tree, key).is_some())
    }
}
lean_rt::prim! {
    fn level_list_eq[C: Core](rt: H<C>, a: Ref<List<lean::Level>>, b: Ref<List<lean::Level>>) -> bool {
        levels_eq(rt, a, b)
    }
}

/// The children of a term, in Lean's order of fields.
fn children<'a, C: Core>(rt: &mut Rt<H<C>>, v: ExprView<'a>) -> R<smallvec::SmallVec<[E<'a>; 3]>> {
    Ok(match v {
        ExprView::App(a) => [a.fn_(rt)?, a.arg(rt)?].into_iter().collect(),
        ExprView::Lam(b) => [b.binder_type(rt)?, b.body(rt)?].into_iter().collect(),
        ExprView::ForallE(b) => [b.binder_type(rt)?, b.body(rt)?].into_iter().collect(),
        ExprView::LetE(l) => [l.type_(rt)?, l.value(rt)?, l.body(rt)?].into_iter().collect(),
        ExprView::Mdata(m) => [m.expr(rt)?].into_iter().collect(),
        ExprView::Proj(p) => [p.struct_(rt)?].into_iter().collect(),
        _ => smallvec::SmallVec::new(),
    })
}

lean_rt::prim! {
    /// `FunInfo.collectDeps` returns the sorted indices of free variables occurring in the expression.
    fn collect_deps[C: Core](rt: H<C>, fvars: Ref<Array<lean::Expr>>, root: Ref<lean::Expr>) -> Obj<Array<Nat>> {
        if !has_fvar(rt, root)? { return Ok(Obj::<Array<Nat>>::array_of(std::iter::empty())); }
        let mut indices = FxHashMap::default();
        for (i, e) in fvars.iter().enumerate() {
            if let ExprView::Fvar(v) = e.view(rt)? {
                indices.entry(NameKey(v.fvar_id(rt)?)).or_insert(i);
            }
        }
        let mut deps = FxHashSet::default();
        let mut seen = FxHashSet::default();
        let mut todo = vec![root];
        while let Some(e) = todo.pop() {
            if !seen.insert(e.addr()) || !has_fvar(rt, e)? { continue; }
            let v = e.view(rt)?;
            if let ExprView::Fvar(f) = v {
                if let Some(&i) = indices.get(&NameKey(f.fvar_id(rt)?)) { deps.insert(i); }
            }
            todo.extend(children(rt, v)?);
        }
        let mut deps: Vec<_> = deps.into_iter().collect();
        deps.sort_unstable();
        Ok(Obj::<Array<Nat>>::array_of(deps.into_iter().map(Obj::small)))
    }
}

/// `Sym.levelsAlreadyNormalized`: every universe level of `root` is a successor chain over zero, a parameter or a
/// metavariable.
pub(super) fn levels_normalized<C: Core>(rt: &mut Rt<H<C>>, root: E) -> R<bool> {
    fn level_normalized<C: Core>(rt: &mut Rt<H<C>>, mut u: Ref<lean::Level>) -> R<bool> {
        loop {
            match u.view(rt)? {
                LevelView::Zero | LevelView::Param(_) | LevelView::Mvar(_) => return Ok(true),
                LevelView::Succ(v) => u = v.field0(rt)?,
                LevelView::Max(_) | LevelView::Imax(_) => return Ok(false),
            }
        }
    }
    let mut seen = FxHashSet::default();
    let mut todo = vec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) { continue; }
        let v = e.view(rt)?;
        match v {
            ExprView::Sort(s) => {
                let u = s.u(rt)?;
                if !level_normalized(rt, u)? { return Ok(false); }
            }
            ExprView::Const(c) => {
                for u in c.us(rt)?.iter() {
                    if !level_normalized(rt, u)? { return Ok(false); }
                }
            }
            _ => todo.extend(children(rt, v)?),
        }
    }
    Ok(true)
}

lean_rt::prim! {
    fn levels_normalized_in[C: Core](rt: H<C>, root: Ref<lean::Expr>) -> bool {
        levels_normalized(rt, root)
    }
}

/// Term equality, `Expr.equal` with `binders` and `Expr.eqv` without: identical objects, then equal hashes, then the
/// engine's equality on terms it has, else the structural one.
pub(in super::super) fn expr_eq<C: Core>(rt: &mut Rt<H<C>>, a: E, b: E, binders: bool) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    // Lean rejects unequal cached hashes before traversing either expression.
    if expr_data(rt, a)? as u32 != expr_data(rt, b)? as u32 {
        return Ok(false);
    }
    if expr_kind(a.view(rt)?) <= CONST {
        return eq(rt, a, b, binders);
    }
    let x = known_expr(&mut rt.host, a)?;
    let y = match x {
        Some(_) => known_expr(&mut rt.host, b)?,
        None => None,
    };
    match (x, y) {
        (Some(x), Some(y)) => Ok(rt.elab().m.st_ref().expr_equal(x, y, binders)),
        _ => eq(rt, a, b, binders),
    }
}

lean_rt::prim! {
    /// `List.elem` on a grind parent set.
    fn parent_contains[C: Core](rt: H<C>, e: Ref<lean::Expr>, xs: Ref<List<lean::Expr>>) -> bool {
        for x in xs.iter() {
            if expr_eq(rt, e, x, false)? { return Ok(true); }
        }
        Ok(false)
    }
}

/// `AlphaShareCommon.alphaEq`: equality up to physically shared children.
pub(super) fn alpha_eq_of<C: Core>(rt: &mut Rt<H<C>>, x: E, y: E) -> R<bool> {
    if x.same(y) { return Ok(true); }
    let (vx, vy) = (x.view(rt)?, y.view(rt)?);
    let t = expr_kind(vx);
    if t <= CONST || t == 9 { return eq(rt, x, y, false); }
    Ok(match (vx, vy) {
        (ExprView::App(a), ExprView::App(b)) => a.fn_(rt)?.same(b.fn_(rt)?) && a.arg(rt)?.same(b.arg(rt)?),
        (ExprView::Lam(a), ExprView::Lam(b)) => a.binder_type(rt)?.same(b.binder_type(rt)?) && a.body(rt)?.same(b.body(rt)?),
        (ExprView::ForallE(a), ExprView::ForallE(b)) => a.binder_type(rt)?.same(b.binder_type(rt)?) && a.body(rt)?.same(b.body(rt)?),
        (ExprView::LetE(a), ExprView::LetE(b)) => a.nondep(rt)? == b.nondep(rt)? && a.value(rt)?.same(b.value(rt)?) && a.body(rt)?.same(b.body(rt)?),
        (ExprView::Proj(a), ExprView::Proj(b)) => a.type_name(rt)?.eq(b.type_name(rt)?)
            && a.idx(rt)?.big() == b.idx(rt)?.big()
            && a.struct_(rt)?.same(b.struct_(rt)?),
        (ExprView::Mdata(a), ExprView::Mdata(b)) => {
            if !a.expr(rt)?.same(b.expr(rt)?) { return Ok(false); }
            let (p, q) = (a.data(rt)?, b.data(rt)?);
            let f = fns(rt).kvmap_eqv;
            return rt.call_fn(f, (p, q));
        }
        _ => false,
    })
}

lean_rt::prim! {
    fn alpha_eq[C: Core](rt: H<C>, x: Ref<lean::Expr>, y: Ref<lean::Expr>) -> bool { alpha_eq_of(rt, x, y) }
}

/// The alpha-sharing table: terms to their shared representatives.
type AlphaMap = lean::PhmNode<lean::Expr, Any>;

/// The entry of persistent hash map `node` whose key is alpha-equivalent to `key`, borrowed from the map.
pub(super) fn alpha_find<'a, C: Core>(rt: &mut Rt<H<C>>, node: Ref<'a, AlphaMap>, hash: u64, key: E) -> R<Option<(E<'a>, Ref<'a, Any>)>> {
    super::super::phm::phm_find(node, hash, |other| alpha_eq_of(rt, key, other))
}

lean_rt::prim! {
    fn alpha_find_key[C: Core](rt: H<C>, node: Ref<AlphaMap>, hash: usize, key: Ref<lean::Expr>, default: Ref<lean::Expr>) -> Obj<lean::Expr> {
        Ok(alpha_find(rt, node, hash as u64, key)?.map_or(default, |(key, _)| key).to_owned())
    }
}
lean_rt::prim! {
    fn alpha_find_entry[C: Core](rt: H<C>, node: Ref<AlphaMap>, hash: usize, key: Ref<lean::Expr>) -> Obj<Opt<Prod<lean::Expr, Any>>> {
        Ok(match alpha_find(rt, node, hash as u64, key)? {
            Some((key, value)) => Obj::some(Obj::pair(key.to_owned(), value.to_owned())),
            None => Obj::none(),
        })
    }
}

/// `Core.instantiateTypeLevelParams c us` from the Core state's cache: the cached type when its levels are `us`, else
/// Lean's code, which instantiates the type and caches it.
fn core_type_cache<C: Core>(rt: &mut Rt<H<C>>, info: Ref<lean::ConstantVal>, us: Ref<List<lean::Level>>, state: Ref<StRef<lean::CoreState>>) -> R<Option<Obj<IoResult<lean::Expr>>>> {
    let name = info.name();
    let map = state.get(rt).cache().inst_level_type().to_owned();
    let found = super::super::phm::phm_find(map.borrow(), name.hash(), |other| Ok::<_, lean_rt::interp::Trap>(name.eq(other)))?;
    if let Some((_, pair)) = found && levels_eq(rt, us, pair.fst())? {
        return Ok(Some(io_ok(pair.snd().to_owned())));
    }
    Ok(None)
}

lean_rt::prim! {
    fn core_type_cache_reduced[C: Core](rt: H<C>, info: Obj<lean::ConstantVal>, us: Obj<List<lean::Level>>, state: Ref<StRef<lean::CoreState>>, w: Erased) -> Obj<IoResult<lean::Expr>> {
        if let Some(r) = core_type_cache(rt, info.borrow(), us.borrow(), state)? { return Ok(r); }
        // Lean's miss path instantiates the type and inserts its result into this Core.State's cache.
        let f = rt.typed_fn(rt.current());
        rt.call_fn_ir(f, (info, us, state, w))
    }
}
lean_rt::prim! {
    fn core_type_cache_full[C: Core](rt: H<C>, info: Obj<lean::ConstantVal>, us: Obj<List<lean::Level>>, ctx: Ref<Any>, state: Ref<StRef<lean::CoreState>>, w: Erased) -> Obj<IoResult<lean::Expr>> {
        if let Some(r) = core_type_cache(rt, info.borrow(), us.borrow(), state)? { return Ok(r); }
        let f = rt.typed_fn(rt.current());
        rt.call_fn_ir(f, (info, us, ctx, state, w))
    }
}

lean_rt::prim! {
    /// `AssocList.get?` keyed by terms (`Expr` equality).
    fn expr_assoc_find[C: Core](rt: H<C>, key: Ref<lean::Expr>, list: Ref<lean::AssocList<lean::Expr, Any>>) -> Obj<Opt<Any>> {
        let mut list = list;
        while let AssocListView::Cons(c) = list.view() {
            if expr_eq(rt, key, c.key(), true)? {
                return Ok(Obj::some(c.value().to_owned()));
            }
            list = c.tail();
        }
        Ok(Obj::none())
    }
}

lean_rt::prim! {
    /// `Array.binSearchAux` on a module's reducibility entries, by name.
    fn reducibility_search[C: Core](rt: H<C>, entries: Ref<Array<Prod<lean::Name, lean::ReducibilityStatus>>>, key: Ref<Prod<lean::Name, lean::ReducibilityStatus>>, lo: Obj<Nat>, hi: Obj<Nat>) -> Obj<Opt<Prod<lean::Name, lean::ReducibilityStatus>>> {
        let (Some(l), Some(h)) = (lo.borrow().small(), hi.borrow().small()) else { return rt.fallback_fn((entries, key, lo, hi)) };
        let name = key.fst();
        Ok(entries.bin_search(l, h, |entry| entry.fst().quick_cmp(name)).map_or_else(Obj::none, |entry| Obj::some(entry.to_owned())))
    }
}

lean_rt::prim! {
    /// The constant `name` of the environment, through the environment's own lookup.
    fn grind_const_info[C: Core](rt: H<C>, name: Obj<lean::Name>, mctx: Ref<Any>, ms: Ref<Any>, cctx: Ref<Any>, cs: Ref<StRef<lean::CoreState>>, w: Erased) -> Obj<IoResult<lean::ConstantInfo>> {
        let env = cs.get(rt).env().to_owned();
        let Some(info) = super::super::env::lookup_constant_info(rt, env.borrow(), name.borrow())? else { return rt.fallback_fn((name, mctx, ms, cctx, cs, w)) };
        Ok(io_ok(info))
    }
}

/// `Sym.isUnfoldReducibleTarget`: a constant's status is independent of its universe arguments.
fn unfold_target<C: Core>(rt: &mut Rt<H<C>>, root: E, state: Ref<StRef<lean::CoreState>>) -> R<bool> {
    let env = state.get(rt).env().to_owned();
    let (status, projection) = (fns(rt).reducibility_status, fns(rt).projection_info);
    let mut constants = FxHashMap::default();
    let mut seen = FxHashSet::default();
    let mut todo = vec![root];
    while let Some(e) = todo.pop() {
        if !seen.insert(e.addr()) { continue; }
        let v = e.view(rt)?;
        if let ExprView::Const(c) = v {
            let name = c.decl_name(rt)?;
            let key = NameKey(name);
            let candidate = match constants.get(&key) {
                Some(&value) => value,
                None => {
                    let mut candidate = rt.call_fn(status, (env.clone(), name.to_owned()))? == 0;
                    if candidate && is_grind_internal(name) { candidate = false; }
                    if candidate {
                        candidate = rt.call_fn(projection, (env.clone(), name.to_owned()))?.borrow().get().is_none();
                    }
                    constants.insert(key, candidate);
                    candidate
                }
            };
            if candidate { return Ok(true); }
        }
        // Children in reverse, so that the walk visits them in order.
        todo.extend(children(rt, v)?.into_iter().rev());
    }
    Ok(false)
}

/// `Lean.Grind.EqMatch`, `Lean.Grind.MatchCond` and `Lean.Grind.nestedDecidable`, which `isUnfoldReducibleTarget`
/// excludes.
fn is_grind_internal(name: Ref<lean::Name>) -> bool {
    use lean_rt::views::NameView;
    let NameView::Str(leaf) = name.view() else { return false };
    let NameView::Str(grind) = leaf.pre().view() else { return false };
    let NameView::Str(lean) = grind.pre().view() else { return false };
    matches!(lean.pre().view(), NameView::Anonymous) && lean.str().bytes() == b"Lean" && grind.str().bytes() == b"Grind"
        && matches!(leaf.str().bytes(), b"EqMatch" | b"MatchCond" | b"nestedDecidable")
}

lean_rt::prim! {
    fn unfold_target_full[C: Core](rt: H<C>, e: Ref<lean::Expr>, _ctx: Ref<Any>, state: Ref<StRef<lean::CoreState>>, _w: Erased) -> Obj<IoResult<Bool>> {
        Ok(io_ok(Obj::<Bool>::bool_of(unfold_target(rt, e, state)?)))
    }
}
lean_rt::prim! {
    fn unfold_target_reduced[C: Core](rt: H<C>, e: Ref<lean::Expr>, state: Ref<StRef<lean::CoreState>>, _w: Erased) -> Obj<IoResult<Bool>> {
        Ok(io_ok(Obj::<Bool>::bool_of(unfold_target(rt, e, state)?)))
    }
}

/// Find an erased FVarId key in a Lean hash map using its derived hash and scrambled bucket index.
fn fvar_hashmap_find<'a, V>(map: Ref<'a, lean::HashMapRaw<lean::FVarId, V>>, key: Ref<'_, lean::FVarId>) -> Option<Ref<'a, V>> {
    let buckets = map.buckets();
    let hash = lean_rt::name::mix_hash(0, key.hash());
    let fold = hash ^ (hash >> 32);
    let index = ((fold ^ (fold >> 16)) as usize) & (buckets.len() - 1);
    let mut list = buckets.get(index).expect("a bucket of the hash");
    while let AssocListView::Cons(c) = list.view() {
        if c.key().eq(key) {
            return Some(c.value());
        }
        list = c.tail();
    }
    None
}

lean_rt::prim! {
    /// `Raw₀.Const.getD` on the abstract interpreter's variable assignments.
    fn fvar_hashmap_get_default[C: Core](_rt: H<C>, map: Ref<lean::HashMapRaw<lean::FVarId, Any>>, key: Ref<lean::FVarId>, default: Ref<Any>) -> Obj {
        Ok(fvar_hashmap_find(map, key).unwrap_or(default).to_owned())
    }
}
lean_rt::prim! {
    fn name_quick_lt[C: Core](_rt: H<C>, a: Ref<lean::Name>, b: Ref<lean::Name>) -> bool { Ok(a.quick_cmp(b).is_lt()) }
}
lean_rt::prim! {
    /// `Name.quickCmp`, as Lean's `Ordering` (`lt`, `eq`, `gt`).
    fn name_quick_cmp[C: Core](_rt: H<C>, a: Ref<lean::Name>, b: Ref<lean::Name>) -> u8 {
        Ok(match a.quick_cmp(b) { std::cmp::Ordering::Less => 0, std::cmp::Ordering::Equal => 1, std::cmp::Ordering::Greater => 2 })
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Std.DHashMap.Internal.Raw₀.Const.getD._at_.Lean.Compiler.LCNF.UnreachableBranches.findVarValue.spec_0._redArg",
        fvar_hashmap_get_default::<C>());
    rt.over_typed("Lean.NameMap.find?", name_map_find::<C>());
    rt.over_typed("Std.DTreeMap.Internal.Impl.Const.get?._at_.Lean.NameMap.find?.spec_0._redArg", name_tree_find::<C>());
    rt.over_typed("Lean.NameMap.contains", name_map_contains::<C>());
    rt.over_typed("Lean.NameSet.contains", name_set_contains::<C>());
    rt.over_typed("Std.DTreeMap.Internal.Impl.contains._at_.Lean.NameMap.contains.spec_0._redArg", name_tree_contains::<C>());
    rt.over_typed("Lean.Meta.Sym.isUnfoldReducibleTarget", unfold_target_full::<C>());
    rt.over_typed("Lean.Meta.Sym.isUnfoldReducibleTarget._redArg", unfold_target_reduced::<C>());
    rt.over_typed("_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps", collect_deps::<C>());
    rt.over_typed("Lean.getConstInfo._at_._private.Lean.Meta.Tactic.Grind.MarkNestedSubsingletons.0.Lean.Meta.Grind.classifyResultType.spec_0", grind_const_info::<C>());
    rt.over_typed("Array.binSearchAux._at_.Lean.getReducibilityStatusCore.spec_1._redArg", reducibility_search::<C>());
    rt.over_typed("Lean.Name.quickLt", name_quick_lt::<C>());
    for name in ["Lean.Name.quickCmp", "_private.Lean.Data.Name.0.Lean.Name.quickCmpImpl"] {
        rt.over_typed(name, name_quick_cmp::<C>());
    }
    rt.over_typed("_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized", levels_normalized_in::<C>());
    rt.over_typed("List.beq._at_.Lean.Core.instantiateTypeLevelParams.spec_2", level_list_eq::<C>());
    rt.over_typed("List.elem._at_.Lean.Meta.Grind.ParentSet.insert.spec_0", parent_contains::<C>());
    rt.over_typed("_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaEq", alpha_eq::<C>());
    rt.over_typed("Lean.PersistentHashMap.findKeyDAux._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_0._redArg", alpha_find_key::<C>());
    rt.over_typed("Lean.PersistentHashMap.findEntryAux._at_.Lean.PersistentHashMap.findEntry?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_0.spec_0._redArg", alpha_find_entry::<C>());
    rt.over_typed("Lean.Core.instantiateTypeLevelParams._redArg", core_type_cache_reduced::<C>());
    rt.over_typed("Lean.Core.instantiateTypeLevelParams", core_type_cache_full::<C>());
    for name in [
        "Std.DHashMap.Internal.AssocList.get?._at_.Std.DHashMap.Internal.Raw₀.Const.get?._at_._private.Lean.Meta.Transform.0.Lean.Core.transform.visit._at_.Lean.Core.transform._at_.Lean.Meta.Sym.normalizeLevels.spec_1.spec_1.spec_4.spec_5._redArg",
        "Std.DHashMap.Internal.AssocList.get?._at_.Std.DHashMap.Internal.Raw₀.Const.get?._at_._private.Lean.Meta.Transform.0.Lean.Meta.transformWithCache.visit._at_.Lean.Meta.transform._at_.Lean.Meta.Sym.unfoldReducible.spec_0.spec_0.spec_4.spec_5._redArg",
    ] {
        rt.over_typed(name, expr_assoc_find::<C>());
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::handles::term as expr;
    use super::super::testing::{lean, lean_and_host};
    use lean_rt::typed::Fun;
    use lean_rt::views::{PhmEntry, PhmNode};

    type Native = crate::meta::Meta;

    fn load() -> Box<super::super::super::Meta<Native>> {
        super::super::super::set_imports(&["Lean".into()]);
        super::super::super::Meta::<Native>::load().expect("meta image")
    }

    fn typed<A: lean_rt::typed::Args, T: lean_rt::typed::Param>(rt: &mut Rt<H<Native>>, name: &str) -> Fun<A, T> {
        let f = super::super::super::fun(rt, name);
        rt.typed_fn(f)
    }

    /// The same `Option`: both `none`, or `some` of the same object.
    fn same_option<T>(a: Ref<Opt<T>>, b: Ref<Opt<T>>) -> bool {
        match (a.get(), b.get()) {
            (None, None) => true,
            (Some(x), Some(y)) => x.same(y),
            _ => false,
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn native_fvar_hashmap_lookup_matches_lean_buckets_and_collisions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let rt = &mut layer.rt;
            let f: Fun<(Ref<lean::HashMapRaw<lean::FVarId, Nat>>, Ref<lean::FVarId>), Obj<Opt<Nat>>> =
                typed(rt, "Std.DHashMap.Internal.Raw₀.Const.get?._at_.Lean.Compiler.LCNF.getType.spec_0._redArg");
            let key = |i: usize| match i {
                0 => Obj::<lean::Name>::anonymous_impl(),
                1 => Obj::<lean::Name>::of_str("hashmap.λ"),
                _ if i % 3 == 0 => Obj::num(Obj::<lean::Name>::of_str("hashmap"), Obj::small(i)),
                _ => Obj::<lean::Name>::of_str(&format!("hashmap.key{i}")),
            };
            let keys: Vec<_> = (0..192).map(key).collect();
            for n in [1, 2, 16, 64, 256] {
                let mut buckets: Vec<Obj<lean::AssocList<lean::FVarId, Nat>>> = (0..n).map(|_| Obj::<lean::AssocList<lean::FVarId, Nat>>::nil()).collect();
                for (i, k) in keys[..128].iter().enumerate() {
                    let hash = lean_rt::name::mix_hash(0, k.borrow().hash());
                    let fold = hash ^ (hash >> 32);
                    let index = ((fold ^ (fold >> 16)) as usize) & (n - 1);
                    let tail = std::mem::replace(&mut buckets[index], Obj::<lean::AssocList<lean::FVarId, Nat>>::nil());
                    buckets[index] = Obj::<lean::AssocList<lean::FVarId, Nat>>::cons(k.clone(), Obj::<Nat>::small(i), tail);
                }
                let map = Obj::<lean::HashMapRaw<lean::FVarId, Nat>>::new(Obj::small(128), Obj::array_of(buckets.into_iter()));
                for i in 0..keys.len() {
                    // A distinct allocation checks structural Name equality.
                    let query = key(i);
                    let expected = rt.call_fn_ir(f, (map.borrow(), query.borrow())).unwrap();
                    let actual = fvar_hashmap_find(map.borrow(), query.borrow());
                    assert_eq!(actual.is_some(), expected.borrow().get().is_some(), "bucket count {n}, key {i}");
                    assert_eq!(actual.is_some(), i < 128);
                    if let Some(value) = actual {
                        assert!(value.same(expected.borrow().get().unwrap()));
                        assert_eq!(value.unbox(), i);
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn name_map_queries_equal_lean_for_persistent_maps_and_sets() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let rt = &mut layer.rt;
            type TestTree = TreeImpl<lean::Name, lean::Name>;
            let find: Fun<(Erased, Ref<TestTree>, Ref<lean::Name>), Obj<Opt<lean::Name>>> = typed(rt, "Lean.NameMap.find?");
            let tree_find: Fun<(Ref<TestTree>, Ref<lean::Name>), Obj<Opt<lean::Name>>> = typed(rt, "Std.DTreeMap.Internal.Impl.Const.get?._at_.Lean.NameMap.find?.spec_0._redArg");
            let contains: Fun<(Erased, Ref<TestTree>, Ref<lean::Name>), bool> = typed(rt, "Lean.NameMap.contains");
            let set_contains: Fun<(Ref<TestTree>, Ref<lean::Name>), bool> = typed(rt, "Lean.NameSet.contains");
            let tree_contains: Fun<(Ref<lean::Name>, Ref<TestTree>), bool> = typed(rt, "Std.DTreeMap.Internal.Impl.contains._at_.Lean.NameMap.contains.spec_0._redArg");
            let insert: Fun<(Erased, Obj<TestTree>, Obj<lean::Name>, Obj<lean::Name>), Obj<TestTree>> = typed(rt, "Lean.NameMap.insert");
            let set_insert: Fun<(Obj<TestTree>, Obj<lean::Name>), Obj<TestTree>> = typed(rt, "Lean.NameSet.insert");
            let mut names: Vec<_> = ["", "tree", "tree.child", "tree.λ", "other", "tree.0"].into_iter().map(|s| if s.is_empty() { Obj::<lean::Name>::anonymous_impl() } else { Obj::<lean::Name>::of_str(s) }).collect();
            for i in 0..64 { names.push(Obj::num(Obj::<lean::Name>::of_str("tree"), Obj::small(i))); }
            // Equal keys need not share their objects with the keys stored in a map.
            let queries: Vec<_> = names.iter().cloned().chain([Obj::<lean::Name>::of_str("missing"), Obj::<lean::Name>::of_str("tree.child")]).collect();
            let empty = || Obj::<TestTree>::leaf();
            let mut trees = vec![(empty(), empty())];
            for reverse in [false, true] {
                let (mut map, mut set) = (empty(), empty());
                for j in 0..names.len() {
                    let i = if reverse { names.len() - 1 - j } else { j };
                    let value = Obj::str(names[i].clone(), Obj::<lean_rt::view::Str>::string_of("value"));
                    map = rt.call_fn(insert, (Erased, map, names[i].clone(), value)).unwrap();
                    set = rt.call_fn(set_insert, (set, names[i].clone())).unwrap();
                    if j % 9 == 0 || j + 1 == names.len() { trees.push((map.clone(), set.clone())); }
                }
            }
            for (map, set) in &trees {
                for key in &queries {
                    let (m, s, k) = (map.borrow(), set.borrow(), key.borrow());
                    for (expected, actual) in [lean_and_host(rt, find, &[], (Erased, m, k)).unwrap(), lean_and_host(rt, tree_find, &[], (m, k)).unwrap()] {
                        assert!(same_option(expected.borrow(), actual.borrow()));
                        if let Some(v) = actual.borrow().get() {
                            assert_eq!(v.to_string().rsplit('.').next(), Some("value"));
                        }
                    }
                    for (expected, actual) in [lean_and_host(rt, contains, &[], (Erased, m, k)).unwrap(), lean_and_host(rt, set_contains, &[], (s, k)).unwrap(), lean_and_host(rt, tree_contains, &[], (k, m)).unwrap()] {
                        assert_eq!(expected, actual);
                    }
                }
            }
        }).unwrap().join().unwrap();
    }

    /// An empty `PersistentHashMap` node.
    fn empty_map<K, V>() -> Obj<PhmNode<K, V>> {
        Obj::<PhmNode<K, V>>::entries(Obj::array_of((0..32).map(|_| Obj::<PhmEntry<K, V, PhmNode<K, V>>>::null())))
    }

    /// A Core state of environment `env` and the given type cache, its other fields empty.
    fn core_state(rt: &mut Rt<H<Native>>, env: Obj, cache: Obj<lean::PhmNode<lean::Name, Prod<List<lean::Level>, lean::Expr>>>) -> Obj<StRef<lean::CoreState>> {
        let caches = Obj::<lean::CoreCache>::new(cache, empty_map());
        let z = || Obj::scalar(0);
        rt.new_ref(Obj::<lean::CoreState>::new(env, Obj::small(0), Obj::<lean::NameGenerator>::new(Obj::<lean::Name>::of_str("_uniq"), Obj::small(1)), z(), z(), caches, z(), z(), z(), Obj::array_of(std::iter::empty())))
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn unfold_targets_equal_lean_across_environment_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            let name = elab.m.st().names.of("UnfoldQuery.target");
            let native = elab.m.st().cnst(name, &[]);
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let native = expr(&mut rt.host, native);
            let initial = super::super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
            let set: Fun<(Obj, Obj<lean::Name>, u8, u8, Obj), Obj> = typed(rt, "_private.Lean.ReducibilityAttrs.0.Lean.setReducibilityStatusCore");
            let projection: Fun<(Obj, Obj<lean::Name>, Obj<lean::Name>, Obj<Nat>, Obj<Nat>, u8), Obj> = typed(rt, "Lean.addProjectionFnInfo");
            let target: Fun<(Ref<lean::Expr>, Ref<StRef<lean::CoreState>>, Erased), Obj<IoResult<Bool>>> = typed(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget._redArg");
            let full: Fun<(Ref<lean::Expr>, Ref<Any>, Ref<StRef<lean::CoreState>>, Erased), Obj<IoResult<Bool>>> = typed(rt, "Lean.Meta.Sym.isUnfoldReducibleTarget");
            let names: Vec<_> = ["UnfoldQuery.target", "UnfoldQuery.proj", "Lean.Grind.EqMatch", "Lean.Grind.MatchCond", "Lean.Grind.nestedDecidable", "Other.Grind.EqMatch", "Lean.Grind.EqMatch.child"].into_iter().map(Obj::<lean::Name>::of_str).collect();
            let mut env = initial.clone();
            for n in &names {
                env = rt.call_fn(set, (env, n.clone(), 0, 0, Obj::scalar(0))).unwrap();
            }
            let extended = rt.call_fn(projection, (env.clone(), names[1].clone(), names[0].clone(), Obj::small(0), Obj::small(0), 0)).unwrap();
            let mut pool = vec![native, mk_bvar(rt, 0).unwrap()];
            for n in &names {
                let u = constructors::mk_level_param(n.clone());
                for us in [Obj::<List<lean::Level>>::list_of(std::iter::empty()), Obj::<List<lean::Level>>::list_of([u].into_iter())] {
                    pool.push(constructors::mk_const(rt, n.clone(), us).unwrap());
                }
            }
            let atoms = pool.clone();
            for e in &atoms {
                pool.push(mk_app(rt, e.clone(), e.clone()).unwrap());
                for kind in [LAM, FORALL] { pool.push(mk_binding(rt, kind, names[0].clone(), e.clone(), pool[1].clone(), 0).unwrap()); }
                pool.push(mk_let(rt, names[0].clone(), pool[1].clone(), e.clone(), pool[1].clone(), false).unwrap());
                pool.push(mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), e.clone()).unwrap());
                pool.push(mk_proj(rt, names[0].clone(), Obj::small(0), e.clone()).unwrap());
            }
            for source in [&initial, &env, &extended, &env, &initial] {
                let state = core_state(rt, source.clone(), empty_map());
                for e in &pool {
                    let (expected, actual) = lean_and_host(rt, target, &[], (e.borrow(), state.borrow(), Erased)).unwrap();
                    assert_eq!(expected.borrow().ok().map(|b| b.get()), actual.borrow().ok().map(|b| b.get()));
                    let (expected, actual) = lean_and_host(rt, full, &[], (e.borrow(), Ref::scalar(0), state.borrow(), Erased)).unwrap();
                    assert_eq!(expected.borrow().ok().map(|b| b.get()), actual.borrow().ok().map(|b| b.get()));
                }
            }
            drop(pool);
            rt.host.reducibility.clear();
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn symbolic_queries_equal_lean_with_shared_and_distinct_children() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            let mut layer = load();
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            type Entry = Prod<lean::Name, lean::ReducibilityStatus>;
            let search: Fun<(Ref<Array<Entry>>, Ref<Entry>, Obj<Nat>, Obj<Nat>), Obj<Opt<Entry>>> = typed(rt, "Array.binSearchAux._at_.Lean.getReducibilityStatusCore.spec_1._redArg");
            let mut names: Vec<_> = (0..20).map(|i| Obj::<lean::Name>::of_str(&format!("Search.n{i}"))).collect();
            names.sort_by(|a, b| a.borrow().quick_cmp(b.borrow()));
            let mut entries = Vec::new();
            for name in &names {
                entries.push(Obj::<Entry>::pair(name.clone(), Obj::<lean::ReducibilityStatus>::reducible()));
                entries.push(Obj::<Entry>::pair(name.clone(), Obj::<lean::ReducibilityStatus>::irreducible()));
            }
            let array = Obj::<Array<Entry>>::array_of(entries.iter().cloned());
            for lo in [0, entries.len() / 3, entries.len() - 1] {
                for hi in [lo, (lo + entries.len() - 1) / 2, entries.len() - 1] {
                    for key in &entries {
                        let (expected, actual) = lean_and_host(rt, search, &[], (array.borrow(), key.borrow(), Obj::small(lo), Obj::small(hi))).unwrap();
                        assert!(same_option(expected.borrow(), actual.borrow()));
                    }
                }
            }
            let alpha: Fun<(Ref<lean::Expr>, Ref<lean::Expr>), bool> = typed(rt, "_private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.alphaEq");
            let member: Fun<(Ref<lean::Expr>, Ref<List<lean::Expr>>), bool> = typed(rt, "List.elem._at_.Lean.Meta.Grind.ParentSet.insert.spec_0");
            let levels: Fun<(Ref<List<lean::Level>>, Ref<List<lean::Level>>), bool> = typed(rt, "List.beq._at_.Lean.Core.instantiateTypeLevelParams.spec_2");
            let normalized: Fun<(Ref<lean::Expr>,), bool> = typed(rt, "_private.Lean.Meta.Sym.Util.0.Lean.Meta.Sym.levelsAlreadyNormalized");
            let dependencies: Fun<(Ref<Array<lean::Expr>>, Ref<lean::Expr>), Obj<Array<Nat>>> = typed(rt, "_private.Lean.Meta.FunInfo.0.Lean.Meta.collectDeps");
            let (x, y) = (Obj::<lean::Name>::of_str("x"), Obj::<lean::Name>::of_str("y"));
            let mut pool = vec![mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 0).unwrap(), mk_bvar(rt, 1).unwrap()];
            pool.push(constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap());
            for name in [&x, &y] {
                pool.push(constructors::mk_const(rt, name.clone(), Obj::list_of(std::iter::empty())).unwrap());
                for bi in [0, 1] {
                    for kind in [LAM, FORALL] { pool.push(mk_binding(rt, kind, name.clone(), pool[0].clone(), pool[2].clone(), bi).unwrap()); }
                }
                pool.push(constructors::mk_fvar(name.clone()));
                pool.push(mk_mvar(name.clone()));
                for i in 0..3 { pool.push(mk_proj(rt, name.clone(), Obj::small(i), pool[0].clone()).unwrap()); }
            }
            for i in 0..3 {
                pool.push(mk_app(rt, pool[i].clone(), pool[2].clone()).unwrap());
                for nd in [false, true] { pool.push(mk_let(rt, x.clone(), pool[i].clone(), pool[0].clone(), pool[2].clone(), nd).unwrap()); }
            }
            for i in 0..3 { pool.push(mk_mdata(rt, Obj::<lean::KVMap>::list_of(std::iter::empty()), pool[i].clone()).unwrap()); }
            // Include repeated variables, non-variables and structurally equal but distinct terms.
            let vars = Obj::<Array<lean::Expr>>::array_of(pool.iter().chain(pool.iter().rev()).cloned().collect::<Vec<_>>().into_iter());
            let mut applications = Vec::new();
            for e in &pool {
                for a in &pool { applications.push(mk_app(rt, e.clone(), a.clone()).unwrap()); }
            }
            for e in pool.iter().chain(&applications) {
                let (expected, actual) = lean_and_host(rt, dependencies, &[], (vars.borrow(), e.borrow())).unwrap();
                assert_eq!(expected.borrow().iter().map(Ref::unbox).collect::<Vec<_>>(), actual.borrow().iter().map(Ref::unbox).collect::<Vec<_>>());
            }
            for a in &pool {
                for b in &pool {
                    let (expected, actual) = lean_and_host(rt, alpha, &[], (a.borrow(), b.borrow())).unwrap();
                    assert_eq!(expected, actual, "alpha equality");
                }
            }
            let find_key: Fun<(Ref<AlphaMap>, usize, Ref<lean::Expr>, Ref<lean::Expr>), Obj<lean::Expr>> = typed(rt, "Lean.PersistentHashMap.findKeyDAux._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.save.spec_0._redArg");
            let find_entry: Fun<(Ref<AlphaMap>, usize, Ref<lean::Expr>), Obj<Opt<Prod<lean::Expr, Any>>>> = typed(rt, "Lean.PersistentHashMap.findEntryAux._at_.Lean.PersistentHashMap.findEntry?._at_._private.Lean.Meta.Sym.AlphaShareCommon.0.Lean.Meta.Sym.go.spec_0.spec_0._redArg");
            // Collision order, empty slots, direct entries, and shared nested references.
            for length in [0, 1, pool.len() / 2, pool.len()] {
                let keys = Obj::<Array<lean::Expr>>::array_of(pool[..length].iter().cloned());
                let values = Obj::<Array<Any>>::array_of((0..length).map(Obj::scalar));
                let collision = Obj::<AlphaMap>::collision(keys, values);
                let direct = Obj::<PhmEntry<lean::Expr, Any, AlphaMap>>::entry(pool[0].clone(), Obj::scalar(17));
                let reference = Obj::<PhmEntry<lean::Expr, Any, AlphaMap>>::ref_(collision.clone());
                let mut slots: Vec<_> = (0..32).map(|_| Obj::<PhmEntry<lean::Expr, Any, AlphaMap>>::null()).collect();
                slots[3] = direct; slots[7] = reference;
                let branch = Obj::<AlphaMap>::entries(Obj::array_of(slots.into_iter()));
                for (root, hash) in [(&collision, 0), (&branch, 3), (&branch, 7), (&branch, 15)] {
                    for key in &pool {
                        let (expected, actual) = lean_and_host(rt, find_key, &[], (root.borrow(), hash, key.borrow(), pool[0].borrow())).unwrap();
                        assert!(expected.borrow().same(actual.borrow()));
                        let (expected, actual) = lean_and_host(rt, find_entry, &[], (root.borrow(), hash, key.borrow())).unwrap();
                        match (expected.borrow().get(), actual.borrow().get()) {
                            (None, None) => {}
                            (Some(e), Some(a)) => assert!(e.fst().same(a.fst()) && e.snd().same(a.snd())),
                            _ => panic!("one lookup found an entry, the other none"),
                        }
                    }
                }
            }
            let assoc = rt.fns.iter().position(|f| {
                let n = lean_rt::name::name_string(f.name);
                n.starts_with("Std.DHashMap.Internal.AssocList.get?.") && n.contains("normalizeLevels") && n.ends_with("._redArg")
            }).unwrap() as u32;
            let assoc: Fun<(Ref<lean::Expr>, Ref<lean::AssocList<lean::Expr, Any>>), Obj<Opt<Any>>> = rt.typed_fn(assoc);
            let mut associations = Obj::<lean::AssocList<lean::Expr, Any>>::nil();
            for (i, key) in pool.iter().enumerate() {
                associations = Obj::<lean::AssocList<lean::Expr, Any>>::cons(key.clone(), Obj::scalar(i), associations);
                for query in &pool {
                    let (expected, actual) = lean_and_host(rt, assoc, &[], (query.borrow(), associations.borrow())).unwrap();
                    assert!(same_option(expected.borrow(), actual.borrow()));
                }
            }
            let mut xs = Obj::<List<lean::Expr>>::list_of(std::iter::empty());
            for a in &pool {
                xs = Obj::<List<lean::Expr>>::cons(a.clone(), xs);
                for b in &pool {
                    let (expected, actual) = lean_and_host(rt, member, &[], (b.borrow(), xs.borrow())).unwrap();
                    assert_eq!(expected, actual);
                }
            }
            let (u, v) = (constructors::mk_level_param(x.clone()), constructors::mk_level_param(y.clone()));
            let max = constructors::mk_level_max(rt, false, u.clone(), v.clone()).unwrap();
            let mut lists = vec![Obj::<List<lean::Level>>::list_of(std::iter::empty())];
            for a in [Obj::<lean::Level>::zero_impl(), u.clone(), v.clone(), max] { lists.push(Obj::list_of([a].into_iter())); }
            for us in &lists { pool.push(constructors::mk_const(rt, x.clone(), us.clone()).unwrap()); }
            for e in &pool {
                let (expected, actual) = lean_and_host(rt, normalized, &[], (e.borrow(),)).unwrap();
                assert_eq!(expected, actual);
            }
            for a in &lists {
                for b in &lists {
                    let (expected, actual) = lean_and_host(rt, levels, &[], (a.borrow(), b.borrow())).unwrap();
                    assert_eq!(expected, actual);
                }
            }
            let instantiate: Fun<(Obj<lean::ConstantVal>, Obj<List<lean::Level>>, Ref<StRef<lean::CoreState>>, Erased), Obj<IoResult<lean::Expr>>> = typed(rt, "Lean.Core.instantiateTypeLevelParams._redArg");
            let cache = empty_map::<lean::Name, Prod<List<lean::Level>, lean::Expr>>();
            let (expected_state, actual_state) = (core_state(rt, Obj::scalar(0), cache.clone()), core_state(rt, Obj::scalar(0), cache));
            let ty = constructors::mk_sort(rt, u.clone()).unwrap();
            let cv = Obj::<lean::ConstantVal>::new(x.clone(), Obj::list_of([x.clone()].into_iter()), ty);
            for us in lists.iter().chain(lists.iter().rev()).chain(lists.iter()) {
                let expected = lean(rt, instantiate, &[], (cv.clone(), us.clone(), expected_state.borrow(), Erased)).unwrap();
                let actual = rt.call_fn(instantiate, (cv.clone(), us.clone(), actual_state.borrow(), Erased)).unwrap();
                let (e, a) = (expected.borrow().ok().unwrap(), actual.borrow().ok().unwrap());
                assert!(eq(rt, a, e, true).unwrap());
                let cached = |rt: &Rt<H<Native>>, state: &Obj<StRef<lean::CoreState>>| {
                    let mut out = Vec::new();
                    let map = state.borrow().get(rt).cache().inst_level_type();
                    super::super::super::phm::phm_all(map, &mut out);
                    out.len()
                };
                let (a, e) = (cached(rt, &actual_state), cached(rt, &expected_state));
                assert_eq!(a, 1); assert_eq!(e, 1);
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }
}
