//! Native info trees (`elab::info_tree`) as Lean `InfoTree`s, made when the declaration whose terms they refer to ends.
//! Scoped command contexts are captured where Lean saves them (`withSaveInfoContext`). Their terms, metavariables instantiated,
//! and local contexts are materialized as Lean objects, so that the trees outlive the declaration; a tree Lean code
//! recorded is made so too (`Leap.freezeInfoTree`, whose primitives this module implements). The engine's free
//! variables and metavariables get names of the conversion's own, distinct from every other conversion's.
#![forbid(unsafe_code)]
use crate::elab::lean_meta::lend::Lend as _;
use super::{MetaHost, boundary, env, handles, parser, state, syntax};
use crate::core::Core;
use crate::elab::info_tree::{Context, Elaborator, Info, InfoAssignment, LeanContext, LeanTree, TacticState, Tree};
use crate::expr::{E, Expr};
use crate::level::{LNode, Level};
use crate::meta::Ctx;
use crate::meta::projection::{History, Metavariables, Reference, TacticVersion};
use crate::syntax::Syntax;
use handles::tags;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::name::{NameKey, NameMap, NameRef};
use lean_rt::obj::*;
use lean_rt::view::{Array, List, Opt, Prod};
use lean_rt::views::{self as lean, MetavarContext};
use rustc_hash::FxHashMap;
use std::rc::Rc;

type H<C> = MetaHost<C>;

/// A tactic's projected metavariable context, as Lean's.
pub(super) type Projection = (Rc<Metavariables>, Obj<MetavarContext>);

/// External object kinds for lazy tactic `MetavarContext` stand-ins (and their lazy `eAssignment` field)
/// handed to file-build frontend linters. `UnusedVariables` collects every `ti.mctxAfter.eAssignment`
/// (`proj[8]`) and inspects it only when a declaration has an unused binder; keeping both the context
/// and its `eAssignment` lazy avoids building per-tactic metavariable projections unless a linter
/// actually reads them.
pub(super) const K_LAZY_MCTX: usize = 22;
pub(super) const K_LAZY_EASSIGNMENT: usize = 23;

enum LazyMctxSpec {
    Tactic(TacticVersion, TacticRoots),
    Command(Vec<u32>, Vec<u32>, Vec<Ctx>),
}

pub(super) struct LazyTacticMctxInner {
    epoch: usize,
    spec: std::cell::RefCell<Option<LazyMctxSpec>>,
    materialized: std::cell::OnceCell<Obj<MetavarContext>>,
}

struct LazyTacticMctx {
    inner: Rc<LazyTacticMctxInner>,
    /// Lazy wrapper for `mctx.eAssignment` (`state::mctx::EASSIGNMENT`), initialized on first `proj[8]`
    /// so `ext_proj` returns a borrow without creating a reference cycle back to `LazyTacticMctx`.
    lazy_e_assignment: std::cell::OnceCell<Obj>,
}

impl lean_rt::containers::ExternalKind for LazyTacticMctx {
    const KIND: usize = K_LAZY_MCTX;
}

impl lean_rt::containers::StandIn for LazyTacticMctx {
    type For = MetavarContext;
}

struct LazyEAssignment {
    inner: Rc<LazyTacticMctxInner>,
}

impl lean_rt::containers::ExternalKind for LazyEAssignment {
    const KIND: usize = K_LAZY_EASSIGNMENT;
}

fn fvar_only_prefix_obj() -> Obj<lean::Name> {
    Obj::<lean::Name>::of_str("_leap_fvar")
}

fn insts_live<C: Core>(
    rt: &mut Rt<H<C>>,
    c: Ctx,
    cache: &mut FxHashMap<u32, Obj<Array<lean::LocalInstance>>>,
) -> Obj<Array<lean::LocalInstance>> {
    if let Some(o) = cache.get(&c.0) {
        return o.clone();
    }
    let mut v = Vec::new();
    for x in rt.elab().m.ctx_insts(c) {
        let d = rt.elab().m.fdecl(x).clone();
        if !d.inst {
            continue;
        }
        let saved = rt.elab().m.lctx();
        rt.elab().m.set_lctx(c);
        let cls = rt.elab().m.is_class(d.ty);
        rt.elab().m.set_lctx(saved);
        let Ok(Some(cls)) = cls else { continue };
        let fv = rt.elab().m.st().fvar(x);
        let fv = boundary::lean_expr(&mut rt.host, fv);
        v.push(Obj::<lean::LocalInstance>::new(syntax::lean_name_owned(&mut rt.host, cls), fv));
    }
    let a = Obj::array_of(v.into_iter().rev());
    cache.insert(c.0, a.clone());
    a
}

fn projected_context_live<C: Core>(
    rt: &mut Rt<H<C>>,
    projection: Rc<Metavariables>,
) -> R<Obj<MetavarContext>> {
    let last = rt.host.info_projection.take();
    let empty_fvars = im::OrdMap::new();
    let (old_exprs, old_levels, old_fvars, mut m) = match &last {
        Some((old, m)) => (old.exprs.as_slice(), old.levels.as_slice(), &old.fvar_assignments, m.clone()),
        None => (&[][..], &[][..], &empty_fvars, empty_mctx_obj(rt)?),
    };
    let mut insts_cache: FxHashMap<u32, Obj<Array<lean::LocalInstance>>> = FxHashMap::default();
    let fvar_only_prefix = fvar_only_prefix_obj();
    m = state::with_depth(rt, m, projection.depth)?;
    for (old, new) in projection_delta(old_exprs, &projection.exprs, |d| d.0) {
        let i = new.or(old).expect("a declaration to update").0;
        let id = handles::mvar_name(&mut rt.host, i);
        let name = id.borrow();
        let old_decl = old.map(|(_, d, _, _)| d);
        let decl = new.map(|(_, d, _, _)| d);
        if decl != old_decl {
            m = if let Some(d) = decl {
                let user = syntax::lean_name_owned(&mut rt.host, d.user_name);
                let lctx = state::lean_lctx(rt, d.lctx)?;
                let insts = insts_live(rt, d.lctx, &mut insts_cache);
                let ty = boundary::lean_expr(&mut rt.host, d.ty);
                let kind = match d.kind {
                    crate::meta::MKind::Natural => 0,
                    crate::meta::MKind::Synthetic => 1,
                    crate::meta::MKind::SyntheticOpaque => 2,
                };
                let d = state::expr_decl(user, lctx, insts, ty, kind, d.num_scope_args as usize, d.depth, i as usize);
                state::add_decl_of(m, name, d)
            } else {
                state::erase_field(m, state::mctx::DECLS, name)
            };
        }
        let value = new.and_then(|d| d.2);
        if value != old.and_then(|d| d.2) {
            let value = value.map(|e| boundary::lean_expr(&mut rt.host, e));
            m = match value {
                Some(v) => state::assign_expr(m, name, v),
                None => state::erase_field(m, state::mctx::EASSIGNMENT, name),
            };
        }
        let delayed = new.and_then(|d| d.3.as_ref());
        if delayed != old.and_then(|d| d.3.as_ref()) {
            let value = if let Some(delayed) = delayed {
                let fvars = delayed.fvars.iter().map(|&i| {
                    let e = rt.elab().m.st().fvar(i);
                    boundary::lean_expr(&mut rt.host, e)
                }).collect::<Vec<_>>();
                let pending = handles::mvar_name(&mut rt.host, delayed.pending);
                Some(Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending))
            } else {
                None
            };
            m = match value {
                Some(v) => state::assign_delayed(m, name, v),
                None => state::erase_field(m, state::mctx::DASSIGNMENT, name),
            };
        }
    }
    if !(old_fvars.ptr_eq(&projection.fvar_assignments)
        || (old_fvars.is_empty() && projection.fvar_assignments.is_empty()))
    {
        for diff in old_fvars.diff(&projection.fvar_assignments) {
            let (i, value) = match diff {
                im::ordmap::DiffItem::Add(i, e) | im::ordmap::DiffItem::Update { new: (i, e), .. } => (*i, Some(*e)),
                im::ordmap::DiffItem::Remove(i, _) => (*i, None),
            };
            let id = Conv::var(&fvar_only_prefix, 0, i);
            let value = value.map(|e| boundary::lean_expr(&mut rt.host, e));
            m = match value {
                Some(v) => state::assign_expr(m, id.borrow(), v),
                None => state::erase_field(m, state::mctx::EASSIGNMENT, id.borrow()),
            };
        }
    }
    for (old, new) in projection_delta(old_levels, &projection.levels, |d| d.0) {
        let i = new.or(old).expect("a universe declaration to update").0;
        let id = handles::lmvar_name(&mut rt.host, i);
        let name = id.borrow();
        if new.map(|d| d.1) != old.map(|d| d.1) {
            m = if let Some(&(_, depth, _)) = new {
                state::add_level_decl(m, name, depth, i as usize)
            } else {
                state::erase_field(m, state::mctx::LDECLS, name)
            };
        }
        let value = new.and_then(|d| d.2);
        if value != old.and_then(|d| d.2) {
            let value = value.map(|l| handles::level(&mut rt.host, l));
            m = match value {
                Some(v) => state::assign_level(m, name, v),
                None => state::erase_field(m, state::mctx::LASSIGNMENT, name),
            };
        }
    }
    let old_names = old_exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
    let new_names = projection.exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
    if !old_names.eq(new_names.clone()) {
        let empty = empty_mctx_obj(rt)?;
        m = state::with_user_names(rt, m, empty.borrow())?;
        for (i, name) in new_names {
            let id = handles::mvar_name(&mut rt.host, i);
            let name = syntax::lean_name_owned(&mut rt.host, name);
            m = state::add_user_name(m, name, id.borrow());
        }
    }
    let next_expr = projection.exprs.last().map_or(0, |d| d.0 as usize + 1);
    let next_level = projection.levels.last().map_or(0, |d| d.0 as usize + 1);
    m = state::with_counters(rt, m, next_expr, next_level)?;
    rt.host.info_projection = Some((projection, m.clone()));
    Ok(m)
}

fn collect_expr_refs<C: Core>(
    m: &C,
    history: &mut History,
    e: Expr,
    mvars: &mut Vec<u32>,
    mvars_seen: &mut rustc_hash::FxHashSet<u32>,
    lmvars: &mut Vec<u32>,
    lmvars_seen: &mut rustc_hash::FxHashSet<u32>,
) {
    if !m.st_ref().ex.has_any_mvar(e) {
        return;
    }
    for &reference in history.term_references(m, e) {
        match reference {
            Reference::Expr(i) if mvars_seen.insert(i) => mvars.push(i),
            Reference::Level(i) if lmvars_seen.insert(i) => lmvars.push(i),
            _ => {}
        }
    }
}

fn collect_ctx_refs<C: Core>(
    m: &mut C,
    history: &mut History,
    mut c: Ctx,
    ctxs_seen: &mut rustc_hash::FxHashSet<u32>,
    mvars: &mut Vec<u32>,
    mvars_seen: &mut rustc_hash::FxHashSet<u32>,
    lmvars: &mut Vec<u32>,
    lmvars_seen: &mut rustc_hash::FxHashSet<u32>,
) {
    while ctxs_seen.insert(c.0) {
        let Some((prev, x)) = m.ctx_tail(c) else { break };
        let (ty, val) = {
            let fd = m.fdecl(x);
            (fd.ty, fd.val)
        };
        collect_expr_refs(m, history, ty, mvars, mvars_seen, lmvars, lmvars_seen);
        if m.st_ref().ex.has_any_mvar(ty) {
            let inst = m.instantiate_mvars(ty);
            collect_expr_refs(m, history, inst, mvars, mvars_seen, lmvars, lmvars_seen);
        }
        if let Some(v) = val {
            collect_expr_refs(m, history, v, mvars, mvars_seen, lmvars, lmvars_seen);
            if m.st_ref().ex.has_any_mvar(v) {
                let inst = m.instantiate_mvars(v);
                collect_expr_refs(m, history, inst, mvars, mvars_seen, lmvars, lmvars_seen);
            }
        }
        c = prev;
    }
}

fn collect_level_lmvars(
    st: &crate::env::Store,
    l: Level,
    lmvars: &mut Vec<u32>,
    lmvars_seen: &mut rustc_hash::FxHashSet<u32>,
) {
    if !st.lv.has_mvar(l) {
        return;
    }
    let mut stack = vec![l];
    while let Some(u) = stack.pop() {
        if !st.lv.has_mvar(u) { continue; }
        match st.lv.get(u) {
            crate::level::LNode::MVar(i) => {
                if lmvars_seen.insert(i) { lmvars.push(i); }
            }
            crate::level::LNode::Succ(a) => stack.push(a),
            crate::level::LNode::Max(a, b) | crate::level::LNode::IMax(a, b) => {
                stack.push(a);
                stack.push(b);
            }
            _ => {}
        }
    }
}

fn declare_live<C: Core>(
    rt: &mut Rt<H<C>>,
    mut mvars: Vec<u32>,
    mut lmvars: Vec<u32>,
    local_ctxs: Vec<Ctx>,
) -> R<Obj<MetavarContext>> {
    let mut mvars_seen: rustc_hash::FxHashSet<u32> = mvars.iter().copied().collect();
    let mut lmvars_seen: rustc_hash::FxHashSet<u32> = lmvars.iter().copied().collect();
    let mut ctxs_seen: rustc_hash::FxHashSet<u32> = rustc_hash::FxHashSet::default();
    let mut history = std::mem::take(&mut rt.host.info_history);
    for c in local_ctxs {
        collect_ctx_refs(&mut rt.elab().m, &mut history, c, &mut ctxs_seen, &mut mvars, &mut mvars_seen, &mut lmvars, &mut lmvars_seen);
    }
    if mvars.is_empty() && lmvars.is_empty() {
        rt.host.info_history = history;
        return empty_mctx_obj(rt);
    }
    struct DeclParts {
        un: Obj<lean::Name>,
        lctx: Obj<lean::LocalContext>,
        insts: Obj<Array<lean::LocalInstance>>,
        ty: Obj<lean::Expr>,
        kind: u8,
        num_scope_args: usize,
    }
    let mut insts_cache: FxHashMap<u32, Obj<Array<lean::LocalInstance>>> = FxHashMap::default();
    let mut decls = Vec::new();
    let mut assigns = Vec::new();
    let mut delays = Vec::new();
    let mut i = 0;
    while i < mvars.len() {
        let x = mvars[i];
        i += 1;
        let d = rt.elab().m.mdecl(x).clone();
        if !d.declared() {
            continue;
        }
        collect_ctx_refs(&mut rt.elab().m, &mut history, d.lctx, &mut ctxs_seen, &mut mvars, &mut mvars_seen, &mut lmvars, &mut lmvars_seen);
        let un = syntax::lean_name_owned(&mut rt.host, d.user_name);
        let lctx = state::lean_lctx(rt, d.lctx)?;
        let insts = insts_live(rt, d.lctx, &mut insts_cache);
        let ty_e = if rt.elab().m.st_ref().ex.has_any_mvar(d.ty) {
            rt.elab().m.instantiate_mvars(d.ty)
        } else {
            d.ty
        };
        collect_expr_refs(&rt.elab().m, &mut history, ty_e, &mut mvars, &mut mvars_seen, &mut lmvars, &mut lmvars_seen);
        let ty = boundary::lean_expr(&mut rt.host, ty_e);
        let kind = match d.kind {
            crate::meta::MKind::Natural => 0,
            crate::meta::MKind::Synthetic => 1,
            crate::meta::MKind::SyntheticOpaque => 2,
        };
        decls.push((x, DeclParts { un, lctx, insts, ty, kind, num_scope_args: d.num_scope_args as usize }));
        if let Some(v) = rt.elab().m.assignment(x) {
            let v = rt.elab().m.instantiate_mvars(v);
            collect_expr_refs(&rt.elab().m, &mut history, v, &mut mvars, &mut mvars_seen, &mut lmvars, &mut lmvars_seen);
            let v = boundary::lean_expr(&mut rt.host, v);
            assigns.push((x, v));
        }
        if let Some(d) = rt.elab().m.delayed(x).cloned() {
            let mut fvars = Vec::with_capacity(d.fvars.len());
            for &fi in &d.fvars {
                let e = rt.elab().m.st().fvar(fi);
                fvars.push(boundary::lean_expr(&mut rt.host, e));
            }
            if mvars_seen.insert(d.pending) {
                mvars.push(d.pending);
            }
            delays.push((x, fvars, d.pending));
        }
    }
    rt.host.info_history = history;
    let declared: rustc_hash::FxHashSet<u32> = decls.iter().map(|(x, _)| *x).collect();
    let mut deps: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
    for &(x, _) in &decls {
        let d = rt.elab().m.mdecl(x).clone();
        let mut terms = vec![d.ty];
        for y in rt.elab().m.ctx_fvars(d.lctx) {
            let fd = rt.elab().m.fdecl(y).clone();
            terms.push(fd.ty);
            terms.extend(fd.val);
        }
        let mut ds = Vec::new();
        for t in terms {
            let t = rt.elab().m.instantiate_mvars(t);
            ds.extend(rt.elab().m.collect_mvars(t).into_iter().filter(|y| *y != x && declared.contains(y)));
        }
        deps.insert(x, ds);
    }
    let mut order = Vec::with_capacity(decls.len());
    let mut done = rustc_hash::FxHashSet::default();
    let mut open = rustc_hash::FxHashSet::default();
    let mut ids: Vec<u32> = decls.iter().map(|(x, _)| *x).collect();
    ids.sort();
    for x in ids {
        let mut stack = vec![(x, false)];
        while let Some((y, ready)) = stack.pop() {
            if done.contains(&y) { continue; }
            if ready { done.insert(y); order.push(y); continue; }
            if !open.insert(y) { continue; }
            stack.push((y, true));
            stack.extend(deps[&y].iter().filter(|z| !done.contains(z)).map(|&z| (z, false)));
        }
    }
    let mut by_id: FxHashMap<u32, DeclParts> = decls.into_iter().collect();
    let mut m = empty_mctx_obj(rt)?;
    let num_exprs = order.len();
    for (idx, x) in order.into_iter().enumerate() {
        let parts = by_id.remove(&x).expect("a collected metavariable declaration");
        let name = handles::mvar_name(&mut rt.host, x);
        let d = state::expr_decl(parts.un.clone(), parts.lctx, parts.insts, parts.ty, parts.kind, parts.num_scope_args, 0, idx);
        m = state::add_decl_of(m, name.borrow(), d);
        if !parts.un.borrow().is_scalar() {
            m = state::add_user_name(m, parts.un, name.borrow());
        }
    }
    let mut lassigns = Vec::new();
    let mut j = 0;
    while j < lmvars.len() {
        let l = lmvars[j];
        j += 1;
        if let Some(lv) = rt.elab().m.lassignment(l) {
            let lv = rt.elab().m.instantiate_level(lv);
            collect_level_lmvars(rt.elab().m.st_ref(), lv, &mut lmvars, &mut lmvars_seen);
            lassigns.push((l, handles::level(&mut rt.host, lv)));
        }
    }
    let mut lmvars_sorted = lmvars;
    lmvars_sorted.sort_unstable();
    lmvars_sorted.dedup();
    let num_levels = lmvars_sorted.len();
    for (idx, l) in lmvars_sorted.into_iter().enumerate() {
        let name = handles::lmvar_name(&mut rt.host, l);
        m = state::add_level_decl(m, name.borrow(), 0, idx);
    }
    m = state::with_counters(rt, m, num_exprs, num_levels)?;
    for (l, lv) in lassigns {
        let name = handles::lmvar_name(&mut rt.host, l);
        m = state::assign_level(m, name.borrow(), lv);
    }
    for (x, v) in assigns {
        let name = handles::mvar_name(&mut rt.host, x);
        m = state::assign_expr(m, name.borrow(), v);
    }
    for (x, fvars, pending) in delays {
        let name = handles::mvar_name(&mut rt.host, x);
        let pending = handles::mvar_name(&mut rt.host, pending);
        m = state::assign_delayed(m, name.borrow(), Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending));
    }
    Ok(m)
}

fn materialize_lazy_inner<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    inner: &'a LazyTacticMctxInner,
) -> R<Ref<'a, MetavarContext>> {
    if let Some(m) = inner.materialized.get() {
        return Ok(m.borrow());
    }
    if inner.epoch != rt.host.info_epoch {
        return Err(Trap("stale lazy tactic context materialized after its declaration ended".into()));
    }
    let spec = inner
        .spec
        .borrow_mut()
        .take()
        .ok_or_else(|| Trap("lazy tactic context materialized before finish or re-entrantly".into()))?;
    let log_len = rt.host.hs.named_levels.log.len();
    let built_res = match spec {
        LazyMctxSpec::Tactic(version, mut roots) => {
            roots.terms.sort_unstable();
            roots.terms.dedup();
            roots.locals.sort_unstable_by_key(|c| c.0);
            roots.locals.dedup();
            let mut history = std::mem::take(&mut rt.host.info_history);
            let projection = Rc::new(rt.elab().m.project_tactic_version(&version, &mut history, roots.terms, &roots.locals));
            rt.host.info_history = history;
            projected_context_live(rt, projection)
        }
        LazyMctxSpec::Command(mvars, lmvars, local_ctxs) => declare_live(rt, mvars, lmvars, local_ctxs),
    };
    for &i in &rt.host.hs.named_levels.log[log_len..] {
        rt.host.hs.named_levels.seen.remove(&i);
    }
    rt.host.hs.named_levels.log.truncate(log_len);
    let built = built_res?;
    rt.host.frozen_mctxs.insert(built.borrow(), ContextStorage::Linter);
    Ok(inner.materialized.get_or_init(|| built).borrow())
}

/// Materialize every still-pending lazy linter `MetavarContext` of the current command before
/// `state::sync` mutates `rt.elab().m`.
#[inline(always)]
pub(super) fn materialize_all_lazy_mctxs<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    if rt.host.pending_lazy_mctxs.is_empty() {
        return Ok(());
    }
    materialize_all_lazy_mctxs_slow(rt)
}

#[cold]
#[inline(never)]
fn materialize_all_lazy_mctxs_slow<C: Core>(rt: &mut Rt<H<C>>) -> R<()> {
    let pending = std::mem::take(&mut rt.host.pending_lazy_mctxs);
    let epoch = rt.host.info_epoch;
    for inner in pending {
        if inner.epoch == epoch && inner.materialized.get().is_none() && inner.spec.borrow().is_some() {
            let _ = materialize_lazy_inner(rt, &inner)?;
        }
    }
    Ok(())
}

/// Concrete `MetavarContext` for `m`: itself when already a Lean constructor, or materialized when it is
/// a lazy tactic stand-in (`K_LAZY_MCTX`).
pub(super) fn resolve_mctx<C: Core>(
    rt: &mut Rt<H<C>>,
    m: Ref<'_, MetavarContext>,
) -> R<Obj<MetavarContext>> {
    if let Some(ext) = m.external::<LazyTacticMctx>() {
        return Ok(materialize_lazy_inner(rt, &ext.get().inner)?.to_owned());
    }
    Ok(m.to_owned())
}

/// `proj[i]` on a `K_LAZY_MCTX` stand-in. Field `state::mctx::EASSIGNMENT` returns a `K_LAZY_EASSIGNMENT`
/// wrapper without materializing the context until its entries are actually inspected.
pub(super) fn lazy_mctx_field<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    o: Ref<'a>,
    i: usize,
) -> R<Ref<'a>> {
    let ext = o
        .external::<LazyTacticMctx>()
        .ok_or_else(|| Trap("lazy_mctx_field on non-LazyTacticMctx".into()))?;
    let data = ext.get();
    if i == state::mctx::EASSIGNMENT {
        if let Some(m) = data.inner.materialized.get() {
            return Ok(m.borrow().erase().field(state::mctx::EASSIGNMENT));
        }
        let wrapped = data.lazy_e_assignment.get_or_init(|| {
            let e = Obj::<lean_rt::containers::External<LazyEAssignment>>::new(LazyEAssignment {
                inner: Rc::clone(&data.inner),
            });
            e.mark_mt();
            e.erase()
        });
        return Ok(wrapped.borrow());
    }
    let m = materialize_lazy_inner(rt, &data.inner)?;
    Ok(m.erase().field(i))
}

/// `case` tag on a `K_LAZY_EASSIGNMENT` stand-in: materializes its `MetavarContext` and returns the
/// `PhmNode` constructor tag (`Entries` / `Collision`).
pub(super) fn lazy_eassignment_tag<C: Core>(rt: &mut Rt<H<C>>, o: Ref<'_>) -> R<usize> {
    let ext = o
        .external::<LazyEAssignment>()
        .ok_or_else(|| Trap("lazy_eassignment_tag on non-LazyEAssignment".into()))?;
    let m = materialize_lazy_inner(rt, &ext.get().inner)?;
    Ok(m.erase().field(state::mctx::EASSIGNMENT).obj_tag() as usize)
}

/// `proj[i]` on a `K_LAZY_EASSIGNMENT` stand-in: materializes its `MetavarContext` and returns field `i`
/// of its `eAssignment` `PhmNode`.
pub(super) fn lazy_eassignment_field<'a, C: Core>(
    rt: &mut Rt<H<C>>,
    o: Ref<'a>,
    i: usize,
) -> R<Ref<'a>> {
    let ext = o
        .external::<LazyEAssignment>()
        .ok_or_else(|| Trap("lazy_eassignment_field on non-LazyEAssignment".into()))?;
    let m = materialize_lazy_inner(rt, &ext.get().inner)?;
    Ok(m.erase().field(state::mctx::EASSIGNMENT).field(i))
}


/// One conversion: its materialized objects, each map holding one reference.
pub struct Conv {
    /// `_uniq`, the prefix of the names the conversion gives the engine's free variables, metavariables and
    /// universe metavariables: `_uniq.n` as Lean's name generator names them, `n` in a range of each kind's own for
    /// the conversion (`var_bases`).
    fvar_prefix: Obj<lean::Name>,
    mvar_prefix: Obj<lean::Name>,
    lmvar_prefix: Obj<lean::Name>,
    /// Reserved prefix (`_leap_fvar`) for unreachable local-bearing assignments stored in `eAssignment`
    /// only for the unused-variables linter, without `decls` entries.
    fvar_only_prefix: Obj<lean::Name>,
    /// The first number of each kind's names (free variables, metavariables, universe metavariables).
    var_bases: [u64; 3],
    keep_var_names: bool,
    /// The name generator's prefix of the trees' command contexts, which Lean code making metavariables in them
    /// (`ContextInfo.runMetaM`) uses: distinct from the names of the metavariables the context declares.
    ngen_prefix: Obj<lean::Name>,
    exprs: FxHashMap<u32, Obj<lean::Expr>>,
    levels: FxHashMap<u32, Obj<lean::Level>>,
    lctxs: FxHashMap<u32, Obj<lean::LocalContext>>,
    raw_lctxs: FxHashMap<u32, Obj<lean::LocalContext>>,
    tactic_history: History,
    tactic_contexts: FxHashMap<TacticVersion, usize>,
    epoch: usize,
    pending_contexts: Vec<(TacticVersion, TacticRoots, Shell, Obj<MetavarContext>)>,
    pending_lazy: Vec<(TacticVersion, TacticRoots, Rc<LazyTacticMctxInner>, Obj<MetavarContext>)>,
    last_projection: Option<Projection>,
    /// Children of a tactic use its after context, up to another tactic or command context.
    tactic_roots: Option<TacticRoots>,
    stxs: FxHashMap<(usize, crate::syntax::Info), Obj<lean::Syntax>>,
    elaborators: FxHashMap<(u8, u32), Obj<lean::Name>>,
    /// Lean objects (terms, levels, local contexts) of Lean code's trees, by address, as materialized; the keys
    /// are held too, so that their addresses are not reused while the conversion runs.
    lean_levels: FxHashMap<usize, (Obj<lean::Level>, Obj<lean::Level>)>,
    lean_exprs: FxHashMap<usize, (Obj<lean::Expr>, Obj<lean::Expr>)>,
    lean_mctxs: FxHashMap<usize, (Obj<MetavarContext>, Obj<MetavarContext>)>,
    lean_lctxs: FxHashMap<(usize, usize), (Option<Obj<MetavarContext>>, Obj<lean::LocalContext>, Obj<lean::LocalContext>)>,
    /// The engine's metavariables and universe metavariables the conversion's objects mention, which its
    /// metavariable context declares.
    mvars: Vec<u32>,
    mvars_seen: rustc_hash::FxHashSet<u32>,
    lmvars: Vec<u32>,
    lmvars_seen: rustc_hash::FxHashSet<u32>,
    /// The holes of the trees made so far that the conversion's assignment can fill: native holes, and those of Lean
    /// code's trees it named.
    holes: Vec<u32>,
    insts: FxHashMap<u32, Obj<Array<lean::LocalInstance>>>,
    env: Obj,
    /// The conversion's metavariable context, made empty and given its declarations once the trees are made; for a
    /// live conversion, the Lean caller's.
    mctx: Option<Obj<MetavarContext>>,
    mctx_shell: Option<Shell>,
    mctx_lazy: Option<Rc<LazyTacticMctxInner>>,
    /// A conversion for Lean code running in the declaration: the engine's terms, local contexts and variables as
    /// the meta layer gives them to Lean code, which the trees are frozen with when the declaration ends.
    live: bool,
    /// Whether this conversion builds and declares its own command `MetavarContext` (`convert` and `convert_for_linters`),
    /// as opposed to sharing a live Lean caller's (`push_core_trees`).
    declare_mctx: bool,
    /// Compact `FVar`-only `Expr` spines for unreachable `fvar_assignments` in frozen conversions.
    fvar_spines: FxHashMap<u32, Obj<lean::Expr>>,
    /// Local contexts visited during a live linter conversion, scanned lazily if the command `MetavarContext`
    /// is materialized.
    local_ctxs: Vec<Ctx>,
}

#[derive(Default)]
struct TacticRoots {
    terms: Vec<Expr>,
    locals: Vec<Ctx>,
}

/// The metavariable contexts the current top-level command's conversions made, each owned so that its address names it
/// while the command's trees can hold it.
#[derive(Default)]
pub struct FrozenContexts {
    owned: FxHashMap<usize, (Obj<MetavarContext>, ContextStorage)>,
    live_after_sweep: usize,
    inst_caches: FxHashMap<usize, super::terms::Instantiated>,
    inst_entries: usize,
}

enum ContextStorage {
    Frozen,
    /// A native tactic context handed to Lean with live terms and names.
    Tactic(std::rc::Rc<Metavariables>),
    /// A command context handed to file-build frontend linters with live terms and names.
    Linter,
}

impl FrozenContexts {
    /// This context's bindings are materialized Lean objects and can be read without the engine.
    pub(super) fn is_frozen(&self, m: Ref<'_, MetavarContext>) -> bool {
        matches!(self.owned.get(&m.addr()), Some((_, ContextStorage::Frozen)))
    }

    /// Whether `m` is a frozen or linter snapshot context whose own assignment maps are authoritative
    /// instead of the engine's live assignment table (excludes live `Tactic` contexts during tactic elaboration).
    pub(super) fn is_frozen_or_linter(&self, m: Ref<'_, MetavarContext>) -> bool {
        matches!(self.owned.get(&m.addr()), Some((_, ContextStorage::Frozen | ContextStorage::Linter)))
    }

    /// Take the instantiation memo cached for frozen/linter context `m`, if so.
    pub(super) fn take_inst_cache(&mut self, m: Ref<'_, MetavarContext>) -> Option<super::terms::Instantiated> {
        if !self.is_frozen_or_linter(m) {
            return None;
        }
        let addr = m.addr();
        if let Some(cache) = self.inst_caches.remove(&addr) {
            self.inst_entries = self.inst_entries.saturating_sub(cache.len());
            Some(cache)
        } else {
            Some(super::terms::Instantiated::default())
        }
    }

    /// Return the instantiation memo for frozen context `m`, enforcing a deterministic entry cap.
    pub(super) fn put_inst_cache(&mut self, m: Ref<'_, MetavarContext>, cache: super::terms::Instantiated) {
        const MAX_FROZEN_INST_ENTRIES: usize = 8_192;
        if !self.is_frozen_or_linter(m) {
            return;
        }
        let addr = m.addr();
        let n = cache.len();
        if n == 0 || n > MAX_FROZEN_INST_ENTRIES {
            return;
        }
        if self.inst_entries + n > MAX_FROZEN_INST_ENTRIES {
            self.inst_caches.clear();
            self.inst_entries = 0;
        }
        self.inst_entries += n;
        self.inst_caches.insert(addr, cache);
    }

    /// Release the module's indexed contexts.
    pub(super) fn clear(&mut self) {
        self.owned.clear();
        self.live_after_sweep = 0;
        self.inst_caches.clear();
        self.inst_entries = 0;
    }

    fn insert(&mut self, m: Ref<'_, MetavarContext>, storage: ContextStorage) {
        // Readers, including deferred linters, can hold a context after its command returns. Release
        // contexts only this set holds once the set doubles (a persistent context is not exclusive).
        if self.owned.len() >= self.live_after_sweep.saturating_mul(2).max(64) {
            self.owned.retain(|_, (o, _)| !o.is_exclusive());
            self.live_after_sweep = self.owned.len();
            let owned = &self.owned;
            self.inst_caches.retain(|k, _| owned.contains_key(k));
            self.inst_entries = self.inst_caches.values().map(|c| c.len()).sum();
        }
        match self.owned.get_mut(&m.addr()) {
            Some(entry) => {
                if !matches!(storage, ContextStorage::Frozen) {
                    if let Some(old) = self.inst_caches.remove(&m.addr()) {
                        self.inst_entries = self.inst_entries.saturating_sub(old.len());
                    }
                }
                entry.1 = storage;
            }
            None => { self.owned.insert(m.addr(), (m.to_owned(), storage)); }
        }
    }

    pub(super) fn forget_tactics(&mut self) {
        self.owned.retain(|_, (_, storage)| matches!(storage, ContextStorage::Frozen));
        self.inst_caches.clear();
        self.inst_entries = 0;
    }
}

/// The Lean trees `ts`, as an array.
pub(super) fn tree_array(ts: &[LeanTree]) -> Obj<lean_rt::view::Array<lean_rt::views::InfoTree>> {
    Obj::array_of(ts.iter().map(|t| t.0.clone()))
}

/// `o` as a value of type `T`, which its outermost object is checked to be.
fn typed<T: lean_rt::verified::Shape>(o: Obj) -> R<Obj<T>> {
    o.borrow().downcast::<T>().map(|t| t.to_owned()).map_err(lean_rt::interp::Trap)
}

/// `f` on the running conversion.
fn with_conv<C: Core, T>(rt: &mut Rt<H<C>>, f: impl FnOnce(&mut Conv, &mut Rt<H<C>>) -> R<T>) -> R<T> {
    let mut c = rt.host.info_conv.take().expect("an info tree conversion running");
    let r = f(&mut c, rt);
    rt.host.info_conv = Some(c);
    r
}

fn empty_mctx_obj<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<MetavarContext>> {
    if let Some(m) = &rt.host.info_empty_mctx {
        return Ok(m.clone());
    }
    let m = lean_rt::calls::info_empty_mctx(rt, Obj::scalar(0))?;
    m.mark_persistent();
    rt.host.info_empty_mctx = Some(m.clone());
    Ok(m)
}

fn file_map_obj<C: Core>(rt: &mut Rt<H<C>>) -> R<Obj<lean::FileMap>> {
    if let Some(f) = &rt.host.diagnostic_file {
        return Ok(f.borrow().snd().to_owned());
    }
    let f = super::messages::initial_file(rt)?;
    let fm = f.borrow().snd().to_owned();
    rt.host.diagnostic_file = Some(f);
    Ok(fm)
}

fn name_of_parts(parts: &[&str]) -> Obj<lean::Name> {
    let mut n = Obj::<lean::Name>::anonymous_impl();
    for &part in parts {
        n = lean_rt::name::mk_str(n, part);
    }
    n
}

fn body_info_name_obj<C: Core>(rt: &mut Rt<H<C>>) -> Obj<lean::Name> {
    if let Some(n) = &rt.host.info_body_name {
        return n.clone();
    }
    let n = name_of_parts(&["Lean", "Elab", "Term", "BodyInfo"]);
    n.mark_persistent();
    rt.host.info_body_name = Some(n.clone());
    n
}

fn is_name_path(mut cur: Ref<'_, lean::Name>, parts: &[&[u8]]) -> bool {
    for &part in parts.iter().rev() {
        match cur.view() {
            lean::NameView::Str(s) if s.str().bytes() == part => cur = s.pre(),
            _ => return false,
        }
    }
    cur.is_scalar()
}

impl Conv {
    fn new([fvar_prefix, mvar_prefix, lmvar_prefix, ngen_prefix]: [Obj<lean::Name>; 4], var_bases: [u64; 3], env: Obj, mctx: Option<Obj<MetavarContext>>, mctx_shell: Option<Shell>, live: bool, declare_mctx: bool, keep_var_names: bool, epoch: usize) -> Self {
        let fvar_only_prefix = Obj::<lean::Name>::of_str("_leap_fvar");
        Self {
            fvar_prefix, mvar_prefix, lmvar_prefix, fvar_only_prefix, var_bases, ngen_prefix, env, mctx, mctx_shell, mctx_lazy: None, live, declare_mctx, keep_var_names, fvar_spines: Default::default(), local_ctxs: Vec::new(),
            exprs: Default::default(), levels: Default::default(), lctxs: Default::default(),
            raw_lctxs: Default::default(), tactic_history: History::default(),
            tactic_contexts: Default::default(), epoch, pending_contexts: Vec::new(), pending_lazy: Vec::new(), last_projection: None,
            tactic_roots: None,
            stxs: Default::default(), elaborators: Default::default(), lean_levels: Default::default(), lean_exprs: Default::default(), lean_mctxs: Default::default(), lean_lctxs: Default::default(),
            mvars: Vec::new(), mvars_seen: Default::default(), lmvars: Vec::new(), lmvars_seen: Default::default(),
            holes: Vec::new(), insts: Default::default(),
        }
    }

    /// The metavariable context of the conversion's trees.
    fn trees_mctx(&self) -> Obj<MetavarContext> {
        self.mctx.clone().expect("a conversion of trees has their metavariable context")
    }

    fn var(prefix: &Obj<lean::Name>, base: u64, i: u32) -> Obj<lean::Name> {
        lean_rt::name::mk_num(prefix.clone(), base + i as u64)
    }

    /// Every version of a local declaration has the same Lean free-variable ID.
    fn fvar<C: Core>(&self, rt: &mut Rt<H<C>>, i: u32) -> Obj<lean::Name> {
        if self.live || self.keep_var_names {
            return handles::fvar_name(&mut rt.host, i);
        }
        Self::var(&self.fvar_prefix, self.var_bases[0], rt.elab().m.st_ref().fvar_root(i))
    }

    /// The conversion's name for metavariable `m`.
    fn mvar<C: Core>(&self, rt: &mut Rt<H<C>>, m: u32) -> Obj<lean::Name> {
        if self.live || self.keep_var_names {
            return handles::mvar_name(&mut rt.host, m);
        }
        Self::var(&self.mvar_prefix, self.var_bases[1], m)
    }

    fn level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<Obj<lean::Level>> {
        if let Some(o) = self.levels.get(&l.0) {
            return Ok(o.clone());
        }
        use super::terms::constructors::{mk_level_max, mk_level_mvar, mk_level_param, mk_level_succ};
        let n = rt.elab().m.st_ref().lv.get(l);
        let o = match n {
            LNode::Zero => Obj::<lean::Level>::zero_impl(),
            LNode::Succ(u) => {
                let u = self.level(rt, u)?;
                mk_level_succ(rt, u)?
            }
            LNode::Max(u, v) | LNode::IMax(u, v) => {
                let (u, v) = (self.level(rt, u)?, self.level(rt, v)?);
                mk_level_max(rt, matches!(n, LNode::IMax(..)), u, v)?
            }
            LNode::Param(p) => {
                let p = syntax::lean_name_owned(&mut rt.host, p);
                mk_level_param(p)
            }
            LNode::MVar(m) => {
                let name = if self.keep_var_names {
                    handles::lmvar_name(&mut rt.host, m)
                } else {
                    Self::var(&self.lmvar_prefix, self.var_bases[2], m)
                };
                mk_level_mvar(name)
            }
        };
        self.levels.insert(l.0, o.clone());
        Ok(o)
    }

    fn levels<C: Core>(&mut self, rt: &mut Rt<H<C>>, us: crate::level::Levels) -> R<Obj<List<lean::Level>>> {
        let slice = rt.elab().m.st_ref().lv.list_get(us);
        if slice.is_empty() {
            return Ok(Obj::list_of(std::iter::empty()));
        }
        let us: smallvec::SmallVec<[Level; 4]> = slice.iter().copied().collect();
        let mut out: smallvec::SmallVec<[Obj<lean::Level>; 4]> = smallvec::SmallVec::with_capacity(us.len());
        for u in us {
            out.push(self.level(rt, u)?);
        }
        Ok(Obj::list_of(out.into_iter()))
    }

    /// `e`, its metavariables instantiated first by the caller, as a Lean term: children first, with an explicit
    /// stack since terms can be very deep.
    fn expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if self.live {
            return Ok(boundary::lean_expr(&mut rt.host, e));
        }
        if let Some(o) = self.exprs.get(&e.0) {
            return Ok(o.clone());
        }
        use super::terms::constructors::{mk_app, mk_binding, mk_const, mk_fvar, mk_let, mk_mvar, mk_sort};
        use super::terms::{mk_bvar, mk_mdata, mk_proj};
        let mut stack: smallvec::SmallVec<[(Expr, bool); 16]> = smallvec::smallvec![(e, false)];
        while let Some((x, ready)) = stack.pop() {
            if self.exprs.contains_key(&x.0) {
                continue;
            }
            let lasting = rt.elab().m.st_ref().ex.is_lasting(x);
            if lasting && let Some(o) = rt.host.info_lasting_exprs.get(&x.0) {
                self.exprs.insert(x.0, o.clone());
                continue;
            }
            let n = rt.elab().m.st_ref().get(x);
            if !ready {
                let leaf = match n {
                    E::BVar(j) => Some(mk_bvar(rt, j as usize)?),
                    E::FVar(i) => Some(mk_fvar(self.fvar(rt, i))),
                    E::MVar(m) => Some(mk_mvar(self.mvar(rt, m))),
                    E::Sort(l) => {
                        let l = self.level(rt, l)?;
                        Some(mk_sort(rt, l)?)
                    }
                    E::Const(c, us) => {
                        let c = syntax::lean_name_owned(&mut rt.host, c);
                        let us = self.levels(rt, us)?;
                        Some(mk_const(rt, c, us)?)
                    }
                    E::Nat(k) => {
                        let l = typed(handles::literal(&mut rt.host, x, n))?;
                        let data = lean_rt::name::mix_hash(3, k) as u32 as u64;
                        Some(Obj::<lean::Expr>::lit_impl(data, l))
                    }
                    E::BigNat(i) => {
                        let k = rt.elab().m.st_ref().ex.bignats[i as usize].iter_u64_digits().next().unwrap_or(0);
                        let l = typed(handles::literal(&mut rt.host, x, n))?;
                        let data = lean_rt::name::mix_hash(3, k) as u32 as u64;
                        Some(Obj::<lean::Expr>::lit_impl(data, l))
                    }
                    E::Str(i) => {
                        let sh = lean_rt::name::string_hash(rt.elab().m.st_ref().ex.strs[i as usize].as_bytes());
                        let l = typed(handles::literal(&mut rt.host, x, n))?;
                        let data = lean_rt::name::mix_hash(3, sh) as u32 as u64;
                        Some(Obj::<lean::Expr>::lit_impl(data, l))
                    }
                    E::App(f, a) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&a.0) { stack.push((a, false)); }
                        if !self.exprs.contains_key(&f.0) { stack.push((f, false)); }
                        None
                    }
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&b.0) { stack.push((b, false)); }
                        if !self.exprs.contains_key(&t.0) { stack.push((t, false)); }
                        None
                    }
                    E::Let(_, t, v, b, _) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&b.0) { stack.push((b, false)); }
                        if !self.exprs.contains_key(&v.0) { stack.push((v, false)); }
                        if !self.exprs.contains_key(&t.0) { stack.push((t, false)); }
                        None
                    }
                    E::Proj(_, _, y) | E::MData(_, y) => {
                        stack.push((x, true));
                        if !self.exprs.contains_key(&y.0) { stack.push((y, false)); }
                        None
                    }
                };
                if let Some(o) = leaf {
                    if lasting {
                        rt.host.info_lasting_exprs.insert(x.0, o.clone());
                    }
                    self.exprs.insert(x.0, o);
                }
                continue;
            }
            let kid = |s: &Self, k: Expr| s.exprs[&k.0].clone();
            let name = |rt: &mut Rt<H<C>>, n| syntax::lean_name_owned(&mut rt.host, n);
            let o = match n {
                E::App(f, a) => mk_app(rt, kid(self, f), kid(self, a))?,
                E::Lam(y, bi, t, b) | E::Pi(y, bi, t, b) => {
                    let (y, bi) = (name(rt, y), handles::bi_byte(bi) as u8);
                    mk_binding(rt, if matches!(n, E::Lam(..)) { 6 } else { 7 }, y, kid(self, t), kid(self, b), bi)?
                }
                E::Let(y, t, v, b, nondep) => {
                    let y = name(rt, y);
                    mk_let(rt, y, kid(self, t), kid(self, v), kid(self, b), nondep)?
                }
                E::MData(kv, y) => {
                    let kv = typed(handles::kvmap(&mut rt.host, kv))?;
                    mk_mdata(rt, kv, kid(self, y))?
                }
                E::Proj(s, j, y) => {
                    let s = name(rt, s);
                    let index = handles::projection_index(&mut rt.host, j);
                    mk_proj(rt, s, typed(index)?, kid(self, y))?
                }
                _ => unreachable!("leaf expr handled on first visit"),
            };
            if lasting {
                rt.host.info_lasting_exprs.insert(x.0, o.clone());
            }
            self.exprs.insert(x.0, o);
        }
        Ok(self.exprs[&e.0].clone())
    }

    /// `e` with its metavariables instantiated, as a Lean term.
    fn term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if let Some(roots) = &mut self.tactic_roots {
            if rt.elab().m.st_ref().ex.has_any_mvar(e) {
                roots.terms.push(e);
            }
            return self.expr(rt, e);
        }
        if !self.declare_mctx {
            return self.expr(rt, e);
        }
        let e = if rt.elab().m.st_ref().ex.has_any_mvar(e) {
            rt.elab().m.instantiate_mvars(e)
        } else {
            e
        };
        self.recorded_term(rt, e)
    }

    /// Keep a recorded expression's metavariables for its tree context to interpret.

    /// Compact `Expr` mentioning the exact set of engine `FVar`s occurring in `e` (for `_leap_fvar`
    /// unreachable assignments read solely by the unused-variables linter).
    fn fvar_spine<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if self.live {
            return self.expr(rt, e);
        }
        if let Some(o) = self.fvar_spines.get(&e.0) {
            return Ok(o.clone());
        }
        let mut fvars: smallvec::SmallVec<[u32; 8]> = smallvec::SmallVec::new();
        {
            let st = rt.elab().m.st_ref();
            let mut stack: smallvec::SmallVec<[Expr; 16]> = smallvec::SmallVec::new();
            let mut seen = rustc_hash::FxHashSet::default();
            if st.has_fvar(e) {
                stack.push(e);
            }
            while let Some(x) = stack.pop() {
                if !st.has_fvar(x) || !seen.insert(x) {
                    continue;
                }
                match st.get(x) {
                    E::FVar(i) => {
                        let root = st.fvar_root(i);
                        if !fvars.contains(&root) {
                            fvars.push(root);
                        }
                    }
                    E::App(f, a) => { stack.push(a); stack.push(f); }
                    E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => { stack.push(b); stack.push(t); }
                    E::Let(_, t, v, b, _) => { stack.push(b); stack.push(v); stack.push(t); }
                    E::Proj(_, _, y) | E::MData(_, y) => { stack.push(y); }
                    _ => {}
                }
            }
        }
        let out = if fvars.is_empty() {
            super::terms::mk_bvar(rt, 0)?
        } else {
            let mut acc = super::terms::constructors::mk_fvar(self.fvar(rt, fvars[0]));
            for &fid in &fvars[1..] {
                let fv = super::terms::constructors::mk_fvar(self.fvar(rt, fid));
                acc = super::terms::constructors::mk_app(rt, acc, fv)?;
            }
            acc
        };
        self.fvar_spines.insert(e.0, out.clone());
        Ok(out)
    }

    fn recorded_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Expr) -> R<Obj<lean::Expr>> {
        if rt.elab().m.st_ref().ex.has_any_mvar(e) {
            for &reference in self.tactic_history.term_references(&rt.elab().m, e) {
                match reference {
                    Reference::Expr(i) if self.mvars_seen.insert(i) => self.mvars.push(i),
                    Reference::Level(i) if self.lmvars_seen.insert(i) => self.lmvars.push(i),
                    _ => {}
                }
            }
        }
        self.expr(rt, e)
    }

    fn opt_term<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Option<Expr>) -> R<Obj<Opt<lean::Expr>>> {
        Ok(match e {
            Some(e) => Obj::some(if !self.declare_mctx { self.term(rt, e)? } else { self.recorded_term(rt, e)? }),
            None => Obj::none(),
        })
    }

    /// The local context `c` as Lean's, built on its predecessor's.
    fn lctx<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<Obj<lean::LocalContext>> {
        if let Some(roots) = &mut self.tactic_roots {
            roots.locals.push(c);
            return self.local_context(rt, c, true);
        }
        self.local_context(rt, c, false)
    }

    fn local_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx, raw: bool) -> R<Obj<lean::LocalContext>> {
        if self.live {
            if self.declare_mctx && !raw {
                self.local_ctxs.push(c);
            }
            return super::state::lean_lctx(rt, c);
        }
        let lookup = if raw { &self.raw_lctxs } else { &self.lctxs };
        if let Some(l) = lookup.get(&c.0) {
            return Ok(l.clone());
        }
        let mut suffix: smallvec::SmallVec<[(Ctx, u32); 16]> = smallvec::SmallVec::new();
        let mut prefix = c;
        while !lookup.contains_key(&prefix.0) {
            let Some((prev, x)) = rt.elab().m.ctx_tail(prefix) else { break };
            suffix.push((prefix, x));
            prefix = prev;
        }
        let mut l = match lookup.get(&prefix.0) {
            Some(l) => l.clone(),
            None => state::lctx_empty_obj(),
        };
        for (ctx, x) in suffix.into_iter().rev() {
            let d = rt.elab().m.fdecl(x).clone();
            let id = self.fvar(rt, x);
            let un = syntax::lean_name_owned(&mut rt.host, d.name);
            let ty = if raw { self.expr(rt, d.ty)? } else { self.term(rt, d.ty)? };
            l = match (d.val, d.kind) {
                (None, crate::meta::LocalKind::AuxDecl(Some(full))) => {
                    let full = syntax::lean_name_owned(&mut rt.host, full);
                    lean_rt::calls::lctx_mk_aux_decl(rt, l, id, un, ty, full)?
                }
                (None, kind) => state::lctx_mk_local_decl(l, id, un, ty, handles::bi_byte(d.bi) as u8, kind.lean_index() as u8),
                (Some(v), kind) => {
                    let v = if raw { self.expr(rt, v)? } else { self.term(rt, v)? };
                    state::lctx_mk_let_decl(l, id, un, ty, v, d.nondep, kind.lean_index() as u8)
                }
            };
            let cache = if raw { &mut self.raw_lctxs } else { &mut self.lctxs };
            cache.insert(ctx.0, l.clone());
        }
        Ok(l)
    }

    /// Native syntax as Lean's, a subtree converted once.
    fn syntax<C: Core>(&mut self, rt: &mut Rt<H<C>>, s: &Syntax) -> Obj<lean::Syntax> {
        use crate::syntax::Node;
        let key = (std::rc::Rc::as_ptr(&s.0) as usize, s.1);
        if let Some(o) = self.stxs.get(&key) {
            return o.clone();
        }
        let o = match &*s.0 {
            Node::Missing => Obj::<lean::Syntax>::missing(),
            Node::Node(k, args) => {
                let mut xs: smallvec::SmallVec<[Obj<lean::Syntax>; 8]> = smallvec::SmallVec::with_capacity(args.len());
                for a in args {
                    xs.push(self.syntax(rt, a));
                }
                let info = parser::encode_info(rt.host.source.borrow(), s.1);
                Obj::<lean::Syntax>::node(info, syntax::lean_name_owned(&mut rt.host, *k), Obj::array_of(xs.into_iter()))
            }
            Node::Atom(v) => {
                let info = parser::encode_info(rt.host.source.borrow(), s.1);
                Obj::<lean::Syntax>::atom(info, Obj::string_of(v))
            }
            Node::Ident(n, pre) => {
                let (a, b) = match s.1 {
                    crate::syntax::Info::Orig { pos, end, .. } => (pos, end),
                    _ => (0, 0),
                };
                let info = parser::encode_info(rt.host.source.borrow(), s.1);
                let sub = parser::substring(rt.host.source.borrow(), a, b);
                let val = syntax::lean_name_owned(&mut rt.host, *n);
                Obj::<lean::Syntax>::ident(info, sub, val, parser::encode_preresolved(&mut rt.host, pre))
            }
        };
        self.stxs.insert(key, o.clone());
        o
    }

    fn elaborator<C: Core>(&mut self, rt: &mut Rt<H<C>>, e: Elaborator) -> R<Obj<lean::Name>> {
        let (cat, kind) = match e {
            Elaborator::Anonymous => return Ok(Obj::<lean::Name>::anonymous_impl()),
            Elaborator::Decl(n) => return Ok(syntax::lean_name_owned(&mut rt.host, n)),
            Elaborator::TermKind(k) => (0u8, k),
            Elaborator::CommandKind(k) => (1, k),
            Elaborator::TacticKind(k) => (2, k),
        };
        if let Some(o) = self.elaborators.get(&(cat, kind.0)) {
            return Ok(o.clone());
        }
        if let Some(key) = env::elaborator_exts_key(rt, self.env.borrow())? {
            if rt.host.info_elaborators_key.as_ref() != Some(&key) {
                rt.host.info_elaborators.clear();
                rt.host.info_elaborators_key = Some(key);
            }
            if let Some(o) = rt.host.info_elaborators.get(&(cat, kind.0)) {
                let o = o.clone();
                self.elaborators.insert((cat, kind.0), o.clone());
                return Ok(o);
            }
            let k = syntax::lean_name_owned(&mut rt.host, kind);
            let category = Obj::<lean_rt::view::Nat>::small(cat as usize);
            let o = lean_rt::calls::elaborator_of(rt, self.env.clone(), category.borrow(), k.borrow())?;
            o.mark_persistent();
            rt.host.info_elaborators.insert((cat, kind.0), o.clone());
            self.elaborators.insert((cat, kind.0), o.clone());
            return Ok(o);
        }
        let k = syntax::lean_name_owned(&mut rt.host, kind);
        let category = Obj::<lean_rt::view::Nat>::small(cat as usize);
        let o = lean_rt::calls::elaborator_of(rt, self.env.clone(), category.borrow(), k.borrow())?;
        o.mark_persistent();
        self.elaborators.insert((cat, kind.0), o.clone());
        Ok(o)
    }

    fn info<C: Core>(&mut self, rt: &mut Rt<H<C>>, i: &Info, roots: TacticRoots) -> R<Obj<lean::Info>> {
        use lean_rt::calls::{async_body_info, coe_expansion_info, unused_simp_args_info};
        let name = |rt: &mut Rt<H<C>>, n: crate::name::Name| syntax::lean_name_owned(&mut rt.host, n);
        let out = match i {
            Info::Term { elaborator, stx, lctx, expected, expr, is_binder, displayable } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                let expr = self.term(rt, *expr)?;
                Obj::<lean::Info>::of_term_info(Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(el, stx), lctx, expected, expr, *is_binder, *displayable,
                ))
            }
            Info::PartialTerm { elaborator, stx, lctx, expected } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                Obj::<lean::Info>::of_partial_term_info(Obj::<lean::PartialTermInfo>::new(
                    Obj::<lean::ElabInfo>::new(el, stx), lctx, expected,
                ))
            }
            Info::Command { elaborator, stx } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                Obj::<lean::Info>::of_command_info(Obj::<lean::ElabInfo>::new(el, stx))
            }
            Info::Tactic { elaborator, stx, before, after } => {
                let el = self.elaborator(rt, *elaborator)?;
                let stx = self.syntax(rt, stx);
                let goals = |s: &Self, rt: &mut Rt<H<C>>, gs: &[u32]| -> Obj<List<lean::MVarId>> {
                    let mut out: smallvec::SmallVec<[Obj<lean::MVarId>; 4]> = smallvec::SmallVec::with_capacity(gs.len());
                    for &m in gs {
                        out.push(s.mvar(rt, m));
                    }
                    Obj::list_of(out.into_iter())
                };
                let goals_before = goals(self, rt, &before.goals);
                let goals_after = goals(self, rt, &after.goals);
                let mctx_before = self.tactic_context(rt, before, &[], TacticRoots::default())?;
                let mctx_after = self.tactic_context(rt, after, &before.goals, roots)?;
                Obj::<lean::Info>::of_tactic_info(Obj::<lean::TacticInfo>::new(
                    Obj::<lean::ElabInfo>::new(el, stx), mctx_before, goals_before, mctx_after, goals_after,
                ))
            }
            Info::MacroExpansion { lctx, stx, output } => {
                let lctx = self.lctx(rt, *lctx)?;
                let (stx, output) = (self.syntax(rt, stx), self.syntax(rt, output));
                Obj::<lean::Info>::of_macro_expansion_info(Obj::<lean::MacroExpansionInfo>::new(lctx, stx, output))
            }
            Info::FieldCompletion { stx, name: n, lctx, structure } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                let lctx = self.lctx(rt, *lctx)?;
                let structure = name(rt, *structure);
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::field_id(stx, Obj::some(n), lctx, structure))
            }
            Info::DotTermCompletion { stx, lctx, expr, expected } => {
                let stx = self.syntax(rt, stx);
                let lctx = self.lctx(rt, *lctx)?;
                let expr = self.term(rt, *expr)?;
                let expected = self.opt_term(rt, *expected)?;
                let ti = Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(Obj::<lean::Name>::anonymous_impl(), stx),
                    lctx, expected.clone(), expr, false, false,
                );
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::dot(ti, expected))
            }
            Info::DotCompletion { stx, name: n, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::dot_id(stx, n, lctx, expected))
            }
            Info::IdCompletion { stx, id, dangling, lctx, expected } => {
                let stx = self.syntax(rt, stx);
                let id = name(rt, *id);
                let lctx = self.lctx(rt, *lctx)?;
                let expected = self.opt_term(rt, *expected)?;
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::id_(stx, id, *dangling, lctx, expected))
            }
            Info::EndSectionCompletion { stx, id, dangling, scopes } => {
                let stx = self.syntax(rt, stx);
                let id = id.map_or_else(Obj::none, |n| Obj::some(name(rt, n)));
                let scopes = Obj::list_of(scopes.iter().map(|s| Obj::string_of(s)).collect::<Vec<_>>().into_iter());
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::end_section(stx, id, *dangling, scopes))
            }
            Info::ErrorNameCompletion { stx, partial } => {
                let stx = self.syntax(rt, stx);
                let partial = self.syntax(rt, partial);
                Obj::<lean::Info>::of_completion_info(Obj::<lean::CompletionInfo>::error_name(stx, partial))
            }
            Info::ErrorName { stx, name: n } => {
                let stx = self.syntax(rt, stx);
                let n = name(rt, *n);
                Obj::<lean::Info>::of_error_name_info(Obj::<lean::ErrorNameInfo>::new(stx, n))
            }
            Info::Field { proj, field, lctx, val, stx } => {
                let (proj, field) = (name(rt, *proj), name(rt, *field));
                let lctx = self.lctx(rt, *lctx)?;
                let val = self.term(rt, *val)?;
                let stx = self.syntax(rt, stx);
                Obj::<lean::Info>::of_field_info(Obj::<lean::FieldInfo>::new(proj, field, lctx, val, stx))
            }
            Info::FieldRedecl { stx } => {
                let stx = self.syntax(rt, stx);
                Obj::<lean::Info>::of_field_redecl_info(stx)
            }
            Info::FVarAlias { user_name, id, base } => {
                let un = name(rt, *user_name);
                let (id, base) = (self.fvar(rt, *id), self.fvar(rt, *base));
                Obj::<lean::Info>::of_f_var_alias_info(Obj::<lean::FVarAliasInfo>::new(un, id, base))
            }
            Info::Body { stx, value } => {
                let stx = self.syntax(rt, stx);
                let value = self.opt_term(rt, *value)?;
                let dyn_val = Obj::pair(body_info_name_obj(rt), value.erase());
                Obj::<lean::Info>::of_custom_info(Obj::<lean::CustomInfo>::new(stx, dyn_val.erase()))
            }
            Info::AsyncBody { stx } => {
                let stx = self.syntax(rt, stx);
                async_body_info(rt, stx)?
            }
            Info::CoeExpansion { stx, declarations } => {
                let stx = self.syntax(rt, stx);
                let names: Vec<_> = declarations.iter().map(|&n| name(rt, n)).collect();
                coe_expansion_info(rt, stx, Obj::array_of(names.into_iter()))?
            }
            Info::UnusedSimpArgs { stx, mask } => {
                let stx = self.syntax(rt, stx);
                let mask = Obj::array_of(mask.iter().map(|&b| Obj::scalar(b as usize)).collect::<Vec<_>>().into_iter());
                unused_simp_args_info(rt, stx, mask)?
            }
        };
        Ok(out)
    }

    fn context<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: &Context) -> R<Obj<lean::PartialContextInfo>> {
        let out = match c {
            Context::Command => {
                let opts = super::options::caller(rt)?;
                let ns = rt.elab().scope.ns;
                let ns = syntax::lean_name_owned(&mut rt.host, ns);
                let opens = super::open_decls(&mut rt.host);
                let file_map = file_map_obj(rt)?;
                let ngen = Obj::<lean::NameGenerator>::new(self.ngen_prefix.clone(), Obj::small(1));
                Obj::<lean::PartialContextInfo>::command_ctx(Obj::<lean::CommandContextInfo>::new(
                    self.env.clone(), Obj::none(), file_map, self.trees_mctx(), opts, ns, opens, ngen,
                ))
            }
            Context::SavedCommand(context) => {
                let file_map = file_map_obj(rt)?;
                let ngen = Obj::<lean::NameGenerator>::new(self.ngen_prefix.clone(), Obj::small(1));
                Obj::<lean::PartialContextInfo>::command_ctx(Obj::<lean::CommandContextInfo>::new(
                    context.env.clone(), Obj::none(), file_map, self.trees_mctx(),
                    context.options.clone(), context.namespace.clone(), context.opens.clone(), ngen,
                ))
            }
            Context::ParentDecl(n) => {
                let n = syntax::lean_name_owned(&mut rt.host, *n);
                Obj::<lean::PartialContextInfo>::parent_decl_ctx(n)
            }
            Context::AutoImplicit(xs) => {
                let mut v = Vec::with_capacity(xs.len());
                for &x in xs {
                    v.push(self.term(rt, x)?);
                }
                Obj::<lean::PartialContextInfo>::auto_implicit_ctx(Obj::array_of(v.into_iter()))
            }
        };
        Ok(out)
    }

    /// A free variable or metavariable ID of Lean code's trees: the conversion's name for an engine variable, Lean's
    /// own ones as they are.
    fn lean_var_id<C: Core>(&mut self, rt: &mut Rt<H<C>>, n: Ref<'_, lean::Name>, mvar: bool) -> Obj<lean::Name> {
        let hs = &rt.host.hs;
        let known = if mvar { hs.mvar_bindings().get(&NameRef(n)) } else { hs.fvar_of.get(&NameRef(n)) };
        match known {
            Some(&i) if mvar => {
                if self.declare_mctx && self.mvars_seen.insert(i) { self.mvars.push(i); }
                self.mvar(rt, i)
            }
            Some(&i) => self.fvar(rt, i),
            None => n.to_owned(),
        }
    }

    /// The local instances of context `c` (`LocalInstances`), their variables the conversion's.
    fn insts<C: Core>(&mut self, rt: &mut Rt<H<C>>, c: Ctx) -> R<Obj<Array<lean::LocalInstance>>> {
        if let Some(o) = self.insts.get(&c.0) {
            return Ok(o.clone());
        }
        let mut v = Vec::new();
        for x in rt.elab().m.ctx_insts(c) {
            let d = rt.elab().m.fdecl(x).clone();
            if !d.inst {
                continue;
            }
            let saved = rt.elab().m.lctx();
            rt.elab().m.set_lctx(c);
            let cls = rt.elab().m.is_class(d.ty);
            rt.elab().m.set_lctx(saved);
            // A local instance's class: `isClass?` answered when the local was declared one.
            let Ok(Some(cls)) = cls else { continue };
            let fv = rt.elab().m.st().fvar(x);
            let fv = self.expr(rt, fv)?;
            v.push(Obj::<lean::LocalInstance>::new(syntax::lean_name_owned(&mut rt.host, cls), fv));
        }
        let a = Obj::array_of(v.into_iter().rev());
        self.insts.insert(c.0, a.clone());
        Ok(a)
    }

    fn tactic_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, point: &TacticState, extra_goals: &[u32], roots: TacticRoots) -> R<Obj<MetavarContext>> {
        if self.live && self.declare_mctx {
            let i = match self.tactic_contexts.get(&point.version) {
                Some(&i) => i,
                None => {
                    let inner = Rc::new(LazyTacticMctxInner {
                        epoch: self.epoch,
                        spec: std::cell::RefCell::new(None),
                        materialized: std::cell::OnceCell::new(),
                    });
                    let ext = Obj::<lean_rt::containers::External<LazyTacticMctx>>::new(LazyTacticMctx {
                        inner: Rc::clone(&inner),
                        lazy_e_assignment: std::cell::OnceCell::new(),
                    });
                    let target = ext.borrow().stand_in().to_owned();
                    let i = self.pending_lazy.len();
                    self.pending_lazy.push((point.version.clone(), TacticRoots::default(), inner, target));
                    self.tactic_contexts.insert(point.version.clone(), i);
                    i
                }
            };
            let (_, pending, _, target) = &mut self.pending_lazy[i];
            pending.terms.extend(point.goals.iter().chain(extra_goals).map(|&g| rt.elab().m.st().mvar(g)));
            pending.terms.extend(roots.terms);
            pending.locals.extend(roots.locals);
            return Ok(target.clone());
        }
        let i = match self.tactic_contexts.get(&point.version) {
            Some(&i) => i,
            None => {
                let empty = empty_mctx_obj(rt)?;
                let shell = Shell::of(empty.borrow().erase());
                let target = shell.object().downcast::<MetavarContext>().expect("MetavarContext shell");
                drop(empty);
                let i = self.pending_contexts.len();
                self.pending_contexts.push((point.version.clone(), TacticRoots::default(), shell, target));
                self.tactic_contexts.insert(point.version.clone(), i);
                i
            }
        };
        let (_, pending, _, target) = &mut self.pending_contexts[i];
        pending.terms.extend(point.goals.iter().chain(extra_goals).map(|&g| rt.elab().m.st().mvar(g)));
        pending.terms.extend(roots.terms);
        pending.locals.extend(roots.locals);
        Ok(target.clone())
    }

    /// Each recorded state shares one projection of everything the converted trees read in
    /// that state. Fill its context before handing the trees to Lean (or commit lazy specs for linters).
    fn finish_tactics<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        for (version, roots, inner, _) in std::mem::take(&mut self.pending_lazy) {
            *inner.spec.borrow_mut() = Some(LazyMctxSpec::Tactic(version, roots));
            rt.host.pending_lazy_mctxs.push(inner);
        }
        let mut pending = std::mem::take(&mut self.pending_contexts);
        pending.sort_by_key(|(version, _, _, _)| version.order());
        for (version, mut roots, shell, target) in pending {
            roots.terms.sort_unstable();
            roots.terms.dedup();
            roots.locals.sort_unstable_by_key(|c| c.0);
            roots.locals.dedup();
            let projection = Rc::new(rt.elab().m.project_tactic_version(&version, &mut self.tactic_history, roots.terms, &roots.locals));
            let built = self.projected_context(rt, projection.clone())?;
            fill_context(shell, built.borrow());
            let storage = if self.live { ContextStorage::Tactic(projection) } else { ContextStorage::Frozen };
            rt.host.frozen_mctxs.insert(target.borrow(), storage);
        }
        Ok(())
    }

    /// Adjacent projections share the unchanged entries of their persistent maps.
    fn projected_context<C: Core>(&mut self, rt: &mut Rt<H<C>>, projection: Rc<Metavariables>) -> R<Obj<MetavarContext>> {
        let last = self.last_projection.take();
        let empty_fvars = im::OrdMap::new();
        let (old_exprs, old_levels, old_fvars, mut m) = match &last {
            Some((old, m)) => (old.exprs.as_slice(), old.levels.as_slice(), &old.fvar_assignments, m.clone()),
            None => {
                (&[][..], &[][..], &empty_fvars, empty_mctx_obj(rt)?)
            }
        };
        m = state::with_depth(rt, m, projection.depth)?;
        for (old, new) in projection_delta(old_exprs, &projection.exprs, |d| d.0) {
            let i = new.or(old).expect("a declaration to update").0;
            let id = self.mvar(rt, i);
            let name = id.borrow();
            let old_decl = old.map(|(_, d, _, _)| d);
            let decl = new.map(|(_, d, _, _)| d);
            if decl != old_decl {
                m = if let Some(d) = decl {
                    let user = syntax::lean_name_owned(&mut rt.host, d.user_name);
                    let lctx = self.local_context(rt, d.lctx, true)?;
                    let insts = self.insts(rt, d.lctx)?;
                    let ty = self.expr(rt, d.ty)?;
                    let kind = match d.kind {
                        crate::meta::MKind::Natural => 0,
                        crate::meta::MKind::Synthetic => 1,
                        crate::meta::MKind::SyntheticOpaque => 2,
                    };
                    let d = state::expr_decl(user, lctx, insts, ty, kind, d.num_scope_args as usize, d.depth, i as usize);
                    state::add_decl_of(m, name, d)
                } else {
                    state::erase_field(m, state::mctx::DECLS, name)
                };
            }
            let value = new.and_then(|d| d.2);
            if value != old.and_then(|d| d.2) {
                let value = value.map(|e| self.expr(rt, e)).transpose()?;
                m = match value { Some(v) => state::assign_expr(m, name, v), None => state::erase_field(m, state::mctx::EASSIGNMENT, name) };
            }
            let delayed = new.and_then(|d| d.3.as_ref());
            if delayed != old.and_then(|d| d.3.as_ref()) {
                let value = if let Some(delayed) = delayed {
                    let fvars = delayed.fvars.iter().map(|&i| {
                        let e = rt.elab().m.st().fvar(i);
                        self.expr(rt, e)
                    }).collect::<R<Vec<_>>>()?;
                    let pending = self.mvar(rt, delayed.pending);
                    Some(Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending))
                } else {
                    None
                };
                m = match value { Some(v) => state::assign_delayed(m, name, v), None => state::erase_field(m, state::mctx::DASSIGNMENT, name) };
            }
        }
        if !(old_fvars.ptr_eq(&projection.fvar_assignments)
            || (old_fvars.is_empty() && projection.fvar_assignments.is_empty()))
        {
            for diff in old_fvars.diff(&projection.fvar_assignments) {
                let (i, value) = match diff {
                    im::ordmap::DiffItem::Add(i, e) | im::ordmap::DiffItem::Update { new: (i, e), .. } => (*i, Some(*e)),
                    im::ordmap::DiffItem::Remove(i, _) => (*i, None),
                };
                let id = Self::var(&self.fvar_only_prefix, 0, i);
                let value = value.map(|e| self.fvar_spine(rt, e)).transpose()?;
                m = match value { Some(v) => state::assign_expr(m, id.borrow(), v), None => state::erase_field(m, state::mctx::EASSIGNMENT, id.borrow()) };
            }
        }
        for (old, new) in projection_delta(old_levels, &projection.levels, |d| d.0) {
            let i = new.or(old).expect("a universe declaration to update").0;
            let id = if self.live {
                handles::lmvar_name(&mut rt.host, i)
            } else {
                Self::var(&self.lmvar_prefix, self.var_bases[2], i)
            };
            let name = id.borrow();
            if new.map(|d| d.1) != old.map(|d| d.1) {
                m = if let Some(&(_, depth, _)) = new {
                    state::add_level_decl(m, name, depth, i as usize)
                } else {
                    state::erase_field(m, state::mctx::LDECLS, name)
                };
            }
            let value = new.and_then(|d| d.2);
            if value != old.and_then(|d| d.2) {
                let value = value.map(|l| if self.live {
                    Ok(handles::level(&mut rt.host, l))
                } else {
                    self.level(rt, l)
                }).transpose()?;
                m = match value { Some(v) => state::assign_level(m, name, v), None => state::erase_field(m, state::mctx::LASSIGNMENT, name) };
            }
        }
        // A name can be shared by several metavariables. Rebuild its table in declaration order when the names change.
        let old_names = old_exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        let new_names = projection.exprs.iter().filter(|d| !d.1.user_name.is_anon()).map(|d| (d.0, d.1.user_name));
        if !old_names.eq(new_names.clone()) {
            let empty = empty_mctx_obj(rt)?;
            m = state::with_user_names(rt, m, empty.borrow())?;
            for (i, name) in new_names {
                let id = self.mvar(rt, i);
                let name = syntax::lean_name_owned(&mut rt.host, name);
                m = state::add_user_name(m, name, id.borrow());
            }
        }
        let next_expr = projection.exprs.last().map_or(0, |d| d.0 as usize + 1);
        let next_level = projection.levels.last().map_or(0, |d| d.0 as usize + 1);
        m = state::with_counters(rt, m, next_expr, next_level)?;
        self.last_projection = Some((projection, m.clone()));
        Ok(m)
    }

    /// The conversion's metavariable context given the declarations of the metavariables its objects mention,
    /// and of those their declarations mention in turn.
    fn declare<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<()> {
        if let Some(lazy) = self.mctx_lazy.take() {
            *lazy.spec.borrow_mut() = Some(LazyMctxSpec::Command(
                std::mem::take(&mut self.mvars),
                std::mem::take(&mut self.lmvars),
                std::mem::take(&mut self.local_ctxs),
            ));
            rt.host.pending_lazy_mctxs.push(lazy);
            return Ok(());
        }
        struct DeclParts {
            un: Obj<lean::Name>,
            lctx: Obj<lean::LocalContext>,
            insts: Obj<Array<lean::LocalInstance>>,
            ty: Obj<lean::Expr>,
            kind: u8,
            num_scope_args: usize,
        }
        // Each declaration's parts first (they can mention more metavariables), then the declarations in the order
        // the metavariables were made (Lean's `MetavarDecl.index`), so that each one's context and type mention only
        // earlier ones.
        let mut decls = Vec::new();
        let mut assigns = Vec::new();
        let mut delays = Vec::new();
        let mut i = 0;
        while i < self.mvars.len() {
            let x = self.mvars[i];
            i += 1;
            let d = rt.elab().m.mdecl(x).clone();
            // Lean's own metavariables keep Lean's declarations, as the meta layer's synchronization leaves them.
            if !d.declared() {
                continue;
            }
            let un = syntax::lean_name_owned(&mut rt.host, d.user_name);
            let lctx = self.lctx(rt, d.lctx)?;
            let insts = self.insts(rt, d.lctx)?;
            let ty = self.term(rt, d.ty)?;
            let kind = match d.kind {
                crate::meta::MKind::Natural => 0,
                crate::meta::MKind::Synthetic => 1,
                crate::meta::MKind::SyntheticOpaque => 2,
            };
            decls.push((x, DeclParts { un, lctx, insts, ty, kind, num_scope_args: d.num_scope_args as usize }));
            // Its assignment, instantiated (`mctxAfter.eAssignment`, where the unused variables linter finds the uses
            // in a tactic's proof); the metavariables it mentions are declared too.
            if let Some(v) = rt.elab().m.assignment(x) {
                let v = rt.elab().m.instantiate_mvars(v);
                let v = self.term(rt, v)?;
                assigns.push((x, v));
            }
            // Its delayed assignment, through which Lean instantiates a recorded term that abstracts a metavariable
            // over locals (the value of a `let rec` whose body elaboration postponed): the pending metavariable is
            // declared too.
            if let Some(d) = rt.elab().m.delayed(x).cloned() {
                let mut fvars = Vec::with_capacity(d.fvars.len());
                for &i in &d.fvars {
                    let e = rt.elab().m.st().fvar(i);
                    fvars.push(self.term(rt, e)?);
                }
                if self.mvars_seen.insert(d.pending) {
                    self.mvars.push(d.pending);
                }
                delays.push((x, fvars, d.pending));
            }
        }
        // Each declaration after the metavariables its type and context mention, as declared (instantiated).
        let declared: rustc_hash::FxHashSet<u32> = decls.iter().map(|(x, _)| *x).collect();
        let mut deps: FxHashMap<u32, Vec<u32>> = FxHashMap::default();
        for &(x, _) in &decls {
            let d = rt.elab().m.mdecl(x).clone();
            let mut terms = vec![d.ty];
            for y in rt.elab().m.ctx_fvars(d.lctx) {
                let fd = rt.elab().m.fdecl(y).clone();
                terms.push(fd.ty);
                terms.extend(fd.val);
            }
            let mut ds = Vec::new();
            for t in terms {
                let t = rt.elab().m.instantiate_mvars(t);
                ds.extend(rt.elab().m.collect_mvars(t).into_iter().filter(|y| *y != x && declared.contains(y)));
            }
            deps.insert(x, ds);
        }
        let mut order = Vec::with_capacity(decls.len());
        let mut done = rustc_hash::FxHashSet::default();
        let mut open = rustc_hash::FxHashSet::default();
        let mut ids: Vec<u32> = decls.iter().map(|(x, _)| *x).collect();
        ids.sort();
        for x in ids {
            let mut stack = vec![(x, false)];
            while let Some((y, ready)) = stack.pop() {
                if done.contains(&y) {
                    continue;
                }
                if ready {
                    done.insert(y);
                    order.push(y);
                    continue;
                }
                if !open.insert(y) {
                    continue;
                }
                stack.push((y, true));
                stack.extend(deps[&y].iter().filter(|z| !done.contains(z)).map(|&z| (z, false)));
            }
        }
        let mut parts_of: FxHashMap<u32, DeclParts> = decls.into_iter().collect();
        let mut m = empty_mctx_obj(rt)?;
        let num_exprs = order.len();
        for (idx, x) in order.into_iter().enumerate() {
            let p = parts_of.remove(&x).expect("a declaration's parts");
            let name = self.mvar(rt, x);
            let un_for_map = (!p.un.borrow().is_scalar()).then(|| p.un.clone());
            let d = state::expr_decl(p.un, p.lctx, p.insts, p.ty, p.kind, p.num_scope_args, 0, idx);
            m = state::add_decl_of(m, name.borrow(), d);
            if let Some(un) = un_for_map {
                m = state::add_user_name(m, un, name.borrow());
            }
        }
        let num_levels = self.lmvars.len();
        for (idx, &l) in self.lmvars.iter().enumerate() {
            let name = if self.live {
                handles::lmvar_name(&mut rt.host, l)
            } else {
                Self::var(&self.lmvar_prefix, self.var_bases[2], l)
            };
            m = state::add_level_decl(m, name.borrow(), 0, idx);
        }
        m = state::with_counters(rt, m, num_exprs, num_levels)?;
        for (x, v) in assigns {
            let name = self.mvar(rt, x);
            m = state::assign_expr(m, name.borrow(), v);
        }
        for (x, fvars, pending) in delays {
            let name = self.mvar(rt, x);
            let pending = self.mvar(rt, pending);
            m = state::assign_delayed(m, name.borrow(), Obj::<lean::DelayedMetavarAssignment>::new(Obj::array_of(fvars.into_iter()), pending));
        }
        // The context every object of the conversion shares, which no one has read yet, takes the declarations; later
        // conversions keep it as it is (`frozen_mctx_in`).
        let shell = self.mctx_shell.take().expect("conversion shell");
        let target = self.trees_mctx();
        fill_context(shell, m.borrow());
        let storage = if self.live { ContextStorage::Linter } else { ContextStorage::Frozen };
        rt.host.frozen_mctxs.insert(target.borrow(), storage);
        Ok(())
    }

    /// A universe level of Lean code's trees, materialized.
    fn lean_level<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Level>) -> R<Obj<lean::Level>> {
        if o.is_scalar() {
            return Ok(o.to_owned());
        }
        if let Some((_, r)) = self.lean_levels.get(&o.addr()) {
            return Ok(r.clone());
        }
        use lean::LevelView as V;
        use super::terms::constructors::{mk_level_max, mk_level_succ};
        let r = if o.is_external() {
            let (k, l) = handles::handle_id(o.erase())?;
            if k != handles::K_LEVEL {
                return Err(Trap(format!("an external object of kind {k} as a level")));
            }
            let l = rt.elab().m.instantiate_level(Level(l));
            self.command_level(rt, l)?
        } else {
            match o.view(rt)? {
                V::Succ(x) => {
                    let u = x.field0(rt)?;
                    let nu = self.lean_level(rt, u)?;
                    if nu.borrow().same(u) { o.to_owned() } else { mk_level_succ(rt, nu)? }
                }
                V::Max(x) => {
                    let (u, v) = (x.field0(rt)?, x.field1(rt)?);
                    let (nu, nv) = (self.lean_level(rt, u)?, self.lean_level(rt, v)?);
                    if nu.borrow().same(u) && nv.borrow().same(v) { o.to_owned() } else { mk_level_max(rt, false, nu, nv)? }
                }
                V::Imax(x) => {
                    let (u, v) = (x.field0(rt)?, x.field1(rt)?);
                    let (nu, nv) = (self.lean_level(rt, u)?, self.lean_level(rt, v)?);
                    if nu.borrow().same(u) && nv.borrow().same(v) { o.to_owned() } else { mk_level_max(rt, true, nu, nv)? }
                }
                V::Mvar(x) => match { let id = x.field0(rt)?; rt.host.hs.lmvar_bindings().get(&NameRef(id)).copied() } {
                    Some(m) => {
                        let l = rt.elab().m.st().lv.mvar(m);
                        let l = rt.elab().m.instantiate_level(l);
                        self.command_level(rt, l)?
                    }
                    None => o.to_owned(),
                },
                V::Zero | V::Param(_) => o.to_owned(),
            }
        };
        self.lean_levels.insert(o.addr(), (o.to_owned(), r.clone()));
        Ok(r)
    }

    fn command_level<C: Core>(&mut self, rt: &mut Rt<H<C>>, l: Level) -> R<Obj<lean::Level>> {
        for &reference in self.tactic_history.level_references(&rt.elab().m, l) {
            if let Reference::Level(i) = reference
                && self.lmvars_seen.insert(i) {
                self.lmvars.push(i);
            }
        }
        self.level(rt, l)
    }

    /// A term of Lean code's trees, materialized: an engine term instantiated as the native trees' are, Lean's own
    /// terms rebuilt around the engine terms and variables they contain.
    fn lean_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>, o: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
        if o.is_scalar() {
            return Ok(o.to_owned());
        }
        if let Some((_, r)) = self.lean_exprs.get(&o.addr()) {
            return Ok(r.clone());
        }
        use lean::ExprView as V;
        use super::terms::constructors::{mk_app, mk_binding, mk_const, mk_fvar, mk_let, mk_sort};
        use super::terms::{mk_mdata, mk_proj};
        let r = if o.is_external() {
            // A lazy value root: the store term of its value.
            let e = match super::lazy_value::term(&mut rt.host, o.erase()) {
                Some(e) => e,
                None => {
                    let (k, e) = handles::handle_id(o.erase())?;
                    if k != handles::K_EXPR {
                        return Err(Trap(format!("an external object of kind {k} as a term")));
                    }
                    Expr(e)
                }
            };
            self.term(rt, e)?
        } else {
            match o.view(rt)? {
                V::Fvar(x) => {
                    let id = x.fvar_id(rt)?;
                    let new_id = self.lean_var_id(rt, id, false);
                    if new_id.borrow().same(id) { o.to_owned() } else { mk_fvar(new_id) }
                }
                V::Mvar(x) => match { let id = x.mvar_id(rt)?; rt.host.hs.mvar_bindings().get(&NameRef(id)).copied() } {
                    Some(m) => {
                        let e = rt.elab().m.st().mvar(m);
                        self.term(rt, e)?
                    }
                    None => o.to_owned(),
                },
                V::Sort(x) => {
                    let u = x.u(rt)?;
                    let l = self.lean_level(rt, u)?;
                    if l.borrow().same(u) { o.to_owned() } else { mk_sort(rt, l)? }
                }
                V::Const(x) => {
                    let (c, us) = (x.decl_name(rt)?, x.us(rt)?);
                    if us.is_scalar() {
                        o.to_owned()
                    } else {
                        let mut changed = false;
                        let mut out = smallvec::SmallVec::<[Obj<lean::Level>; 4]>::new();
                        for u in us.iter() {
                            let nu = self.lean_level(rt, u)?;
                            if !nu.borrow().same(u) { changed = true; }
                            out.push(nu);
                        }
                        if !changed { o.to_owned() } else { mk_const(rt, c.to_owned(), Obj::list_of(out.into_iter()))? }
                    }
                }
                V::App(x) => {
                    let (f, a) = (x.fn_(rt)?, x.arg(rt)?);
                    let (nf, na) = (self.lean_expr(rt, f)?, self.lean_expr(rt, a)?);
                    if nf.borrow().same(f) && na.borrow().same(a) { o.to_owned() } else { mk_app(rt, nf, na)? }
                }
                V::Lam(x) => {
                    let (y, t, b, bi) = (x.binder_name(rt)?, x.binder_type(rt)?, x.body(rt)?, x.binder_info(rt)?);
                    let (nt, nb) = (self.lean_expr(rt, t)?, self.lean_expr(rt, b)?);
                    if nt.borrow().same(t) && nb.borrow().same(b) { o.to_owned() } else { mk_binding(rt, 6, y.to_owned(), nt, nb, bi)? }
                }
                V::ForallE(x) => {
                    let (y, t, b, bi) = (x.binder_name(rt)?, x.binder_type(rt)?, x.body(rt)?, x.binder_info(rt)?);
                    let (nt, nb) = (self.lean_expr(rt, t)?, self.lean_expr(rt, b)?);
                    if nt.borrow().same(t) && nb.borrow().same(b) { o.to_owned() } else { mk_binding(rt, 7, y.to_owned(), nt, nb, bi)? }
                }
                V::LetE(x) => {
                    let (y, t, v, b, nondep) = (x.decl_name(rt)?, x.type_(rt)?, x.value(rt)?, x.body(rt)?, x.nondep(rt)?);
                    let (nt, nv, nb) = (self.lean_expr(rt, t)?, self.lean_expr(rt, v)?, self.lean_expr(rt, b)?);
                    if nt.borrow().same(t) && nv.borrow().same(v) && nb.borrow().same(b) {
                        o.to_owned()
                    } else {
                        mk_let(rt, y.to_owned(), nt, nv, nb, nondep)?
                    }
                }
                V::Mdata(x) => {
                    let (kv, y) = (x.data(rt)?, x.expr(rt)?);
                    let ny = self.lean_expr(rt, y)?;
                    if ny.borrow().same(y) { o.to_owned() } else { mk_mdata(rt, kv.to_owned(), ny)? }
                }
                V::Proj(x) => {
                    let (s, i, y) = (x.type_name(rt)?, x.idx(rt)?, x.struct_(rt)?);
                    let ny = self.lean_expr(rt, y)?;
                    if ny.borrow().same(y) { o.to_owned() } else { mk_proj(rt, s.to_owned(), i.to_owned(), ny)? }
                }
                V::Bvar(_) | V::Lit(_) => o.to_owned(),
            }
        };
        self.lean_exprs.insert(o.addr(), (o.to_owned(), r.clone()));
        Ok(r)
    }
}

/// Represent a rejected declaration's preliminary terms as Lean objects that outlive their metavariable context.
pub(super) fn preliminary_terms<C: Core>(rt: &mut Rt<H<C>>, ty: Expr, value: Option<Expr>) -> R<(env::State, Option<env::State>)> {
    let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::anonymous_impl()), [0; 3], Obj::scalar(0), None, None, false, false, true, 0);
    let ty = env::State::from(conv.expr(rt, ty)?.erase());
    let value = value.map(|e| conv.expr(rt, e).map(|e| env::State::from(e.erase()))).transpose()?;
    Ok((ty, value))
}

/// Lean code's term `o` as a frozen info tree holds it, through a conversion that is not live ([`Conv::lean_expr`]).
#[cfg(test)]
pub(super) fn frozen_term<C: Core>(rt: &mut Rt<H<C>>, o: Obj<lean::Expr>) -> R<Obj<lean::Expr>> {
    let mut conv = Conv::new(std::array::from_fn(|_| Obj::<lean::Name>::anonymous_impl()), [0; 3], Obj::scalar(0), None, None, false, false, true, 0);
    conv.lean_expr(rt, o.borrow())
}

/// The native holes of Lean's info tree `t`, whose metavariable names are those under the name at address `prefix`
/// (`Conv::var`).
fn lean_holes(t: Ref<'_, lean_rt::views::InfoTree>, prefix: usize, base: u64, out: &mut Vec<u32>) {
    use lean_rt::views::{InfoTreeView, NameView, PersistentArrayNode, PersistentArrayNodeView};
    fn children(n: Ref<'_, PersistentArrayNode<lean_rt::views::InfoTree>>, prefix: usize, base: u64, out: &mut Vec<u32>) {
        match n.view() {
            PersistentArrayNodeView::Node(n) => for c in n.cs().iter() { children(c, prefix, base, out) },
            PersistentArrayNodeView::Leaf(l) => for t in l.vs().iter() { lean_holes(t, prefix, base, out) },
        }
    }
    match t.view() {
        InfoTreeView::Context(c) => lean_holes(c.t(), prefix, base, out),
        InfoTreeView::Node(n) => {
            let cs = n.children();
            children(cs.root(), prefix, base, out);
            for t in cs.tail().iter() {
                lean_holes(t, prefix, base, out);
            }
        }
        InfoTreeView::Hole(h) => {
            if let NameView::Num(n) = h.mvar_id().view()
                && n.pre().addr() == prefix
                && let Some(index) = n.i().to_machine::<u64>().and_then(|n| n.checked_sub(base)).and_then(|i| u32::try_from(i).ok())
            {
                out.push(index);
            }
        }
    }
}

/// The changed entries of two projections sorted by declaration index.
fn projection_delta<'a, T: PartialEq>(
    mut old: &'a [T], mut new: &'a [T], id: impl Fn(&T) -> u32,
) -> impl Iterator<Item = (Option<&'a T>, Option<&'a T>)> {
    use std::cmp::Ordering;
    std::iter::from_fn(move || loop {
        match (old.split_first(), new.split_first()) {
            (Some((a, xs)), Some((b, ys))) => match id(a).cmp(&id(b)) {
                Ordering::Less => { old = xs; return Some((Some(a), None)); }
                Ordering::Greater => { new = ys; return Some((None, Some(b))); }
                Ordering::Equal => {
                    (old, new) = (xs, ys);
                    if a != b { return Some((Some(a), Some(b))); }
                }
            },
            (Some((a, xs)), None) => { old = xs; return Some((Some(a), None)); }
            (None, Some((b, ys))) => { new = ys; return Some((None, Some(b))); }
            (None, None) => return None,
        }
    })
}

/// Install completed fields in a context whose readers have yet to receive it.
fn fill_context(mut target: Shell, source: Ref<'_, MetavarContext>) {
    for (k, field) in source.erase().children().enumerate() {
        target.set(k, field.to_owned());
    }
    drop(target.finish());
}

/// The Lean tree of `t`.
fn tree<C: Core>(rt: &mut Rt<H<C>>, t: &Tree) -> R<Obj<lean::InfoTree>> {
    match t {
        Tree::Context(c, t) => {
            let outer = if matches!(c, Context::Command | Context::SavedCommand(_)) {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.take()))?
            } else { None };
            let c = with_conv(rt, |cv, rt| cv.context(rt, c))?;
            let t = tree(rt, t)?;
            if outer.is_some() {
                with_conv(rt, |cv, _| { cv.tactic_roots = outer; Ok(()) })?;
            }
            Ok(Obj::<lean::InfoTree>::context(c, t))
        }
        Tree::Node(i, cs) => {
            let tactic = matches!(i, Info::Tactic { .. });
            let mut info = if tactic { None } else {
                Some(with_conv(rt, |cv, rt| cv.info(rt, i, TacticRoots::default()))?)
            };
            let outer = if tactic {
                with_conv(rt, |cv, _| Ok(cv.tactic_roots.replace(TacticRoots::default())))?
            } else { None };
            let mut v = Vec::with_capacity(cs.len());
            for c in cs {
                v.push(tree(rt, c)?);
            }
            if tactic {
                info = Some(with_conv(rt, |cv, rt| {
                    let roots = std::mem::replace(&mut cv.tactic_roots, outer).expect("a tactic's child roots");
                    cv.info(rt, i, roots)
                })?);
            }
            Ok(Obj::<lean::InfoTree>::node(info.expect("converted info node"), state::pa_from_vec(v)))
        }
        Tree::Hole(m) => {
            let m = with_conv(rt, |cv, rt| {
                cv.holes.push(*m);
                Ok(cv.mvar(rt, *m))
            })?;
            Ok(Obj::<lean::InfoTree>::hole(m))
        }
        Tree::Lean(t) => {
            let t = t.0.clone();
            if rt.host.info_conv.as_ref().is_some_and(|c| !c.declare_mctx) {
                return Ok(t);
            }
            let frozen = freeze_info_tree_in(rt, None, t.borrow())?;
            with_conv(rt, |cv, _| {
                lean_holes(frozen.borrow(), cv.mvar_prefix.borrow().addr(), cv.var_bases[1], &mut cv.holes);
                Ok(())
            })?;
            Ok(frozen)
        }
        Tree::Frozen(t) => Ok(t.0.clone()),
    }
}

/// The command context's scoped values, kept until its native info tree is converted.
pub(super) fn snapshot_command_context<C: Core>(rt: &mut Rt<H<C>>) -> R<LeanContext> {
    let module = rt.elab().module;
    let environment = env::environment(rt, module)?;
    let options = super::options::caller(rt)?;
    let namespace = rt.elab().scope.ns;
    let namespace = syntax::lean_name_owned(&mut rt.host, namespace);
    let opens = super::open_decls(&mut rt.host);
    Ok(LeanContext { env: environment.into_obj(), options, namespace, opens })
}

/// The trees `ts` of the current declaration as Lean's, their holes, also those of the trees Lean code recorded,
/// filled in by the trees `holes` assigns. Lean's trees are the objects its elaborator made; making them anew is the
/// boundary's work, which counts no heartbeats, the engine's terms it makes neither.
pub(super) fn convert<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let mark = rt.elab().m.import_work_begin();
    let empty = empty_mctx_obj(rt)?;
    let shell = Shell::of(empty.borrow().erase());
    let mctx = shell.object().downcast::<MetavarContext>().expect("MetavarContext shell");
    drop(empty);
    let r = convert_with(rt, ts, holes, mctx, Some(shell), false, true);
    rt.elab().m.import_work_end(mark);
    r
}

/// Convert the current command's trees for file-build frontend linters whose trees are discarded
/// before the next declaration resets the engine's store: terms and local contexts stay as live
/// handles materialized on demand when a linter inspects them.
pub(super) fn convert_for_linters<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let mark = rt.elab().m.import_work_begin();
    let epoch = rt.host.info_epoch + 1;
    let inner = Rc::new(LazyTacticMctxInner {
        epoch,
        spec: std::cell::RefCell::new(None),
        materialized: std::cell::OnceCell::new(),
    });
    let ext = Obj::<lean_rt::containers::External<LazyTacticMctx>>::new(LazyTacticMctx {
        inner: Rc::clone(&inner),
        lazy_e_assignment: std::cell::OnceCell::new(),
    });
    let mctx = ext.borrow().stand_in().to_owned();
    let r = convert_with_lazy(rt, ts, holes, mctx, None, Some(inner), true, true);
    rt.elab().m.import_work_end(mark);
    r
}

fn convert_with<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment, mctx: Obj<MetavarContext>, mctx_shell: Option<Shell>, live: bool, declare_mctx: bool) -> R<Vec<LeanTree>> {
    convert_with_lazy(rt, ts, holes, mctx, mctx_shell, None, live, declare_mctx)
}

fn convert_with_lazy<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment, mctx: Obj<MetavarContext>, mctx_shell: Option<Shell>, mctx_lazy: Option<Rc<LazyTacticMctxInner>>, live: bool, declare_mctx: bool) -> R<Vec<LeanTree>> {
    rt.host.info_epoch += 1;
    let epoch = rt.host.info_epoch;
    let module = rt.elab().module;
    let env = env::environment(rt, module)?.into_obj();
    // The variables' names are Lean's `_uniq.n`, each kind of each conversion numbered in a range of 2^32 of its own,
    // above the ranges of Lean code's runs (`frame::RUN_NAMES`); Lean code's name generator in the trees' contexts
    // takes a prefix of its own.
    let uniq = Obj::<lean::Name>::of_str("_uniq");
    let base = |kind: u64| (1u64 << 62) | (kind << 60) | ((epoch as u64 & ((1 << 28) - 1)) << 32);
    let ngen = lean_rt::name::mk_num(Obj::<lean::Name>::of_str("_leap_info_uniq"), epoch as u64);
    let mut conv = Box::new(Conv::new([uniq.clone(), uniq.clone(), uniq, ngen], [base(0), base(1), base(2)], env, Some(mctx), mctx_shell, live, declare_mctx, false, epoch));
    conv.mctx_lazy = mctx_lazy;
    // A live conversion continues the declaration's last tactic context and projection history: it names the
    // variables by their handles, so each context shares the unchanged entries of the one before, as Lean's tactic
    // infos share its one context, and the terms' and local contexts' references stay those of the declaration's
    // terms and contexts (the history reindexes the assignment trail when it changed).
    if live {
        conv.last_projection = rt.host.info_projection.take();
        conv.tactic_history = std::mem::take(&mut rt.host.info_history);
    }
    let outer = rt.host.info_conv.replace(conv);
    let r = convert_all(rt, ts, holes).and_then(|ts| {
        with_conv(rt, |c, rt| {
            c.finish_tactics(rt)?;
            if live {
                rt.host.info_projection = c.last_projection.take();
                rt.host.info_history = std::mem::take(&mut c.tactic_history);
            }
            if declare_mctx { c.declare(rt)?; }
            Ok(ts)
        })
    });
    rt.host.info_conv = outer;
    r
}

/// `Lean.Elab.InfoTree.substitute` over a Rust map, sharing unchanged subtrees by pointer identity.
fn substitute_info_tree(t: Ref<'_, lean::InfoTree>, map: &NameMap<Obj<lean::InfoTree>>) -> Obj<lean::InfoTree> {
    use lean::InfoTreeView as V;
    match t.view() {
        V::Context(c) => {
            let sub = substitute_info_tree(c.t(), map);
            if sub.borrow().same(c.t()) { t.to_owned() } else { Obj::<lean::InfoTree>::context(c.i().to_owned(), sub) }
        }
        V::Node(n) => {
            let Ok(cs) = state::pa_map_ref(n.children(), &mut |ch| -> Result<_, std::convert::Infallible> {
                Ok(substitute_info_tree(ch, map))
            });
            if cs.borrow().same(n.children()) { t.to_owned() } else { Obj::<lean::InfoTree>::node(n.i().to_owned(), cs) }
        }
        V::Hole(h) => match map.get(&NameRef(h.mvar_id())) {
            Some(rep) => substitute_info_tree(rep.borrow(), map),
            None => t.to_owned(),
        },
    }
}

fn convert_all<C: Core>(rt: &mut Rt<H<C>>, ts: &[Tree], holes: &InfoAssignment) -> R<Vec<LeanTree>> {
    let mut out = Vec::with_capacity(ts.len());
    for t in ts {
        out.push(tree(rt, t)?);
    }
    // The holes the trees reach, also through the trees filling them: `InfoTree.substitute` looks up no others.
    let mut map: NameMap<Obj<lean::InfoTree>> = NameMap::default();
    let mut filled = rustc_hash::FxHashSet::default();
    if !holes.is_empty() && rt.host.info_conv.as_ref().is_some_and(|c| c.live) {
        for &m in holes.keys() {
            with_conv(rt, |c, _| { c.holes.push(m); Ok(()) })?;
        }
    }
    while let Some(m) = with_conv(rt, |c, _| Ok(c.holes.pop()))? {
        let Some(t) = holes.get(&m) else { continue };
        if !filled.insert(m) { continue; }
        let id = with_conv(rt, |c, rt| Ok(c.mvar(rt, m)))?;
        let val = tree(rt, t)?;
        map.insert(NameKey::from_owned(id), val);
    }
    if !map.is_empty() {
        for t in &mut out {
            *t = substitute_info_tree(t.borrow(), &map);
        }
    }
    Ok(out.into_iter().map(LeanTree).collect())
}

/// Hand the trees the native elaborator recorded for a command Lean code had it elaborate to the command state
/// `s_ref` (`Command.State` in a reference) of that Lean code.
pub(super) fn push_command_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>, ts: &[Tree], holes: &InfoAssignment) -> R<()> {
    let trees = convert(rt, ts, holes)?;
    s_ref.take_with(rt, |_, st| {
        if !st.borrow().info_state().enabled() || trees.is_empty() {
            return Ok((st, ()));
        }
        let mut st = st.into_mut();
        st.update_info_state(|is| {
            let mut is = is.into_mut();
            is.update_trees(|mut pa| {
                for t in trees {
                    pa = state::pa_push(pa, t.0);
                }
                pa
            });
            is.into_obj()
        });
        Ok((st.into_obj(), ()))
    })
}

/// The trees of a Lean `Array InfoTree` (borrowed).
pub(super) fn lean_trees(a: Ref<'_, lean_rt::view::Array<lean_rt::views::InfoTree>>) -> Vec<LeanTree> {
    a.iter().map(|t| LeanTree(t.to_owned())).collect()
}

fn freeze_expr_in<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    if rt.host.info_conv.is_none() {
        return Ok(e.to_owned());
    }
    with_conv(rt, |c, rt| c.lean_expr(rt, e))
}

fn freeze_expr_in_mctx<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, e: Ref<'_, lean::Expr>) -> R<Obj<lean::Expr>> {
    if let Some(m) = mctx
        && (handles::expr_data(rt, e.erase())? >> 41) & 3 != 0
    {
        let inst = if rt.host.frozen_mctxs.is_frozen(m) {
            super::terms::instantiate_frozen_mvars(rt, m, e)?
        } else {
            super::terms::instantiate_mvars_in(rt, m, e)?
        };
        return freeze_expr_in(rt, inst.borrow());
    }
    freeze_expr_in(rt, e)
}

fn freeze_opt_expr_in_mctx<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, e: Ref<'_, Opt<lean::Expr>>) -> R<Obj<Opt<lean::Expr>>> {
    match e.get() {
        Some(inner) => {
            let new_inner = freeze_expr_in_mctx(rt, mctx, inner)?;
            if new_inner.borrow().same(inner) { Ok(e.to_owned()) } else { Ok(Obj::some(new_inner)) }
        }
        None => Ok(e.to_owned()),
    }
}

fn freeze_var_in<const MVAR: bool, C: Core>(rt: &mut Rt<H<C>>, x: Ref<'_, lean::Name>) -> R<Obj<lean::Name>> {
    if rt.host.info_conv.is_none() {
        return Ok(x.to_owned());
    }
    with_conv(rt, |c, rt| Ok(c.lean_var_id(rt, x, MVAR)))
}

/// The context a frozen tree's `m` stands for: a context a conversion made, itself; any other (Lean code's own, or one
/// Lean code made from a frozen context, which can declare and assign more since), the conversion's.
fn frozen_mctx_in<C: Core>(rt: &mut Rt<H<C>>, m: Ref<'_, MetavarContext>) -> R<Obj<MetavarContext>> {
    let m_obj = resolve_mctx(rt, m)?;
    let m = m_obj.borrow();
    let Some(c) = rt.host.info_conv.as_ref() else {
        return Ok(m.to_owned());
    };
    match rt.host.frozen_mctxs.owned.get(&m.addr()) {
        Some((_, ContextStorage::Frozen)) => Ok(m.to_owned()),
        Some((_, ContextStorage::Tactic(_))) if c.live => Ok(m.to_owned()),
        Some((_, ContextStorage::Tactic(projection))) => {
            if let Some((_, frozen)) = c.lean_mctxs.get(&m.addr()) {
                return Ok(frozen.clone());
            }
            let projection = projection.clone();
            with_conv(rt, |cv, rt| {
                let frozen = cv.projected_context(rt, projection)?;
                cv.lean_mctxs.insert(m.addr(), (m.to_owned(), frozen.clone()));
                rt.host.frozen_mctxs.insert(frozen.borrow(), ContextStorage::Frozen);
                Ok(frozen)
            })
        }
        None | Some((_, ContextStorage::Linter)) => Ok(c.trees_mctx()),
    }
}

fn freeze_lctx_in_mctx<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, l: Ref<'_, lean::LocalContext>) -> R<Obj<lean::LocalContext>> {
    let Some(c) = &rt.host.info_conv else {
        return Ok(l.to_owned());
    };
    let key = (mctx.map_or(0, |m| m.addr()), l.addr());
    if let Some((_, _, r)) = c.lean_lctxs.get(&key) {
        return Ok(r.clone());
    }
    let mut raw_elems = Vec::new();
    state::pa_elems(l.decls(), &mut raw_elems);
    let mut all_unchanged = l.aux_decl_to_full_name().is_scalar();
    let mut frozen: Vec<(Obj<lean::FVarId>, Obj<lean::LocalDecl>)> = Vec::with_capacity(raw_elems.len());
    for (pos, entry) in raw_elems.iter().enumerate() {
        let Some(d) = entry.get() else {
            all_unchanged = false;
            continue;
        };
        let idx = frozen.len();
        match d.view() {
            lean::LocalDeclView::Cdecl(v) => {
                let old_id = v.fvar_id();
                let old_ty = v.type_();
                let new_id = freeze_var_in::<false, C>(rt, old_id)?;
                let new_ty = freeze_expr_in_mctx(rt, mctx, old_ty)?;
                let same_idx = v.index_().small() == Some(idx) && pos == idx;
                if same_idx && new_id.borrow().same(old_id) && new_ty.borrow().same(old_ty) {
                    frozen.push((new_id, d.to_owned()));
                } else {
                    all_unchanged = false;
                    let decl = Obj::<lean::LocalDecl>::cdecl(
                        Obj::small(idx), new_id.clone(), v.user_name().to_owned(), new_ty, v.bi(), v.kind(),
                    );
                    frozen.push((new_id, decl));
                }
            }
            lean::LocalDeclView::Ldecl(v) => {
                let old_id = v.fvar_id();
                let old_ty = v.type_();
                let old_val = v.value();
                let new_id = freeze_var_in::<false, C>(rt, old_id)?;
                let new_ty = freeze_expr_in_mctx(rt, mctx, old_ty)?;
                let new_val = freeze_expr_in_mctx(rt, mctx, old_val)?;
                let same_idx = v.index_().small() == Some(idx) && pos == idx;
                if same_idx && new_id.borrow().same(old_id) && new_ty.borrow().same(old_ty) && new_val.borrow().same(old_val) {
                    frozen.push((new_id, d.to_owned()));
                } else {
                    all_unchanged = false;
                    let decl = Obj::<lean::LocalDecl>::ldecl(
                        Obj::small(idx), new_id.clone(), v.user_name().to_owned(), new_ty, new_val, v.nondep(), v.kind(),
                    );
                    frozen.push((new_id, decl));
                }
            }
        }
    }
    let r = if all_unchanged {
        l.to_owned()
    } else {
        let mut out = state::lctx_empty_obj();
        for (id, decl) in frozen {
            out = state::lctx_add_decl(out, id, decl);
        }
        out
    };
    with_conv(rt, |c, _| {
        c.lean_lctxs.insert(key, (mctx.map(|m| m.to_owned()), l.to_owned(), r.clone()));
        Ok(())
    })?;
    Ok(r)
}

fn freeze_term_info_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, i: Ref<'_, lean::TermInfo>) -> R<Obj<lean::TermInfo>> {
    let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
    let new_expected = freeze_opt_expr_in_mctx(rt, mctx, i.expected_type())?;
    let new_expr = freeze_expr_in_mctx(rt, mctx, i.expr())?;
    if new_lctx.borrow().same(i.lctx())
        && new_expected.borrow().same(i.expected_type())
        && new_expr.borrow().same(i.expr())
    {
        return Ok(i.to_owned());
    }
    Ok(Obj::<lean::TermInfo>::new(
        i.to_elab_info().to_owned(), new_lctx, new_expected, new_expr, i.is_binder(), i.is_displayable_term(),
    ))
}

fn freeze_mvar_list<C: Core>(rt: &mut Rt<H<C>>, list: Ref<'_, List<lean::MVarId>>) -> R<Obj<List<lean::MVarId>>> {
    if list.is_scalar() {
        return Ok(list.to_owned());
    }
    let mut changed = false;
    let mut out = smallvec::SmallVec::<[Obj<lean::MVarId>; 4]>::new();
    for m in list.iter() {
        let nm = freeze_var_in::<true, C>(rt, m)?;
        if !nm.borrow().same(m) { changed = true; }
        out.push(nm);
    }
    if !changed { Ok(list.to_owned()) } else { Ok(Obj::list_of(out.into_iter())) }
}

fn freeze_object_in<C: Core>(rt: &mut Rt<H<C>>, a: Ref<'_>) -> R<Obj> {
    if rt.host.info_conv.is_none() {
        return Ok(a.to_owned());
    }
    env::retain_value(rt, a)
}

fn freeze_info_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, info: Ref<'_, lean::Info>) -> R<Obj<lean::Info>> {
    use lean::{CompletionInfoView as CV, InfoView as IV};
    match info.view() {
        IV::OfTermInfo(v) => {
            let ti = v.i();
            let new_ti = freeze_term_info_in(rt, mctx, ti)?;
            if new_ti.borrow().same(ti) { Ok(info.to_owned()) } else { Ok(Obj::<lean::Info>::of_term_info(new_ti)) }
        }
        IV::OfPartialTermInfo(v) => {
            let i = v.i();
            let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
            let new_expected = freeze_opt_expr_in_mctx(rt, mctx, i.expected_type())?;
            if new_lctx.borrow().same(i.lctx()) && new_expected.borrow().same(i.expected_type()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_partial_term_info(Obj::<lean::PartialTermInfo>::new(
                    i.to_elab_info().to_owned(), new_lctx, new_expected,
                )))
            }
        }
        IV::OfTacticInfo(v) => {
            let i = v.i();
            let mb = frozen_mctx_in(rt, i.mctx_before())?;
            let gb = freeze_mvar_list(rt, i.goals_before())?;
            let ma = frozen_mctx_in(rt, i.mctx_after())?;
            let ga = freeze_mvar_list(rt, i.goals_after())?;
            if mb.borrow().same(i.mctx_before()) && gb.borrow().same(i.goals_before())
                && ma.borrow().same(i.mctx_after()) && ga.borrow().same(i.goals_after())
            {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_tactic_info(Obj::<lean::TacticInfo>::new(
                    i.to_elab_info().to_owned(), mb, gb, ma, ga,
                )))
            }
        }
        IV::OfMacroExpansionInfo(v) => {
            let i = v.i();
            let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
            if new_lctx.borrow().same(i.lctx()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_macro_expansion_info(Obj::<lean::MacroExpansionInfo>::new(
                    new_lctx, i.stx().to_owned(), i.output().to_owned(),
                )))
            }
        }
        IV::OfFieldInfo(v) => {
            let i = v.i();
            let new_lctx = freeze_lctx_in_mctx(rt, mctx, i.lctx())?;
            let new_val = freeze_expr_in_mctx(rt, mctx, i.val())?;
            if new_lctx.borrow().same(i.lctx()) && new_val.borrow().same(i.val()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_field_info(Obj::<lean::FieldInfo>::new(
                    i.proj_name().to_owned(), i.field_name().to_owned(), new_lctx, new_val, i.stx().to_owned(),
                )))
            }
        }
        IV::OfCompletionInfo(v) => {
            let c = v.i();
            let new_c = match c.view() {
                CV::Dot(d) => {
                    let ti = freeze_term_info_in(rt, mctx, d.term_info())?;
                    let exp = freeze_opt_expr_in_mctx(rt, mctx, d.expected_type())?;
                    if ti.borrow().same(d.term_info()) && exp.borrow().same(d.expected_type()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::dot(ti, exp)
                }
                CV::Id(d) => {
                    let lctx = freeze_lctx_in_mctx(rt, mctx, d.lctx())?;
                    let exp = freeze_opt_expr_in_mctx(rt, mctx, d.expected_type())?;
                    if lctx.borrow().same(d.lctx()) && exp.borrow().same(d.expected_type()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::id_(d.stx().to_owned(), d.id_().to_owned(), d.dangling_dot(), lctx, exp)
                }
                CV::DotId(d) => {
                    let lctx = freeze_lctx_in_mctx(rt, mctx, d.lctx())?;
                    let exp = freeze_opt_expr_in_mctx(rt, mctx, d.expected_type())?;
                    if lctx.borrow().same(d.lctx()) && exp.borrow().same(d.expected_type()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::dot_id(d.stx().to_owned(), d.id_().to_owned(), lctx, exp)
                }
                CV::FieldId(d) => {
                    let lctx = freeze_lctx_in_mctx(rt, mctx, d.lctx())?;
                    if lctx.borrow().same(d.lctx()) {
                        return Ok(info.to_owned());
                    }
                    Obj::<lean::CompletionInfo>::field_id(d.stx().to_owned(), d.id_().to_owned(), lctx, d.struct_name().to_owned())
                }
                CV::NamespaceId(_) | CV::Option(_) | CV::ErrorName(_) | CV::EndSection(_) | CV::Tactic(_) => {
                    return Ok(info.to_owned());
                }
            };
            Ok(Obj::<lean::Info>::of_completion_info(new_c))
        }
        IV::OfFVarAliasInfo(v) => {
            let i = v.i();
            let id = freeze_var_in::<false, C>(rt, i.id_())?;
            let base = freeze_var_in::<false, C>(rt, i.base_id())?;
            if id.borrow().same(i.id_()) && base.borrow().same(i.base_id()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_f_var_alias_info(Obj::<lean::FVarAliasInfo>::new(
                    i.user_name().to_owned(), id, base,
                )))
            }
        }
        IV::OfCustomInfo(v) => {
            let ci = v.i();
            let dyn_val: Ref<'_, Prod<lean::Name, Any>> = ci.value().downcast().map_err(Trap)?;
            let type_name = dyn_val.fst();
            let new_val = if is_name_path(type_name, &[b"Lean", b"Elab", b"Term", b"BodyInfo"]) {
                let body: Ref<'_, Opt<lean::Expr>> = dyn_val.snd().downcast().map_err(Trap)?;
                let new_body = freeze_opt_expr_in_mctx(rt, mctx, body)?;
                if new_body.borrow().same(body) {
                    return Ok(info.to_owned());
                }
                Obj::pair(type_name.to_owned(), new_body.erase()).erase()
            } else if is_name_path(type_name, &[b"Lean", b"Elab", b"InlayHint"]) {
                let hint: Ref<'_, lean::InlayHint> = dyn_val.snd().downcast().map_err(Trap)?;
                let new_lctx = freeze_lctx_in_mctx(rt, mctx, hint.lctx())?;
                let new_hint = if new_lctx.borrow().same(hint.lctx()) {
                    hint.to_owned()
                } else {
                    Obj::<lean::InlayHint>::new(
                        hint.to_inlay_hint_info().to_owned(), new_lctx, hint.deferred_resolution().to_owned(),
                    )
                };
                let wrapped = Obj::pair(type_name.to_owned(), new_hint.erase()).erase();
                freeze_object_in(rt, wrapped.borrow())?
            } else {
                freeze_object_in(rt, ci.value())?
            };
            if new_val.borrow().same(ci.value()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_custom_info(Obj::<lean::CustomInfo>::new(ci.stx().to_owned(), new_val)))
            }
        }
        IV::OfUserWidgetInfo(v) => {
            let i = v.i();
            let w = i.to_widget_instance();
            let new_props = freeze_object_in(rt, w.props())?;
            if new_props.borrow().same(w.props()) {
                Ok(info.to_owned())
            } else {
                let new_w = Obj::<lean::WidgetInstance>::new(w.id_().to_owned(), w.javascript_hash(), new_props);
                Ok(Obj::<lean::Info>::of_user_widget_info(Obj::<lean::UserWidgetInfo>::new(new_w, i.stx().to_owned())))
            }
        }
        IV::OfDelabTermInfo(v) => {
            let i = v.i();
            let new_ti = freeze_term_info_in(rt, mctx, i.to_term_info())?;
            let new_doc_raw = freeze_object_in(rt, i.mk_doc_string().erase())?;
            let new_doc: Obj<Opt<Any>> = new_doc_raw.borrow().downcast().map(|r| r.to_owned()).map_err(Trap)?;
            if new_ti.borrow().same(i.to_term_info()) && new_doc.borrow().same(i.mk_doc_string()) {
                Ok(info.to_owned())
            } else {
                Ok(Obj::<lean::Info>::of_delab_term_info(Obj::<lean::DelabTermInfo>::new(
                    new_ti, i.location().to_owned(), new_doc, i.explicit(),
                )))
            }
        }
        IV::OfCommandInfo(_) | IV::OfOptionInfo(_) | IV::OfErrorNameInfo(_) | IV::OfFieldRedeclInfo(_)
        | IV::OfChoiceInfo(_) | IV::OfDocInfo(_) | IV::OfDocElabInfo(_) => Ok(info.to_owned()),
    }
}

fn freeze_partial_context_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, c: Ref<'_, lean::PartialContextInfo>) -> R<Obj<lean::PartialContextInfo>> {
    use lean::PartialContextInfoView as V;
    match c.view() {
        V::CommandCtx(cc) => {
            let ci = cc.info();
            let new_m = frozen_mctx_in(rt, ci.mctx())?;
            if new_m.borrow().same(ci.mctx()) {
                Ok(c.to_owned())
            } else {
                let mut ci_mut = ci.to_owned().into_mut();
                ci_mut.set_mctx(new_m);
                Ok(Obj::<lean::PartialContextInfo>::command_ctx(ci_mut.into_obj()))
            }
        }
        V::AutoImplicitCtx(ai) => {
            let xs = ai.auto_implicits();
            if xs.is_empty() {
                return Ok(c.to_owned());
            }
            let mut changed = false;
            let mut out = Vec::with_capacity(xs.len());
            for x in xs.iter() {
                let nx = freeze_expr_in_mctx(rt, mctx, x)?;
                if !nx.borrow().same(x) { changed = true; }
                out.push(nx);
            }
            if !changed { Ok(c.to_owned()) } else { Ok(Obj::<lean::PartialContextInfo>::auto_implicit_ctx(Obj::array_of(out.into_iter()))) }
        }
        V::ParentDeclCtx(_) => Ok(c.to_owned()),
    }
}

/// Pure-Rust `Leap.freezeInfoTreeIn`: materializes engine handles/variables in a Lean-created `InfoTree`
/// with pointer-identity short-circuiting for unchanged subtrees.
fn freeze_info_tree_in<C: Core>(rt: &mut Rt<H<C>>, mctx: Option<Ref<'_, MetavarContext>>, t: Ref<'_, lean::InfoTree>) -> R<Obj<lean::InfoTree>> {
    use lean::{InfoTreeView as TV, PartialContextInfoView as CV};
    match t.view() {
        TV::Context(c) => {
            let pci = c.i();
            let inner = match pci.view() {
                CV::CommandCtx(cc) => Some(cc.info().mctx()),
                _ => mctx,
            };
            let new_pci = freeze_partial_context_in(rt, mctx, pci)?;
            let new_t = freeze_info_tree_in(rt, inner, c.t())?;
            if new_pci.borrow().same(pci) && new_t.borrow().same(c.t()) {
                Ok(t.to_owned())
            } else {
                Ok(Obj::<lean::InfoTree>::context(new_pci, new_t))
            }
        }
        TV::Node(n) => {
            let new_info = freeze_info_in(rt, mctx, n.i())?;
            let new_cs = state::pa_map_ref(n.children(), &mut |ch| freeze_info_tree_in(rt, mctx, ch))?;
            if new_info.borrow().same(n.i()) && new_cs.borrow().same(n.children()) {
                Ok(t.to_owned())
            } else {
                Ok(Obj::<lean::InfoTree>::node(new_info, new_cs))
            }
        }
        TV::Hole(h) => {
            let new_m = freeze_var_in::<true, C>(rt, h.mvar_id())?;
            if new_m.borrow().same(h.mvar_id()) { Ok(t.to_owned()) } else { Ok(Obj::<lean::InfoTree>::hole(new_m)) }
        }
    }
}

lean_rt::prim! {
    /// `Leap.freezeExpr (e : @&)`.
    fn freeze_expr[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeExpr => (e) -> Obj<lean::Expr> {
        freeze_expr_in(rt, e)
    }
}

lean_rt::prim! {
    /// `Leap.instantiateInContext (mctx : @&) (e : @&)`: `e` read in Lean's metavariable context `mctx`, which need
    /// not be a context the engine synchronized (a tree's context, once its declaration's frames ended).
    fn instantiate_in_context[C: Core](rt: H<C>) for lean_rt::overrides::LeapInstantiateInContext => (mctx, e) -> Obj<lean::Expr> {
        let mctx_obj = resolve_mctx(rt, mctx)?;
        let mctx = mctx_obj.borrow();
        if rt.host.frozen_mctxs.is_frozen_or_linter(mctx) { super::terms::instantiate_frozen_mvars(rt, mctx, e) }
        else { super::terms::instantiate_mvars_in(rt, mctx, e) }
    }
}

lean_rt::prim! {
    /// `Leap.freezeFVarId (x : @&)` and `Leap.freezeMVarId (m : @&)`.
    fn freeze_fvar[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeFVarId => (x) -> Obj<lean::Name> {
        freeze_var_in::<false, C>(rt, x)
    }
}

lean_rt::prim! {
    /// `Leap.freezeMVarId (m : @&)`.
    fn freeze_mvar[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeMVarId => (x) -> Obj<lean::Name> {
        freeze_var_in::<true, C>(rt, x)
    }
}

lean_rt::prim! {
    /// `Leap.frozenMCtx (m : @&)`.
    fn frozen_mctx[C: Core](rt: H<C>) for lean_rt::overrides::LeapFrozenMCtx => (m) -> Obj<MetavarContext> {
        frozen_mctx_in(rt, m)
    }
}

lean_rt::prim! {
    /// `Leap.freezeObject (α) (a : @&)`.
    fn freeze_object[C: Core](rt: H<C>, _t: lean_rt::typed::Erased, a: Ref) -> Obj {
        freeze_object_in(rt, a)
    }
}

lean_rt::prim! {
    /// `Leap.freezeLCtx (lctx : @&)`.
    fn freeze_lctx[C: Core](rt: H<C>) for lean_rt::overrides::LeapFreezeLCtx => (lctx) -> Obj<lean::LocalContext> {
        freeze_lctx_in_mctx(rt, None, lctx)
    }
}

/// Whether `k` is a synthetic `_leap_fvar.<i>` key carrying an unreachable local-bearing
/// assignment in `eAssignment` for the unused-variables linter (without a `decls` entry).
pub(super) fn is_fvar_only_mvar(k: Ref<'_, lean_rt::views::Name>) -> bool {
    use lean_rt::views::NameView;
    let NameView::Num(n) = k.view() else { return false };
    let NameView::Str(p) = n.pre().view() else { return false };
    matches!(p.pre().view(), NameView::Anonymous) && p.str().as_str() == "_leap_fvar"
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(freeze_expr::<C>());
    rt.over_sig(instantiate_in_context::<C>());
    rt.over_sig(freeze_fvar::<C>());
    rt.over_sig(freeze_mvar::<C>());
    rt.over_sig(frozen_mctx::<C>());
    rt.over_sig(freeze_lctx::<C>());
    rt.over_typed("Leap.freezeObject", freeze_object::<C>());
}

/// Hand the trees the native elaborator recorded for Lean code that had it elaborate in the current declaration to
/// that code's `Core.State` (in the reference `s_ref`), whose metavariable context is `mctx` (borrowed): the trees
/// Lean's own elaborator would have recorded there (`withInfoContext'` in the caller), live, and the holes `filled` the
/// native elaborator filled meanwhile in that state's assignment (`assignInfoHoleId`).
pub(super) fn push_core_trees<C: Core>(rt: &mut Rt<H<C>>, s_ref: Ref<'_, lean_rt::view::StRef<lean_rt::views::CoreState>>, mctx: Obj<MetavarContext>,
    ts: &[Tree], filled: &[(u32, std::rc::Rc<Tree>)],
) -> R<()> {
    if ts.is_empty() && filled.is_empty() {
        return Ok(());
    }
    let enabled = s_ref.with_value(rt, |core| core.info_state().enabled());
    if !enabled {
        return Ok(());
    }
    let all: Vec<Tree> = ts.iter().cloned().chain(filled.iter().map(|(_, t)| (**t).clone())).collect();
    let converted = convert_with(rt, &all, &InfoAssignment::default(), mctx, None, true, false)?;
    let mut iter = converted.into_iter();
    let trees: Vec<Obj<lean::InfoTree>> = iter.by_ref().take(ts.len()).map(|t| t.0).collect();
    let vals: Vec<Obj<lean::InfoTree>> = iter.map(|t| t.0).collect();
    let ids: Vec<Obj<lean::MVarId>> = filled.iter().map(|&(m, _)| handles::mvar_name(&mut rt.host, m)).collect();
    s_ref.take_with(rt, |_, st| {
        if !st.borrow().info_state().enabled() {
            return Ok((st, ()));
        }
        let mut st = st.into_mut();
        st.update_info_state(|is| {
            let mut is = is.into_mut();
            if !ids.is_empty() {
                is.update_assignment(|mut a| {
                    for (id, t) in ids.into_iter().zip(vals) {
                        a = state::mvar_phm_insert(a, id, t);
                    }
                    a
                });
            }
            if !trees.is_empty() {
                is.update_trees(|mut pa| {
                    for t in trees {
                        pa = state::pa_push(pa, t);
                    }
                    pa
                });
            }
            is.into_obj()
        });
        Ok((st.into_obj(), ()))
    })
}

/// The trees in the info state of the command state `s_ref` (`Command.State` in a reference) of Lean code, which can
/// hold the trees the native elaborator gave it live, frozen (`Leap.freezeInfoTree`) before a command the code has
/// the native elaborator elaborate ends the declaration their terms are of.
pub(super) fn freeze_command_trees<C: Core>(rt: &mut Rt<H<C>>, cell: Ref<'_, lean_rt::view::StRef<lean_rt::views::CommandState>>) -> R<()> {
    let ts: Vec<Tree> = cell.with_value(rt, |st| {
        let mut elems = Vec::new();
        state::pa_elems(st.info_state().trees(), &mut elems);
        elems.into_iter().map(|t| Tree::Lean(LeanTree(t.to_owned()))).collect()
    });
    if ts.is_empty() {
        return Ok(());
    }
    let frozen: Vec<Obj<lean::InfoTree>> = convert(rt, &ts, &InfoAssignment::default())?.into_iter().map(|t| t.0).collect();
    cell.take_with(rt, |_, st| {
        let mut st = st.into_mut();
        st.update_info_state(|is| {
            let mut is = is.into_mut();
            is.set_trees(state::pa_from_vec(frozen));
            is.into_obj()
        });
        Ok((st.into_obj(), ()))
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn info_nodes_release_their_temporary_children() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mvar = super::super::syntax::lean_name_owned(&mut meta.rt.host, crate::name::Name::ANON);
            let child = Obj::<lean::InfoTree>::hole(mvar);
            let children = Obj::array_of(std::iter::once(child.clone()));
            let info = Obj::<lean::Info>::of_field_redecl_info(Obj::<lean::Syntax>::missing());
            let node = lean_rt::calls::info_node(&mut meta.rt, info, children.borrow()).unwrap();
            drop(children);
            assert!(!child.is_exclusive());
            drop(node);
            assert!(child.is_exclusive());
        }).unwrap().join().unwrap();
    }

    fn obj_eq(a: Ref, b: Ref) -> bool {
        if a.same(b) { return true; }
        if a.is_scalar() || b.is_scalar() { return a.is_scalar() && b.is_scalar() && a.unbox() == b.unbox(); }
        if a.obj_tag() != b.obj_tag() { return false; }
        match a.obj_tag() {
            246 => {
                let (aa, ba) = (a.downcast::<Array<Any>>().unwrap(), b.downcast::<Array<Any>>().unwrap());
                aa.len() == ba.len() && aa.iter().zip(ba.iter()).all(|(x, y)| obj_eq(x, y))
            }
            249 => a.downcast::<lean_rt::view::Str>().unwrap().bytes() == b.downcast::<lean_rt::view::Str>().unwrap().bytes(),
            t if t < 244 => {
                a.num_objs() == b.num_objs()
                    && a.scalars() == b.scalars()
                    && a.children().zip(b.children()).all(|(x, y)| obj_eq(x, y))
            }
            _ => false,
        }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn pure_rust_info_constructors_freeze_and_substitute_match_lean_ir() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut meta = super::super::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            use crate::elab::lean_meta::lend::Lend as _;
            meta.rt.with_test_elab(&mut elab, |rt| {
                // 1. Compare Obj::<lean::Info> constructors against LeapMeta IR helpers.
                let n_elab = name_of_parts(&["Test", "elab"]);
                let stx = Obj::<lean::Syntax>::missing();
                let lctx = state::lctx_empty_obj();
                let expr = super::super::terms::constructors::mk_sort(rt, Obj::<lean::Level>::zero_impl()).unwrap();
                let opt_expr = Obj::some(expr.clone());

                let rust_term = Obj::<lean::Info>::of_term_info(Obj::<lean::TermInfo>::new(
                    Obj::<lean::ElabInfo>::new(n_elab.clone(), stx.clone()),
                    lctx.clone(), opt_expr.clone(), expr.clone(), true, true,
                ));
                let lean_term = lean_rt::calls::term_info(
                    rt, n_elab.clone(), stx.clone(), lctx.clone(), opt_expr.clone(), expr.clone(), Obj::small(3).borrow(),
                ).unwrap();
                assert!(obj_eq(rust_term.borrow().erase(), lean_term.borrow().erase()), "TermInfo mismatch");

                let rust_body = Obj::<lean::Info>::of_custom_info(Obj::<lean::CustomInfo>::new(
                    stx.clone(), Obj::pair(name_of_parts(&["Lean", "Elab", "Term", "BodyInfo"]), opt_expr.clone().erase()).erase(),
                ));
                let lean_body = lean_rt::calls::body_info(rt, stx.clone(), opt_expr.clone()).unwrap();
                assert!(obj_eq(rust_body.borrow().erase(), lean_body.borrow().erase()), "BodyInfo mismatch");

                let empty_m = empty_mctx_obj(rt).unwrap();
                let g0 = name_of_parts(&["_uniq", "10"]);
                let rust_tactic = Obj::<lean::Info>::of_tactic_info(Obj::<lean::TacticInfo>::new(
                    Obj::<lean::ElabInfo>::new(n_elab.clone(), stx.clone()),
                    empty_m.clone(), Obj::list_of(std::iter::once(g0.clone())),
                    empty_m.clone(), Obj::list_of(std::iter::empty()),
                ));
                let lean_tactic = lean_rt::calls::tactic_info(
                    rt, n_elab.clone(), stx.clone(),
                    empty_m.clone(), Obj::array_of(std::iter::once(g0.clone())),
                    empty_m.clone(), Obj::empty(),
                ).unwrap();
                assert!(obj_eq(rust_tactic.borrow().erase(), lean_tactic.borrow().erase()), "TacticInfo mismatch");

                // 2. Compare InfoTree.node across both < 32 and > 32 children against Leap.infoNode.
                for count in [0usize, 1, 5, 31, 32, 40] {
                    let kids: Vec<Obj<lean::InfoTree>> = (0..count)
                        .map(|i| Obj::<lean::InfoTree>::hole(lean_rt::name::mk_num(name_of_parts(&["_uniq"]), i as u64)))
                        .collect();
                    let rust_node = Obj::<lean::InfoTree>::node(rust_term.clone(), state::pa_from_vec(kids.clone()));
                    let kids_arr = Obj::array_of(kids.into_iter());
                    let lean_node = lean_rt::calls::info_node(rt, rust_term.clone(), kids_arr.borrow()).unwrap();
                    assert!(obj_eq(rust_node.borrow().erase(), lean_node.borrow().erase()), "InfoTree.node mismatch for count={count}");
                }

                // 3. Compare substitute_info_tree against Leap.substituteInfoTrees (including nested substitution).
                let h1 = lean_rt::name::mk_num(name_of_parts(&["_uniq"]), 100);
                let h2 = lean_rt::name::mk_num(name_of_parts(&["_uniq"]), 200);
                let leaf = Obj::<lean::InfoTree>::node(rust_body.clone(), state::pa_from_vec(Vec::new()));
                let tree_orig = Obj::<lean::InfoTree>::node(
                    rust_term.clone(),
                    state::pa_from_vec(vec![Obj::<lean::InfoTree>::hole(h1.clone()), leaf.clone()]),
                );
                let fill1 = Obj::<lean::InfoTree>::hole(h2.clone());
                let fill2 = Obj::<lean::InfoTree>::node(rust_tactic.clone(), state::pa_from_vec(Vec::new()));
                let mut smap = NameMap::default();
                smap.insert(NameKey::from_owned(h1.clone()), fill1.clone());
                smap.insert(NameKey::from_owned(h2.clone()), fill2.clone());
                let rust_sub = substitute_info_tree(tree_orig.borrow(), &smap);
                let lean_subs = lean_rt::calls::substitute_info_trees(
                    rt,
                    Obj::array_of(std::iter::once(tree_orig.clone())),
                    Obj::array_of([h1.clone(), h2.clone()].into_iter()).borrow(),
                    Obj::array_of([fill1, fill2].into_iter()).borrow(),
                ).unwrap();
                let lean_sub = lean_subs.borrow().get(0).unwrap().to_owned();
                assert!(obj_eq(rust_sub.borrow().erase(), lean_sub.borrow().erase()), "substitute_info_tree mismatch");

                // 4. Compare freeze_info_tree_in against Leap.freezeInfoTree with an active Conv.
                let uniq = Obj::<lean::Name>::of_str("_uniq");
                let ngen = Obj::<lean::Name>::of_str("_leap_test_ngen");
                let mctx_for_conv = empty_m.clone();
                let conv = Box::new(Conv::new([uniq.clone(), uniq.clone(), uniq, ngen], [1000, 2000, 3000], Obj::scalar(0), Some(mctx_for_conv), None, false, false, false, 0));
                rt.host.info_conv = Some(conv);
                let rust_frozen = freeze_info_tree_in(rt, None, tree_orig.borrow()).unwrap();
                let lean_frozen = lean_rt::calls::freeze_info_tree(rt, tree_orig.clone()).unwrap();
                rt.host.info_conv = None;
                assert!(obj_eq(rust_frozen.borrow().erase(), lean_frozen.borrow().erase()), "freeze_info_tree_in mismatch");
            });
        }).unwrap().join().unwrap();
    }
}
