//! Lazy value roots. An imported definition's, opaque's or theorem's `ConstantInfo`, built before the constant is
//! decoded, holds in its real `DefinitionVal`, `OpaqueVal` or `TheoremVal` a persistent external object (`K_LAZY_EXPR`)
//! standing for the value's `Expr`: the artifact node it decodes from. It keeps no state of a runtime, so any runtime
//! may read it:
//! - the native engine's use of it ([`term`]: `to_expr` and the term walks) decodes the node into the shared persisted
//!   store, once per process by the module's decode memo;
//! - Lean code's observation of it ([`resolve`]: `case`, `proj`, `sproj`, `Expr.data`, compaction) reads Lean's own
//!   `Expr` of the value, built once with Lean's constructors and persistent, kept by the root; constructors such as
//!   `Expr.app` keep the root itself so its pointer identity (`ptrEq`, alpha-sharing, grind's E-graph) matches every
//!   reference to it.
//! A fold that never reads a value decodes none.
#![forbid(unsafe_code)]
type H<C> = super::MetaHost<C>;
use super::*;
use crate::expr::Expr;
use lean_rt::containers::{External, ExternalKind, StandIn};
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Obj, Persistent, Ref};

/// External objects standing for a lazy imported value.
pub(in crate::elab::lean_meta) const K_LAZY_EXPR: usize = 20;

/// The value kinds a root stands for.
pub(in crate::elab::lean_meta) const DEFINITION: usize = 0;
pub(in crate::elab::lean_meta) const OPAQUE: usize = 1;
pub(in crate::elab::lean_meta) const THEOREM: usize = 2;
pub(in crate::elab::lean_meta) const TYPE: usize = 3;

/// A lazy value or type: the artifact node of mapped module `source.0` it decodes from, and Lean's own persistent
/// `Expr` of it once something observed it (values; types delegate to the runtime's lasting `K_EXPR` handle).
pub(in crate::elab::lean_meta) struct LazyValue {
    /// The mapped module's index where the root was made, and the node of the expression in its constants section.
    source: (u32, u32),
    /// Compact process-wide id of that section's artifact hash: another runtime finds its mapped module by this.
    artifact_id: u32,
    kind: u8,
    /// `(owner_id, persisted_ref)`: `0` for a runtime-independent genuine `Expr` (values), or the creating
    /// runtime's `tasks.owner_id()` for a persistent lasting `K_EXPR` handle (types).
    built: std::sync::OnceLock<(usize, Persistent)>,
}

impl ExternalKind for LazyValue {
    const KIND: usize = K_LAZY_EXPR;
}

impl StandIn for LazyValue {
    type For = lean_rt::views::Expr;
}

/// Probe: roots made by kind; expressions decoded for native use, and Lean objects built, inside a declaration or not;
/// persisted rows those decodes inserted.
#[derive(Default, Debug, Clone, Copy, serde::Serialize)]
pub(in crate::elab::lean_meta) struct LazyValues {
    pub made: [usize; 4],
    pub decoded: [usize; 4],
    pub decoded_in_declaration: [usize; 4],
    pub built: [usize; 4],
    pub rows: [usize; 4],
}

/// A lazy root for the expression at node `node` of mapped module `m`, of kind `kind` ([`DEFINITION`], [`OPAQUE`],
/// [`THEOREM`], [`TYPE`]): owned.
pub(in crate::elab::lean_meta) fn make<C: Core>(h: &mut H<C>, (m, node): (u32, u32), kind: usize) -> Obj {
    h.exts.lazy_values.made[kind] += 1;
    let artifact_id = h.elab_ref().m.env().mapped_module(m).artifact_id();
    handles::uncounted(|| Obj::<External<LazyValue>>::new_persistent_sync(LazyValue {
        source: (m, node),
        artifact_id,
        kind: kind as u8,
        built: Default::default(),
    }).to_owned().erase())
}

/// The index of this runtime's mapped module of the root's artifact: the one it was made with when that is still it,
/// else found by the artifact's id.
fn module<C: Core>(h: &mut H<C>, l: &LazyValue) -> u32 {
    let env = h.elab_ref().m.env();
    let m = l.source.0;
    if (m as usize) < env.mapped_len() && env.mapped_module(m).artifact_id() == l.artifact_id {
        return m;
    }
    (0..env.mapped_len() as u32).find(|&k| env.mapped_module(k).artifact_id() == l.artifact_id)
        .unwrap_or_else(|| panic!(
            "a lazy value of artifact {}, which this process has not loaded",
            crate::artifact::hex(&crate::env::artifact_hash(l.artifact_id)),
        ))
}

/// Whether `o` is a lazy constant-type root (`TYPE`), which resolves through the runtime's lasting `K_EXPR` handle
/// rather than materializing a plain Lean `Expr` graph.
#[inline(always)]
pub(in crate::elab::lean_meta) fn is_type(o: Ref) -> bool {
    o.external::<LazyValue>().is_some_and(|l| l.get().kind == TYPE as u8)
}

/// The store term of a lazy constant-type root `o`, decoded into the shared persisted store; `None` for any other
/// object (including lazy value roots).
#[inline(always)]
pub(in crate::elab::lean_meta) fn type_term<C: Core>(h: &mut H<C>, o: Ref) -> Option<Expr> {
    let l = o.external::<LazyValue>()?.get();
    (l.kind == TYPE as u8).then(|| decode(h, l))
}

/// The store term of the lazy expression root `o` stands for, decoded into the shared persisted store; `None` for
/// another object.
#[inline(always)]
pub(in crate::elab::lean_meta) fn term<C: Core>(h: &mut H<C>, o: Ref) -> Option<Expr> {
    let l = o.external::<LazyValue>()?;
    Some(decode(h, l.get()))
}

#[cold]
#[inline(never)]
fn decode<C: Core>(h: &mut H<C>, l: &LazyValue) -> Expr {
    let (m, node) = (module(h, l), l.source.1);
    let (e, rows, inside) = {
        let meta = &h.elab_ref().m;
        let st = meta.st_ref();
        let (before, inside) = (st.ex.persisted_len(), st.ex.local_len() > 0);
        let e = meta.env().decode_lazy_expr(st, m, node);
        (e, meta.st_ref().ex.persisted_len() - before, inside)
    };
    let stats = &mut h.exts.lazy_values;
    if rows > 0 {
        let kind = l.kind as usize;
        stats.decoded[kind] += 1;
        stats.rows[kind] += rows;
        if inside {
            stats.decoded_in_declaration[kind] += 1;
        }
    }
    e
}

/// `o`, or for a lazy value root Lean's own persistent `Expr`, or for a lazy constant-type root a persistent lasting
/// `K_EXPR` handle owned by this runtime (kept alive by the root so `collect_lasting` never sweeps its slot).
#[inline(always)]
pub(in crate::elab::lean_meta) fn resolve<'a, C: Core>(rt: &mut Rt<H<C>>, o: Ref<'a>) -> R<Ref<'a>> {
    match o.external::<LazyValue>() {
        Some(l) => built(rt, o.addr(), l.get()),
        None => Ok(o),
    }
}

#[inline(never)]
fn built<'a, C: Core>(rt: &mut Rt<H<C>>, addr: usize, l: &'a LazyValue) -> R<Ref<'a>> {
    if l.kind == TYPE as u8 {
        let owner = rt.tasks.owner_id();
        if let Some(&(cached_owner, b)) = l.built.get() {
            if cached_owner == owner {
                return Ok(b.get());
            }
        }
        if let Some(&b) = rt.host.exts.foreign_lazy_types.get(&addr) {
            return Ok(b);
        }
        return super::env::import_work(rt, |rt| {
            let e = decode(&mut rt.host, l);
            // A cached lasting `K_EXPR` handle already shared across threads (`mark_mt`) stays multi-threaded
            // (`rc < 0`) after `.persist()` with an eternal refcount, so it cannot be wrapped in `Persistent`
            // (`rc == 0`). Cache it per-runtime in `foreign_lazy_types` instead.
            let persisted = handles::term(&mut rt.host, e).erase().persist();
            if l.built.get().is_none()
                && let Some(p) = Persistent::of(persisted)
                && l.built.set((owner, p)).is_ok()
            {
                return Ok(p.get());
            }
            if let Some(&(cached_owner, b)) = l.built.get()
                && cached_owner == owner
            {
                return Ok(b.get());
            }
            rt.host.exts.foreign_lazy_types.insert(addr, persisted);
            Ok(persisted)
        });
    }
    if let Some(&(_, b)) = l.built.get() {
        return Ok(b.get());
    }
    super::env::import_work(rt, |rt| {
        let e = decode(&mut rt.host, l);
        let mut graph = Some(genuine(rt, e)?);
        // Only the initialization that wins makes its graph persistent: another thread's graph of the same value, built
        // meanwhile, stays owned and is dropped here.
        let &(_, b) = l.built.get_or_init(|| {
            let persisted = graph.take().expect("a graph").persist();
            (0, Persistent::of(persisted).expect("persistent graph"))
        });
        if graph.is_none() {
            rt.host.exts.lazy_values.built[l.kind as usize] += 1;
        }
        Ok(b.get())
    })
}

/// Lean's own object of the closed store term `e`, built with Lean's constructors, so its `Expr.data` is Lean's. The
/// graph holds this runtime's cached name and literal objects, which persisting it makes immortal: a persistent
/// object is not therefore an image's.
fn genuine<C: Core>(rt: &mut Rt<H<C>>, e: Expr) -> R<Obj> {
    use crate::expr::E;
    use super::handles::tags;
    use lean_rt::typed::Value;
    let mut exprs: rustc_hash::FxHashMap<u32, Obj> = Default::default();
    let mut levels: rustc_hash::FxHashMap<u32, Obj> = Default::default();
    let mut stack = vec![(e, false)];
    while let Some((x, ready)) = stack.pop() {
        if exprs.contains_key(&x.0) {
            continue;
        }
        let n = rt.elab().m.st_ref().get(x);
        if !ready {
            stack.push((x, true));
            match n {
                E::App(f, a) => stack.extend([(a, false), (f, false)]),
                E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => stack.extend([(b, false), (t, false)]),
                E::Let(_, t, v, b, _) => stack.extend([(b, false), (v, false), (t, false)]),
                E::Proj(_, _, y) | E::MData(_, y) => stack.push((y, false)),
                _ => {}
            }
            continue;
        }
        let ctor = rt.host.hs.expr_ctor;
        // A child's object, owned for the constructor, which takes it.
        let kid = |exprs: &rustc_hash::FxHashMap<u32, Obj>, k: Expr| Value::Obj(exprs[&k.0].clone());
        let name = |rt: &mut Rt<H<C>>, n| Value::Obj(syntax::lean_name_owned(&mut rt.host, n).erase());
        let o = match n {
            E::BVar(j) => rt.call_values(ctor[tags::BVAR], vec![Value::Obj(Obj::scalar(j as usize))])?,
            E::FVar(_) | E::MVar(_) => return Err(lean_rt::interp::Trap("a variable in an imported value".into())),
            E::Sort(l) => {
                let l = Value::Obj(level(rt, &mut levels, l)?);
                rt.call_values(ctor[tags::SORT], vec![l])?
            }
            E::Const(c, us) => {
                let c = name(rt, c);
                let us = Value::Obj(level_list(rt, &mut levels, us)?.erase());
                rt.call_values(ctor[tags::CONST], vec![c, us])?
            }
            E::App(f, a) => rt.call_values(ctor[tags::APP], vec![kid(&exprs, f), kid(&exprs, a)])?,
            E::Lam(y, bi, t, b) | E::Pi(y, bi, t, b) => {
                let c = ctor[if matches!(n, E::Lam(..)) { tags::LAM } else { tags::FORALL }];
                let y = name(rt, y);
                rt.call_values(c, vec![y, kid(&exprs, t), kid(&exprs, b), Value::Scalar(handles::bi_byte(bi))])?
            }
            E::Let(y, t, v, b, nondep) => {
                let y = name(rt, y);
                rt.call_values(ctor[tags::LET], vec![y, kid(&exprs, t), kid(&exprs, v), kid(&exprs, b), Value::Scalar(nondep as u64)])?
            }
            E::Nat(_) | E::BigNat(_) | E::Str(_) => {
                let l = Value::Obj(handles::literal(&mut rt.host, x, n).erase());
                rt.call_values(ctor[tags::LIT], vec![l])?
            }
            E::MData(kv, y) => {
                let kv = Value::Obj(handles::kvmap(&mut rt.host, kv).erase());
                rt.call_values(ctor[tags::MDATA], vec![kv, kid(&exprs, y)])?
            }
            E::Proj(s, j, y) => {
                let s = name(rt, s);
                let index = Value::Obj(handles::projection_index(&mut rt.host, j).erase());
                rt.call_values(ctor[tags::PROJ], vec![s, index, kid(&exprs, y)])?
            }
        };
        exprs.insert(x.0, o);
    }
    Ok(exprs.remove(&e.0).expect("the root"))
}

fn level<C: Core>(rt: &mut Rt<H<C>>, levels: &mut rustc_hash::FxHashMap<u32, Obj>, l: crate::level::Level) -> R<Obj> {
    use crate::level::LNode;
    use lean_rt::typed::Value;
    if let Some(o) = levels.get(&l.0) {
        return Ok(o.clone());
    }
    let n = rt.elab().m.st_ref().lv.get(l);
    let ctor = rt.host.hs.level_ctor;
    let o = match n {
        LNode::Zero => Obj::scalar(0),
        LNode::Succ(u) => {
            let u = Value::Obj(level(rt, levels, u)?);
            rt.call_values(ctor[1], vec![u])?
        }
        LNode::Max(u, v) | LNode::IMax(u, v) => {
            let (u, v) = (Value::Obj(level(rt, levels, u)?), Value::Obj(level(rt, levels, v)?));
            rt.call_values(ctor[if matches!(n, LNode::Max(..)) { 2 } else { 3 }], vec![u, v])?
        }
        LNode::Param(p) => {
            let p = Value::Obj(syntax::lean_name_owned(&mut rt.host, p).erase());
            rt.call_values(ctor[4], vec![p])?
        }
        LNode::MVar(_) => return Err(lean_rt::interp::Trap("a universe variable in an imported value".into())),
    };
    levels.insert(l.0, o.clone());
    Ok(o)
}

/// The `List Level` of `us`.
fn level_list<C: Core>(rt: &mut Rt<H<C>>, levels: &mut rustc_hash::FxHashMap<u32, Obj>, us: crate::level::Levels) -> R<Obj> {
    let us = rt.elab().m.st_ref().lv.list_get(us).to_vec();
    let items = us.into_iter().map(|u| level(rt, levels, u)).collect::<R<Vec<_>>>()?;
    Ok(items.into_iter().rev().fold(Obj::scalar(0), |tail, u| Obj::ctor(1, [u, tail], 0)))
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use crate::meta::Meta as Native;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn lazy_type_roots_decode_on_demand_and_match_lasting_handles() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            let nat_name = elab.m.st().names.of("Nat");
            let nat = elab.m.st().cnst(nat_name, &[]);
            let x_name = elab.m.st().names.of("x");
            let b0 = elab.m.st().bvar(0);
            let f_name = elab.m.st().names.of("LazyType.F");
            let f_const = elab.m.st().cnst(f_name, &[]);
            let body = elab.m.st().app(f_const, b0);
            let pi_ty = elab.m.st().pi(x_name, crate::expr::BI::Implicit, nat, body);
            let untouched_name = elab.m.st().names.of("LazyType.Untouched");
            let untouched_ty = elab.m.st().cnst(untouched_name, &[]);
            let c1 = crate::env::Const {
                name: elab.m.st().names.of("LazyType.decl1"),
                lparams: vec![],
                ty: pi_ty,
                unsafe_: false,
                kind: crate::env::Kind::Axiom,
            };
            let c2 = crate::env::Const {
                name: elab.m.st().names.of("LazyType.decl2"),
                lparams: vec![],
                ty: untouched_ty,
                unsafe_: false,
                kind: crate::env::Kind::Axiom,
            };
            let bytes = crate::build::const_section::write(&elab.m.st, &[&c1, &c2], &crate::env::Env::new(Vec::new()));
            let dir = std::env::temp_dir().join(format!("lazy-type-test-{}", std::process::id()));
            std::fs::create_dir_all(&dir).unwrap();
            let path = dir.join("types.section");
            std::fs::write(&path, &bytes).unwrap();
            let m = elab.m.env.add_mapped_module(crate::env::MappedModule::deferred(path.clone(), 0, bytes.len(), [7u8; 32]));
            // Decode into a fresh store so neither type is already persisted.
            let mut reader = crate::elab::Elab::new(Native::new(
                crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()),
                crate::info::Info::default(),
            ));
            let rm = reader.m.env.add_mapped_module(crate::env::MappedModule::deferred(path, 0, bytes.len(), [7u8; 32]));
            let persisted_before = reader.m.st.ex.persisted_len();
            let (_, ty1_node, _) = reader.m.env.decode_lazy_shell(&reader.m.st, (rm, 0));
            let (_, ty2_node, _) = reader.m.env.decode_lazy_shell(&reader.m.st, (rm, 1));
            assert_eq!(reader.m.st.ex.persisted_len(), persisted_before, "decode_lazy_shell must not decode types");
            let _ = m;

            layer.rt.with_test_elab(&mut reader, |rt| {
                let root1 = make(&mut rt.host, (rm, ty1_node), TYPE);
                let root2 = make(&mut rt.host, (rm, ty2_node), TYPE);
                assert_eq!(rt.elab().m.st_ref().ex.persisted_len(), persisted_before, "creating lazy type roots must not decode");
                assert_eq!(rt.host.exts.lazy_values.decoded[TYPE], 0);

                // Inspect root1 through every handle path; root2 stays untouched.
                assert_eq!(handles::case_tag(rt, root1.borrow()).unwrap(), handles::tags::FORALL);
                assert_eq!(rt.host.exts.lazy_values.decoded[TYPE], 1);
                assert_eq!(rt.host.exts.lazy_values.built[TYPE], 0, "lazy type must not build genuine Lean Expr");
                let e1 = handles::expr_handle(&mut rt.host, root1.borrow()).unwrap().expect("decoded type");
                let handle1 = handles::term(&mut rt.host, e1);
                assert_eq!(handles::expr_flags(rt, root1.borrow()).unwrap(), handles::expr_flags(rt, handle1.borrow().erase()).unwrap());
                assert_eq!(handles::expr_range(rt, root1.borrow()).unwrap(), handles::expr_range(rt, handle1.borrow().erase()).unwrap());
                assert_eq!(handles::sproj(rt, root1.borrow(), 3, 8).unwrap(), handles::sproj(rt, handle1.borrow().erase(), 3, 8).unwrap());
                assert_eq!(handles::expr_data(rt, root1.borrow()).unwrap(), handles::expr_data(rt, handle1.borrow().erase()).unwrap());
                let dom_lazy = handles::proj(rt, root1.borrow(), 1).unwrap().to_owned();
                let dom_handle = handles::proj(rt, handle1.borrow().erase(), 1).unwrap().to_owned();
                assert_eq!(handles::to_expr(&mut rt.host, dom_lazy.borrow()).unwrap(), handles::to_expr(&mut rt.host, dom_handle.borrow()).unwrap());
                // The TYPE root keeps its persistent lasting handle alive across `collect_lasting`.
                drop(handle1);
                rt.host.hs.collect_lasting();
                let dom_after_gc = handles::proj(rt, root1.borrow(), 1).unwrap().to_owned();
                assert_eq!(handles::to_expr(&mut rt.host, dom_after_gc.borrow()).unwrap(), handles::to_expr(&mut rt.host, dom_lazy.borrow()).unwrap());
                let handle1 = handles::term(&mut rt.host, e1);
                let body_lazy = handles::proj(rt, root1.borrow(), 2).unwrap().to_owned();
                let body_handle = handles::proj(rt, handle1.borrow().erase(), 2).unwrap().to_owned();
                assert_eq!(handles::to_expr(&mut rt.host, body_lazy.borrow()).unwrap(), handles::to_expr(&mut rt.host, body_handle.borrow()).unwrap());
                let native1 = handles::native_term(rt, root1.borrow()).unwrap();
                assert!(!native1.borrow().is_external());
                assert_eq!(rt.host.exts.lazy_values.built[TYPE], 0, "lazy type must stay handle-backed");
                // Untouched root2 still never decoded.
                assert_eq!(rt.host.exts.lazy_values.decoded[TYPE], 1);
                // Forcing a TYPE root whose cached `K_EXPR` handle was already marked multi-threaded (`rc < 0`)
                // must succeed without panicking in `Persistent::of`.
                let e2 = handles::expr_handle(&mut rt.host, root2.borrow()).unwrap().expect("decoded type 2");
                let handle2 = handles::term(&mut rt.host, e2);
                handle2.mark_mt();
                let name2_lazy = handles::proj(rt, root2.borrow(), 0).unwrap().to_owned();
                let name2_handle = handles::proj(rt, handle2.borrow().erase(), 0).unwrap().to_owned();
                assert_eq!(super::syntax::native_name_ref(&mut rt.host, name2_lazy.borrow()), super::syntax::native_name_ref(&mut rt.host, name2_handle.borrow()));
                let name2_again = handles::proj(rt, root2.borrow(), 0).unwrap().to_owned();
                assert_eq!(super::syntax::native_name_ref(&mut rt.host, name2_again.borrow()), super::syntax::native_name_ref(&mut rt.host, name2_lazy.borrow()));
                drop((root1, root2, handle1, handle2, dom_lazy, dom_handle, body_lazy, body_handle, native1, name2_lazy, name2_handle, name2_again));
                rt.host.hs.end_declaration();
            });
            let _ = std::fs::remove_dir_all(&dir);
        }).unwrap().join().unwrap();
    }
}
