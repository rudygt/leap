//! Native Rust fast paths for LCNF type conversion, trivial-structure queries, mono types,
//! projection type inference, and `Simp.inlineProjInst?` fast rejection.
#![forbid(unsafe_code)]

use super::boundary::{self, MetaRefs};
use super::env::{self, Env};
use super::handles;
use super::lcnf;
use super::syntax;
use super::terms;
use super::lend::Lend as _;
use super::MetaHost;
use crate::core::Core;
use crate::env::Kind as ConstKind;
use crate::expr::{E, Expr, ProjIndex};
use crate::level::{LNode, Level};
use crate::meta::{Ctx, Transparency};
use crate::name::Name;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::view::{Array, Opt, Prod};
use lean_rt::views::{
    self as lean, EstOut, LcnfCodeDecl, LcnfLetValueView, LcnfTrivialStructureInfo,
};
use smallvec::SmallVec;

type H<C> = MetaHost<C>;

const RUNTIME_BUILTIN_TYPES: &[&str] = &[
    "String",
    "UInt8",
    "UInt16",
    "UInt32",
    "UInt64",
    "USize",
    "Float",
    "Float32",
    "Thunk",
    "Task",
    "Array",
    "ByteArray",
    "FloatArray",
    "Nat",
    "Int",
];

pub(super) fn is_runtime_builtin_lean_name(name: Ref<'_, lean::Name>) -> bool {
    match name.view() {
        lean::NameView::Str(s) if s.pre().is_scalar() => {
            let bytes = s.str().bytes();
            RUNTIME_BUILTIN_TYPES.iter().any(|t| t.as_bytes() == bytes)
        }
        _ => false,
    }
}

pub(super) fn is_runtime_builtin_native<C: Core>(m: &C, name: Name) -> bool {
    if m.st_ref().names.prefix(name) == Name::ANON
        && let Some(text) = m.st_ref().names.last_str(name)
    {
        return RUNTIME_BUILTIN_TYPES.contains(&text);
    }
    false
}

pub(super) struct LcnfTypeNames {
    lc_erased: Name,
    lc_any: Name,
    subtype: Name,
    void_nonempty: Name,
    pub(super) erased_expr: Expr,
    pub(super) any_expr: Expr,
    void_expr: Expr,
}

impl LcnfTypeNames {
    pub(super) fn new<C: Core>(m: &mut C) -> Self {
        let st = m.st();
        let lc_erased = st.names.of("lcErased");
        let lc_any = st.names.of("lcAny");
        let lc_void = st.names.of("lcVoid");
        let subtype = st.names.of("Subtype");
        let void_nonempty = st.names.of("Void.nonemptyType");
        let erased_expr = st.cnst(lc_erased, &[]);
        let any_expr = st.cnst(lc_any, &[]);
        let void_expr = st.cnst(lc_void, &[]);
        Self { lc_erased, lc_any, subtype, void_nonempty, erased_expr, any_expr, void_expr }
    }
}

/// Lean's `Expr.headBeta` (`useZeta = false`).
pub(super) fn head_beta<C: Core>(m: &mut C, e: Expr) -> Expr {
    let st = m.st();
    let f = st.app_fn(e);
    if matches!(st.get(f), E::Lam(..)) {
        let (f, args) = st.app_args(e);
        st.beta(f, &args)
    } else {
        e
    }
}

/// Lean's `Expr.eta`.
fn expr_eta<C: Core>(m: &mut C, e: Expr) -> Expr {
    let E::Lam(n, bi, d, b) = m.st_ref().get(e) else {
        return e;
    };
    let b_eta = expr_eta(m, b);
    if let E::App(f, a) = m.st_ref().get(b_eta)
        && matches!(m.st_ref().get(a), E::BVar(0))
        && !m.st_ref().has_loose_bvar(f, 0)
    {
        return m.st().lower_loose(f, 1, 1);
    }
    if b_eta == b {
        e
    } else {
        m.st().lam(n, bi, d, b_eta)
    }
}

fn whnf_eta<C: Core>(m: &mut C, mut e: Expr) -> Option<Expr> {
    loop {
        let w = m.with_transparency(Transparency::All, |m| m.whnf(e)).ok()?;
        let eta = expr_eta(m, w);
        if eta != w {
            e = eta;
        } else {
            return Some(w);
        }
    }
}

fn type_former_level_quick<C: Core>(m: &C, mut e: Expr) -> Option<Level> {
    loop {
        match m.st_ref().get(e) {
            E::Pi(_, _, _, b) => e = b,
            E::Sort(l) => return Some(l),
            _ => return None,
        }
    }
}

/// Matches `Lean.Meta.typeFormerTypeLevel` (`Lean/Meta/InferType.lean:521`).
pub(super) fn type_former_level<C: Core>(m: &mut C, ty: Expr) -> Option<Option<Level>> {
    if let Some(l) = type_former_level_quick(m, ty) {
        return Some(Some(l));
    }
    let saved = m.lctx();
    let res = type_former_level_go(m, ty);
    m.set_lctx(saved);
    res
}

fn type_former_level_go<C: Core>(m: &mut C, mut ty: Expr) -> Option<Option<Level>> {
    let mut xs: SmallVec<[Expr; 8]> = SmallVec::new();
    loop {
        match m.st_ref().get(ty) {
            E::Sort(l) => return Some(Some(l)),
            E::Pi(n, bi, d, b) => {
                let d_inst = if xs.is_empty() { d } else { m.st().instantiate_rev(d, &xs) };
                let fv = m.push_local_raw(n, d_inst, None, bi);
                xs.push(fv);
                ty = b;
            }
            _ => {
                let inst = if xs.is_empty() { ty } else { m.st().instantiate_rev(ty, &xs) };
                xs.clear();
                let w = m.with_transparency(Transparency::Default, |m| m.whnf(inst)).ok()?;
                match m.st_ref().get(w) {
                    E::Sort(l) => return Some(Some(l)),
                    E::Pi(..) => ty = w,
                    _ => return Some(None),
                }
            }
        }
    }
}

pub(super) fn is_zero_level<C: Core>(m: &C, l: Level) -> bool {
    matches!(m.st_ref().lv.get(l), LNode::Zero)
}

pub(super) fn is_lc_erased<C: Core>(m: &C, names: &LcnfTypeNames, e: Expr) -> bool {
    m.st_ref().head_const(e) == Some(names.lc_erased)
}

pub(super) fn is_lc_any<C: Core>(m: &C, names: &LcnfTypeNames, e: Expr) -> bool {
    m.st_ref().head_const(e) == Some(names.lc_any)
}

fn to_lcnf_type_go<C: Core>(m: &mut C, names: &LcnfTypeNames, ty: Expr) -> Option<Expr> {
    if m.is_prop(ty).ok()? {
        return Some(names.erased_expr);
    }
    let ty = whnf_eta(m, ty)?;
    match m.st_ref().get(ty) {
        E::Sort(_) => Some(ty),
        E::Const(..) | E::FVar(_) => to_lcnf_visit_app(m, names, ty, &[]),
        E::Lam(n, bi, d, b) => {
            let saved = m.lctx();
            let fv = m.push_local_raw(n, d, None, bi);
            let E::FVar(fvid) = m.st_ref().get(fv) else { unreachable!() };
            let res = (|| {
                let d_lcnf = to_lcnf_type_go(m, names, d)?;
                let b_inst = m.st().instantiate1(b, fv);
                let b_lcnf = to_lcnf_type_go(m, names, b_inst)?;
                if is_lc_erased(m, names, b_lcnf) {
                    Some(b_lcnf)
                } else {
                    let b_abs = m.st().abstract_fvars(b_lcnf, &[fvid]);
                    Some(m.st().lam(n, bi, d_lcnf, b_abs))
                }
            })();
            m.set_lctx(saved);
            res
        }
        E::Pi(..) => {
            let saved = m.lctx();
            let mut xs: SmallVec<[Expr; 8]> = SmallVec::new();
            let mut fvids: SmallVec<[u32; 8]> = SmallVec::new();
            let res = to_lcnf_visit_forall(m, names, ty, &mut xs, &mut fvids);
            m.set_lctx(saved);
            res
        }
        E::App(..) => {
            let (f, args) = m.st().app_args(ty);
            to_lcnf_visit_app(m, names, f, &args)
        }
        E::Proj(s, ProjIndex::Small(0), inner)
            if s == names.subtype
                && matches!(
                    m.st_ref().get(inner),
                    E::App(f, _) if m.st_ref().is_const_of(f, names.void_nonempty)
                ) =>
        {
            Some(names.void_expr)
        }
        _ => Some(names.any_expr),
    }
}

fn to_lcnf_visit_forall<C: Core>(
    m: &mut C,
    names: &LcnfTypeNames,
    e: Expr,
    xs: &mut SmallVec<[Expr; 8]>,
    fvids: &mut SmallVec<[u32; 8]>,
) -> Option<Expr> {
    if let E::Pi(n, bi, d, b) = m.st_ref().get(e) {
        let d_inst = if xs.is_empty() { d } else { m.st().instantiate_rev(d, xs) };
        let is_borrowed = match m.st_ref().get(d_inst) {
            E::MData(kv, _) => m.st_ref().is_borrowed(kv),
            _ => false,
        };
        let fv = m.push_local_raw(n, d_inst, None, bi);
        let E::FVar(fvid) = m.st_ref().get(fv) else { unreachable!() };
        let d_lcnf = to_lcnf_type_go(m, names, d_inst)?;
        let mut d_abs = if fvids.is_empty() { d_lcnf } else { m.st().abstract_fvars(d_lcnf, fvids) };
        if is_borrowed {
            d_abs = m.st().mark_borrowed(d_abs);
        }
        xs.push(fv);
        fvids.push(fvid);
        let b_res = to_lcnf_visit_forall(m, names, b, xs, fvids)?;
        Some(m.st().pi(n, bi, d_abs, b_res))
    } else {
        let inst = if xs.is_empty() { e } else { m.st().instantiate_rev(e, xs) };
        let res = to_lcnf_type_go(m, names, inst)?;
        Some(if fvids.is_empty() { res } else { m.st().abstract_fvars(res, fvids) })
    }
}

fn to_lcnf_visit_app<C: Core>(
    m: &mut C,
    names: &LcnfTypeNames,
    f: Expr,
    args: &[Expr],
) -> Option<Expr> {
    let mut result = match m.st_ref().get(f) {
        E::Const(decl_name, _) => {
            if m.exporting() && m.st_ref().names.is_private(decl_name) {
                return None;
            }
            let c = m.find(decl_name)?;
            if !matches!(c.kind, ConstKind::Induct { .. }) {
                return Some(names.any_expr);
            }
            f
        }
        E::FVar(_) => f,
        _ => return Some(names.any_expr),
    };
    for &arg in args {
        let arg_ty = m.infer(arg).ok()?;
        let level_opt = type_former_level(m, arg_ty)?;
        let mapped = match level_opt {
            Some(lvl) if is_zero_level(m, lvl) => names.erased_expr,
            Some(_) => to_lcnf_type_go(m, names, arg)?,
            None => {
                if m.is_prop(arg).ok()? {
                    names.erased_expr
                } else {
                    names.any_expr
                }
            }
        };
        result = m.st().app(result, mapped);
    }
    Some(result)
}

pub(super) fn to_lcnf_type_full<C: Core>(m: &mut C, ty: Expr, is_module: bool) -> Option<Expr> {
    let names = LcnfTypeNames::new(m);
    let res = to_lcnf_type_go(m, &names, ty)?;
    if is_module {
        let old_exp = m.exporting();
        m.set_exporting(true);
        let res_exp = to_lcnf_type_go(m, &names, ty);
        m.set_exporting(old_exp);
        if let Some(r2) = res_exp
            && r2 != res
        {
            return None;
        }
    }
    Some(res)
}

/// Compute `getOtherDeclBaseType declName us` natively on `rt.elab().m`, with per-revision cache.
pub(super) fn get_other_decl_base_type_native<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    decl_name: Name,
    us: &[Level],
) -> Option<Expr> {
    if !env::elaborates_natively(rt, checked_env) {
        return None;
    }
    let module = rt.elab().module;
    let epoch = checked_env.epoch();
    let scope = checked_env.scope();
    let exporting = checked_env.exporting();
    let is_module = checked_env.is_module();
    let find_rev = rt.elab().m.find_revision().1;
    let key = (module, epoch, scope, find_rev, exporting);

    let cached = env::base_type_cache_get(rt, key, decl_name);

    let old_exp = rt.elab().m.exporting();
    rt.elab().m.set_exporting(exporting);
    let (lparams, info_ty) = match rt.elab().m.find(decl_name) {
        Some(c) => (c.lparams.clone(), c.ty),
        None => {
            rt.elab().m.set_exporting(old_exp);
            return None;
        }
    };

    let base_ty = if let Some(cached) = cached {
        rt.elab().m.set_exporting(old_exp);
        cached
    } else {
        let old_lctx = rt.elab().m.lctx();
        rt.elab().m.set_lctx(Ctx(0));
        let computed = rt.elab().m.with_transparency(Transparency::Default, |m| {
            to_lcnf_type_full(m, info_ty, is_module)
        });
        rt.elab().m.set_lctx(old_lctx);
        rt.elab().m.set_exporting(old_exp);
        let computed = computed?;
        env::base_type_cache_insert(rt, decl_name, computed);
        computed
    };

    if us.is_empty() || lparams.is_empty() {
        Some(base_ty)
    } else {
        Some(rt.elab().m.st().instantiate_lparams(base_ty, &lparams, us))
    }
}

pub(super) fn has_trivial_structure_in_ext<C: Core>(
    rt: &mut Rt<H<C>>,
    ext: Ref<'_>,
    checked_env: Env<'_>,
    name_lean: Ref<'_, lean::Name>,
    native_name: Name,
) -> R<Option<Obj<Opt<LcnfTrivialStructureInfo>>>> {
    if is_runtime_builtin_lean_name(name_lean) {
        return Ok(Some(Obj::none()));
    }
    if !env::elaborates_natively(rt, checked_env) {
        return Ok(None);
    }
    let old_exp = rt.elab().m.exporting();
    rt.elab().m.set_exporting(checked_env.exporting());
    let is_induct = match rt.elab().m.find(native_name) {
        Some(c) => Some(matches!(c.kind, ConstKind::Induct { .. })),
        None => None,
    };
    rt.elab().m.set_exporting(old_exp);
    match is_induct {
        None => return Ok(None),
        Some(false) => return Ok(Some(Obj::none())),
        Some(true) => {}
    }
    let Some(outer) = env::map_decl_ext_find(rt, ext, checked_env, name_lean.erase())? else {
        return Ok(None);
    };
    if outer.borrow().is_scalar() {
        return Ok(None);
    }
    let inner = outer.borrow().field(0).downcast::<Opt<LcnfTrivialStructureInfo>>().map_err(lean_rt::interp::Trap)?;
    Ok(Some(inner.to_owned()))
}

fn to_mono_type_native<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    triv_ext: Ref<'_>,
    names: &LcnfTypeNames,
    ty: Expr,
) -> R<Option<Expr>> {
    let ty = head_beta(&mut rt.elab().m, ty);
    match rt.elab().m.st_ref().get(ty) {
        E::Const(..) => to_mono_visit_app(rt, checked_env, triv_ext, names, ty, &[]),
        E::App(..) => {
            let (f, args) = rt.elab().m.st().app_args(ty);
            to_mono_visit_app(rt, checked_env, triv_ext, names, f, &args)
        }
        E::Pi(n, bi, d, b) => {
            let b_inst = rt.elab().m.st().instantiate1(b, names.any_expr);
            let Some(mono_b) = to_mono_type_native(rt, checked_env, triv_ext, names, b_inst)? else {
                return Ok(None);
            };
            if rt.elab().m.st_ref().is_const_of(mono_b, names.lc_erased) {
                Ok(Some(names.erased_expr))
            } else {
                let Some(mono_d) = to_mono_type_native(rt, checked_env, triv_ext, names, d)? else {
                    return Ok(None);
                };
                Ok(Some(rt.elab().m.st().pi(n, bi, mono_d, mono_b)))
            }
        }
        E::Sort(_) => Ok(Some(names.erased_expr)),
        E::MData(kv, b) => {
            let Some(mono_b) = to_mono_type_native(rt, checked_env, triv_ext, names, b)? else {
                return Ok(None);
            };
            Ok(Some(rt.elab().m.st().mdata(kv, mono_b)))
        }
        _ => Ok(Some(names.any_expr)),
    }
}

fn to_mono_visit_app<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    triv_ext: Ref<'_>,
    names: &LcnfTypeNames,
    f: Expr,
    args: &[Expr],
) -> R<Option<Expr>> {
    let E::Const(decl_name, us) = rt.elab().m.st_ref().get(f) else {
        return Ok(Some(names.any_expr));
    };
    if decl_name == names.lc_erased {
        return Ok(Some(names.erased_expr));
    }
    if decl_name == names.lc_any {
        return Ok(Some(names.any_expr));
    }
    let triv = if is_runtime_builtin_native(&rt.elab().m, decl_name) {
        None
    } else {
        let name_lean = syntax::lean_name_owned(&mut rt.host, decl_name);
        let Some(opt) = has_trivial_structure_in_ext(rt, triv_ext, checked_env, name_lean.borrow(), decl_name)? else {
            return Ok(None);
        };
        opt.borrow().get().map(|info| {
            let ctor_name = syntax::native_name_ref(&mut rt.host, info.ctor_name());
            let num_params = info.num_params().to_machine::<usize>();
            let field_idx = info.field_idx().to_machine::<usize>();
            (ctor_name, num_params, field_idx)
        })
    };

    if let Some((ctor_name, Some(num_params), Some(field_idx))) = triv {
        let Some(mut ctor_ty) = get_other_decl_base_type_native(rt, checked_env, ctor_name, &[]) else {
            return Ok(None);
        };
        let end = num_params.min(args.len());
        for &arg in &args[..end] {
            let hb = head_beta(&mut rt.elab().m, ctor_ty);
            let E::Pi(_, _, _, b) = rt.elab().m.st_ref().get(hb) else {
                return Ok(None);
            };
            ctor_ty = rt.elab().m.st().instantiate1(b, arg);
        }
        let mut cur = ctor_ty;
        let mut idx = 0usize;
        while let E::Pi(_, _, d, b) = rt.elab().m.st_ref().get(cur) {
            if idx == field_idx {
                return to_mono_type_native(rt, checked_env, triv_ext, names, d);
            }
            idx += 1;
            cur = b;
        }
        return Ok(None);
    } else if triv.is_some() {
        return Ok(None);
    }

    let us_vec: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(us).iter().copied().collect();
    let Some(mut ty) = get_other_decl_base_type_native(rt, checked_env, decl_name, &us_vec) else {
        return Ok(None);
    };
    if is_lc_erased(&rt.elab().m, names, ty) {
        return Ok(Some(names.erased_expr));
    }
    let mut result = rt.elab().m.st().cnst(decl_name, &[]);
    for &arg in args {
        let hb = head_beta(&mut rt.elab().m, ty);
        let E::Pi(_, _, d, b) = rt.elab().m.st_ref().get(hb) else {
            return Ok(None);
        };
        let arg_hb = head_beta(&mut rt.elab().m, arg);
        let is_erased_or_sort = matches!(rt.elab().m.st_ref().get(d), E::Sort(_))
            || rt.elab().m.st_ref().is_const_of(d, names.lc_erased);
        let mapped = if is_erased_or_sort {
            let Some(m_arg) = to_mono_type_native(rt, checked_env, triv_ext, names, arg_hb)? else {
                return Ok(None);
            };
            m_arg
        } else {
            names.any_expr
        };
        result = rt.elab().m.st().app(result, mapped);
        ty = rt.elab().m.st().instantiate1(b, arg_hb);
    }
    Ok(Some(result))
}

/// Infer the LCNF type of a struct projection `.proj _ idx s` natively (matches `InferType.Pure.inferProjType`).
fn expr_app_num_args_lean<C: Core>(rt: &mut Rt<H<C>>, mut e: Ref<'_, lean::Expr>) -> R<usize> {
    let mut n = 0usize;
    while let lean::ExprView::App(a) = e.view(rt)? {
        n += 1;
        e = a.fn_(rt)?;
    }
    Ok(n)
}

/// Fast path for `inlineProjInst?`: checks whether field `idx` of structure `s_head_const`
/// (in `phase == 0`) has a type-class type without converting `struct_type_lean` into the
/// native elaborator store. Returns `Ok(Some(is_class))` on fast hit, or `Ok(None)` when
/// the field type depends on a type parameter and must fall back to `infer_proj_type_native`.
pub(super) fn proj_field_is_class_fast<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    env_ref: Ref<'_>,
    struct_type_lean: Ref<'_, lean::Expr>,
    s_head_const: Ref<'_, lean::Name>,
    idx: usize,
) -> R<Option<bool>> {
    if !env::elaborates_natively(rt, checked_env) {
        return Ok(None);
    }
    let struct_name = syntax::native_name_ref(&mut rt.host, s_head_const);
    let module = rt.elab().module;
    let epoch = checked_env.epoch();
    let scope = checked_env.scope();
    let exporting = checked_env.exporting();
    let find_rev = rt.elab().m.find_revision().1;
    let key = (module, epoch, scope, find_rev, exporting);
    let num_args = expr_app_num_args_lean(rt, struct_type_lean)?;
    if let Some((expected_args, kind)) = env::proj_field_class_get(rt, key, struct_name, idx) {
        if num_args != expected_args {
            return Ok(None);
        }
        return Ok(match kind {
            env::ProjFieldClass::NotClass => Some(false),
            env::ProjFieldClass::IsClass => Some(true),
            env::ProjFieldClass::Fallback => None,
        });
    }
    let old_exp = rt.elab().m.exporting();
    rt.elab().m.set_exporting(exporting);
    let ctor_info = match rt.elab().m.find(struct_name) {
        Some(c) => match &c.kind {
            ConstKind::Induct { nparams, nindices, ctors, is_rec, .. }
                if !is_rec && ctors.len() == 1 =>
            {
                Some((*nparams as usize, *nparams as usize + *nindices as usize, ctors[0]))
            }
            _ => None,
        },
        None => None,
    };
    rt.elab().m.set_exporting(old_exp);
    let Some((num_params, expected_args, ctor_name)) = ctor_info else {
        return Ok(None);
    };
    let Some(mut ty) = get_other_decl_base_type_native(rt, checked_env, ctor_name, &[]) else {
        return Ok(None);
    };
    let names = LcnfTypeNames::new(&mut rt.elab().m);
    let mut step_ok = true;
    for _ in 0..num_params {
        match rt.elab().m.st_ref().get(ty) {
            E::Pi(_, _, _, body) => ty = body,
            _ => { step_ok = false; break; }
        }
    }
    let kind = if !step_ok {
        env::ProjFieldClass::Fallback
    } else {
        let mut field_ok = true;
        for _ in 0..idx {
            match rt.elab().m.st_ref().get(ty) {
                E::Pi(_, _, _, body) => ty = body,
                _ => { field_ok = false; break; }
            }
        }
        if !field_ok {
            env::ProjFieldClass::Fallback
        } else {
            match rt.elab().m.st_ref().get(ty) {
                E::Pi(_, _, dom, _) => {
                    let mut h = dom;
                    while let E::App(f, _) = rt.elab().m.st_ref().get(h) {
                        h = f;
                    }
                    match rt.elab().m.st_ref().get(h) {
                        E::Const(c, _) => {
                            if c == names.lc_erased || c == names.lc_any {
                                env::ProjFieldClass::NotClass
                            } else {
                                let c_lean = syntax::lean_name_owned(&mut rt.host, c);
                                match env::is_class_in_env(rt, env_ref, c_lean.borrow())? {
                                    Some(true) => env::ProjFieldClass::IsClass,
                                    Some(false) => env::ProjFieldClass::NotClass,
                                    None => env::ProjFieldClass::Fallback,
                                }
                            }
                        }
                        E::Pi(..) | E::Sort(_) | E::Lam(..) => {
                            env::ProjFieldClass::NotClass
                        }
                        _ => env::ProjFieldClass::Fallback,
                    }
                }
                _ => env::ProjFieldClass::Fallback,
            }
        }
    };
    env::proj_field_class_insert(rt, struct_name, idx, expected_args, kind);
    if num_args != expected_args {
        return Ok(None);
    }
    Ok(match kind {
        env::ProjFieldClass::NotClass => Some(false),
        env::ProjFieldClass::IsClass => Some(true),
        env::ProjFieldClass::Fallback => None,
    })
}

pub(super) fn infer_proj_type_native<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    struct_type_lean: Ref<'_, lean::Expr>,
    idx: usize,
    mono: bool,
) -> R<Option<Expr>> {
    if !env::elaborates_natively(rt, checked_env) {
        return Ok(None);
    }
    let struct_ty_raw = boundary::to_expr_here(rt, struct_type_lean)?;
    let names = LcnfTypeNames::new(&mut rt.elab().m);
    let struct_ty = head_beta(&mut rt.elab().m, struct_ty_raw);
    if is_lc_erased(&rt.elab().m, &names, struct_ty) {
        return Ok(Some(names.erased_expr));
    }
    if is_lc_any(&rt.elab().m, &names, struct_ty) {
        return Ok(Some(names.any_expr));
    }
    let (head_fn, struct_args) = rt.elab().m.st().app_args(struct_ty);
    let E::Const(struct_name, struct_lvls) = rt.elab().m.st_ref().get(head_fn) else {
        return Ok(None);
    };
    let old_exp = rt.elab().m.exporting();
    rt.elab().m.set_exporting(checked_env.exporting());
    let ctor_info = match rt.elab().m.find(struct_name) {
        Some(c) => match &c.kind {
            ConstKind::Induct { nparams, nindices, ctors, is_rec, .. }
                if !is_rec && ctors.len() == 1 && (*nparams as usize + *nindices as usize) == struct_args.len() =>
            {
                Some((*nparams as usize, ctors[0]))
            }
            _ => None,
        },
        None => None,
    };
    rt.elab().m.set_exporting(old_exp);
    let Some((num_params, ctor_name)) = ctor_info else {
        return Ok(None);
    };
    let mut f_type = if mono {
        let Some(base_ty) = get_other_decl_base_type_native(rt, checked_env, ctor_name, &[]) else {
            return Ok(None);
        };
        let triv_ext = env::compiler::trivial_struct_ext(rt)?;
        let Some(mono_ty) = to_mono_type_native(rt, checked_env, triv_ext, &names, base_ty)? else {
            return Ok(None);
        };
        mono_ty
    } else {
        let lvls: SmallVec<[Level; 4]> = rt.elab().m.st_ref().lv.list_get(struct_lvls).iter().copied().collect();
        let Some(base_ty) = get_other_decl_base_type_native(rt, checked_env, ctor_name, &lvls) else {
            return Ok(None);
        };
        base_ty
    };
    let param_args = &struct_args[..num_params];
    let mut j = 0usize;
    for i in 0..param_args.len() {
        f_type = head_beta(&mut rt.elab().m, f_type);
        match rt.elab().m.st_ref().get(f_type) {
            E::Pi(_, _, _, b) => f_type = b,
            _ => {
                f_type = rt.elab().m.st().instantiate_rev(f_type, &param_args[j..i]);
                f_type = head_beta(&mut rt.elab().m, f_type);
                match rt.elab().m.st_ref().get(f_type) {
                    E::Pi(_, _, _, b) => {
                        j = i;
                        f_type = b;
                    }
                    _ => {
                        f_type = names.any_expr;
                        j = param_args.len();
                        break;
                    }
                }
            }
        }
    }
    if j < param_args.len() {
        f_type = rt.elab().m.st().instantiate_rev(f_type, &param_args[j..]);
        f_type = head_beta(&mut rt.elab().m, f_type);
    }
    let mut ctor_type = f_type;
    for _ in 0..idx {
        match rt.elab().m.st_ref().get(ctor_type) {
            E::Pi(_, _, _, body) => {
                if rt.elab().m.st_ref().has_loose_bvar_below(body, u32::MAX) {
                    ctor_type = rt.elab().m.st().instantiate1(body, names.any_expr);
                } else {
                    ctor_type = body;
                }
            }
            _ => {
                if is_lc_erased(&rt.elab().m, &names, ctor_type) {
                    return Ok(Some(names.erased_expr));
                }
                return Ok(None);
            }
        }
    }
    match rt.elab().m.st_ref().get(ctor_type) {
        E::Pi(_, _, d, _) => Ok(Some(d)),
        _ => {
            if is_lc_erased(&rt.elab().m, &names, ctor_type) {
                Ok(Some(names.erased_expr))
            } else {
                Ok(None)
            }
        }
    }
}

lean_rt::prim! {
    fn lcnf_has_trivial_structure[C: Core](rt: H<C>) for lean_rt::overrides::LcnfHasTrivialStructure => (info_ext, decl_name, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Opt<LcnfTrivialStructureInfo>>> {
        if is_runtime_builtin_lean_name(decl_name.borrow()) {
            return Ok(Obj::<EstOut<Any, Any, Opt<LcnfTrivialStructureInfo>>>::ok(Obj::none()));
        }
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        let native_name = syntax::native_name_ref(&mut rt.host, decl_name.borrow());
        if let Some(opt) = has_trivial_structure_in_ext(rt, info_ext.erase(), checked_env, decl_name.borrow(), native_name)? {
            return Ok(Obj::<EstOut<Any, Any, Opt<LcnfTrivialStructureInfo>>>::ok(opt));
        }
        rt.fallback_fn((info_ext, decl_name, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_get_other_decl_base_type[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetOtherDeclBaseType => (decl_name, us, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, lean::Expr>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        let native_name = syntax::native_name_ref(&mut rt.host, decl_name.borrow());
        let mut lvls: SmallVec<[Level; 4]> = SmallVec::new();
        for l in us.borrow().iter() {
            lvls.push(handles::to_level(&mut rt.host, l.erase())?);
        }
        if let Some(res) = get_other_decl_base_type_native(rt, checked_env, native_name, &lvls) {
            let out = boundary::lean_expr(&mut rt.host, res);
            return Ok(Obj::<EstOut<Any, Any, lean::Expr>>::ok(out));
        }
        rt.fallback_fn((decl_name, us, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_to_lcnf_type[C: Core](rt: H<C>) for lean_rt::overrides::LcnfToLcnfType => (ty, meta_ctx, meta_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, lean::Expr>> {
        let mctx_o = meta_ctx.to_owned(); let mst_o = meta_st.to_owned(); let cctx_o = core_ctx.to_owned(); let cst_o = core_st.to_owned();
        let mrefs = MetaRefs::of(&mctx_o, &mst_o, &cctx_o, &cst_o);
        if !mrefs.native(rt) {
            return rt.fallback_fn((ty, meta_ctx, meta_st, core_ctx, core_st, w));
        }
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        let is_module = checked_env.is_module();
        let closed = !terms::has_fvar(rt, ty.borrow())? && !terms::has_mvar(rt, ty.borrow())?;
        let memo_kind = if is_module { 1u8 } else { 0u8 };
        let memo_key = if closed && env::elaborates_natively(rt, checked_env) {
            let key = (
                rt.elab().module,
                checked_env.epoch(),
                checked_env.scope(),
                rt.elab().m.find_revision().1,
                checked_env.exporting(),
            );
            if let Some(hit) = env::expr_type_memo_get(rt, key, ty.borrow().erase(), memo_kind) {
                if let Ok(out) = hit.downcast::<lean::Expr>() {
                    return Ok(Obj::<EstOut<Any, Any, lean::Expr>>::ok(out));
                }
            }
            Some(key)
        } else {
            None
        };
        let old = mrefs.enter(rt)?;
        let e = match boundary::to_expr_here(rt, ty.borrow()) {
            Ok(e) => e,
            Err(err) => return boundary::abort(rt, old, err),
        };
        let computed = to_lcnf_type_full(&mut rt.elab().m, e, is_module);
        if let Some(res) = computed {
            boundary::leave(rt, old, &[res])?;
            let out = boundary::lean_expr(&mut rt.host, res);
            if memo_key.is_some() {
                env::expr_type_memo_insert(rt, ty.borrow().erase(), memo_kind, out.borrow().erase());
            }
            Ok(Obj::<EstOut<Any, Any, lean::Expr>>::ok(out))
        } else {
            boundary::leave(rt, old, &[])?;
            rt.fallback_fn((ty, meta_ctx, meta_st, core_ctx, core_st, w))
        }
    }
}

lean_rt::prim! {
    fn lcnf_to_mono_type[C: Core](rt: H<C>) for lean_rt::overrides::LcnfToMonoType => (ty, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, lean::Expr>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((ty, core_ctx, core_st, w));
        }
        let memo_key = (
            rt.elab().module,
            checked_env.epoch(),
            checked_env.scope(),
            rt.elab().m.find_revision().1,
            checked_env.exporting(),
        );
        if let Some(hit) = env::expr_type_memo_get(rt, memo_key, ty.borrow().erase(), 2) {
            if let Ok(out) = hit.downcast::<lean::Expr>() {
                return Ok(Obj::<EstOut<Any, Any, lean::Expr>>::ok(out));
            }
        }
        let triv_ext = env::compiler::trivial_struct_ext(rt)?;
        let e = boundary::to_expr_here(rt, ty.borrow())?;
        let names = LcnfTypeNames::new(&mut rt.elab().m);
        if let Some(res) = to_mono_type_native(rt, checked_env, triv_ext, &names, e)? {
            let out = boundary::lean_expr(&mut rt.host, res);
            env::expr_type_memo_insert(rt, ty.borrow().erase(), 2, out.borrow().erase());
            return Ok(Obj::<EstOut<Any, Any, lean::Expr>>::ok(out));
        }
        rt.fallback_fn((ty, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_get_other_decl_mono_type[C: Core](rt: H<C>) for lean_rt::overrides::LcnfGetOtherDeclMonoType => (decl_name, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, lean::Expr>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        let ext = env::compiler::mono_type_ext(rt)?;
        if let Some(opt) = env::map_decl_ext_find(rt, ext, checked_env, decl_name.borrow().erase())?
            && !opt.borrow().is_scalar()
        {
            let ty = opt.borrow().field(0).downcast::<lean::Expr>().map_err(lean_rt::interp::Trap)?;
            return Ok(Obj::<EstOut<Any, Any, lean::Expr>>::ok(ty.to_owned()));
        }
        rt.fallback_fn((decl_name, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_infer_proj_type[C: Core](rt: H<C>) for lean_rt::overrides::LcnfInferProjType => (struct_name, idx, s, lctx, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, lean::Expr>> {
        if c_ctx.phase() <= 1
            && lcnf::is_phm_empty(lctx.fvar_id_to_decl())
            && let Some(idx_u) = idx.borrow().to_machine::<usize>()
            && let Some(s_ty) = lcnf::pure_lctx_fvar_type(rt, c_st, s.borrow())
        {
            let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
            let checked_env = Env::resolve(rt, env_obj.borrow())?;
            if let Some(res) = infer_proj_type_native(rt, checked_env, s_ty.borrow(), idx_u, c_ctx.phase() != 0)? {
                let out = boundary::lean_expr(&mut rt.host, res);
                return Ok(Obj::<EstOut<Any, Any, lean::Expr>>::ok(out));
            }
        }
        rt.fallback_fn((struct_name, idx, s, lctx, c_ctx, c_st, core_ctx, core_st, w))
    }
}

lean_rt::prim! {
    fn lcnf_simp_inline_proj_inst[C: Core](rt: H<C>) for lean_rt::overrides::LcnfSimpInlineProjInst => (e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Opt<Prod<Array<LcnfCodeDecl>, lean::Name>>>> {
        let none_ok = || Obj::<EstOut<Any, Any, Opt<Prod<Array<LcnfCodeDecl>, lean::Name>>>>::ok(Obj::none());
        let LcnfLetValueView::Proj(p) = e.borrow().view() else {
            return Ok(none_ok());
        };
        let Some(idx_u) = p.idx().to_machine::<usize>() else {
            return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
        };
        // Fast reject FIRST: if `p.struct_()` is not a let-decl whose `.proj` chain reaches `.const`,
        // `visit` will fail without side effects (assuming `s` is in lctx).
        let s_ty = match lcnf::pure_proj_inst_start_type_if_const(rt, c_st, p.struct_()) {
            Some(Some(ty)) => ty,
            Some(None) => return Ok(none_ok()),
            None => {
                // `p.struct_()` is not a let-decl; check if it is in lctx (param/funDecl) -> definitely returns none.
                if lcnf::pure_lctx_fvar_type(rt, c_st, p.struct_()).is_some() {
                    return Ok(none_ok());
                }
                return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
            }
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        let Some(s_head_const) = expr_head_const_lean(rt, s_ty.borrow())? else {
            return Ok(none_ok());
        };
        match env::is_class_in_env(rt, env_obj.borrow(), s_head_const.borrow())? {
            Some(false) => return Ok(none_ok()),
            Some(true) => {}
            None => return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w)),
        }
        let phase = c_ctx.phase();
        if phase != 0 {
            return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
        }
        let Some(e_ty) = infer_proj_type_native(rt, checked_env, s_ty.borrow(), idx_u, false)? else {
            return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
        };
        if let Some(e_head) = rt.elab().m.st_ref().head_const(e_ty) {
            let e_head_lean = syntax::lean_name_owned(&mut rt.host, e_head);
            match env::is_class_in_env(rt, env_obj.borrow(), e_head_lean.borrow())? {
                Some(true) => return Ok(none_ok()),
                Some(false) => {}
                None => return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w)),
            }
        }
        // Full native `visit` + `visitCode` loop (mirrors `Lean.Compiler.LCNF.Simp.inlineProjInst?`):
        // `projs` is stored as a stack (top = innermost projection to apply next, matching Lean's `i :: projs`).
        let mut projs: smallvec::SmallVec<[usize; 4]> = smallvec::smallvec![idx_u];
        let mut cur_fv = p.struct_().to_owned();
        let mut decls: Vec<Obj<LcnfCodeDecl>> = Vec::new();
        loop {
            let Some((decl_name, us, args)) = lcnf::pure_follow_proj_chain_to_const(rt, c_st, cur_fv.borrow(), &mut projs) else {
                if !decls.is_empty() {
                    lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                }
                return Ok(none_ok());
            };
            match env::ctor_num_params_in_env(rt, env_obj.borrow(), decl_name.borrow())? {
                Some(Some(num_params)) => {
                    let Some(proj_i) = projs.pop() else {
                        if !decls.is_empty() {
                            lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                        }
                        return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                    };
                    let arg_idx = num_params + proj_i;
                    if arg_idx >= args.borrow().len() {
                        if !decls.is_empty() {
                            lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                        }
                        return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                    }
                    let next_fv = match args.borrow().get(arg_idx).unwrap().view() {
                        lean::LcnfArgView::Fvar(fv) => fv.fvar_id().to_owned(),
                        lean::LcnfArgView::Erased | lean::LcnfArgView::Type(_) => {
                            let Some(aux_decl) = lcnf::mk_let_decl_erased_pure(rt, c_st, core_st)? else {
                                if !decls.is_empty() {
                                    lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                                }
                                return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                            };
                            let fv = aux_decl.borrow().fvar_id().to_owned();
                            decls.push(Obj::<LcnfCodeDecl>::let_(aux_decl));
                            fv
                        }
                    };
                    if projs.is_empty() {
                        let out = Obj::<Prod<Array<LcnfCodeDecl>, lean::Name>>::pair(
                            Obj::array_of(decls.into_iter()),
                            next_fv,
                        );
                        return Ok(Obj::<EstOut<Any, Any, Opt<Prod<Array<LcnfCodeDecl>, lean::Name>>>>::ok(
                            Obj::some(out),
                        ));
                    }
                    cur_fv = next_fv;
                }
                Some(None) => {
                    let Some(decl_opt) = env::compiler::lookup_base_decl_in_env(rt, env_obj.borrow(), decl_name.borrow())? else {
                        if !decls.is_empty() {
                            lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                        }
                        return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                    };
                    let Some(decl) = decl_opt.borrow().get() else {
                        if !decls.is_empty() {
                            lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                        }
                        return Ok(none_ok());
                    };
                    let lean::LcnfDeclValueView::Code(code_wrap) = decl.value().view() else {
                        if !decls.is_empty() {
                            lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                        }
                        return Ok(none_ok());
                    };
                    let sig = decl.to_signature();
                    if decl.recursive() || sig.params().len() != args.borrow().len() {
                        if !decls.is_empty() {
                            lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                        }
                        return Ok(none_ok());
                    }
                    let Some(reduced) = lcnf::beta_reduce_inline_proj(
                        rt,
                        sig.params(),
                        code_wrap.code(),
                        args.borrow(),
                        sig.level_params(),
                        us.borrow(),
                        s_st,
                        c_st,
                        core_st,
                    )? else {
                        if !decls.is_empty() {
                            lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                        }
                        return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                    };
                    // `visitCode`: collect leading `.let` and `.fun` until `.return fvarId`.
                    let mut code_cur = reduced.borrow();
                    let ret_fv = loop {
                        match code_cur.view() {
                            lean::LcnfCodeView::Let(x) => {
                                decls.push(Obj::<LcnfCodeDecl>::let_(x.decl().to_owned()));
                                code_cur = x.k();
                            }
                            lean::LcnfCodeView::Fun(x) => {
                                decls.push(Obj::<LcnfCodeDecl>::fun(x.decl().to_owned()));
                                code_cur = x.k();
                            }
                            lean::LcnfCodeView::Return(r) => break Some(r.fvar_id().to_owned()),
                            _ => {
                                lcnf::erase_pure_code_and_decls(rt, Some(code_cur), &decls, c_st)?;
                                break None;
                            }
                        }
                    };
                    let Some(next_fv) = ret_fv else {
                        return Ok(none_ok());
                    };
                    cur_fv = next_fv;
                }
                None => {
                    if !decls.is_empty() {
                        lcnf::erase_pure_code_and_decls(rt, None, &decls, c_st)?;
                    }
                    return rt.fallback_fn((e, s_ctx, s_st, d_ctx, c_ctx, c_st, core_ctx, core_st, w));
                }
            }
        }
    }
}

pub(super) fn expr_head_const_lean<C: Core>(rt: &mut Rt<H<C>>, mut e: Ref<'_, lean::Expr>) -> R<Option<Obj<lean::Name>>> {
    loop {
        match e.view(rt)? {
            lean::ExprView::App(a) => e = a.fn_(rt)?,
            lean::ExprView::Const(c) => return Ok(Some(c.decl_name(rt)?.to_owned())),
            lean::ExprView::Mdata(m) => e = m.expr(rt)?,
            _ => return Ok(None),
        }
    }
}


lean_rt::prim! {
    /// Fast native rejection for `Lean.Compiler.LCNF.shouldGenerateCode`:
    /// handles theorems, inductives, type-formers, propositions, recursors, and quotients
    /// directly without spinning up a `MetaM.run'` session.
    fn lcnf_should_generate_code[C: Core](rt: H<C>) for lean_rt::overrides::LcnfShouldGenerateCode => (decl_name, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Any>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl_name, core_ctx, core_st, w));
        }
        let native_name = syntax::native_name_ref(&mut rt.host, decl_name.borrow());
        let exporting = checked_env.exporting();
        let old_exp = rt.elab().m.exporting();
        rt.elab().m.set_exporting(exporting);
        let found = rt.elab().m.find(native_name).map(|c| {
            let is_thm_or_ind = matches!(c.kind, ConstKind::Thm { .. } | ConstKind::Induct { .. });
            let is_rec_or_quot = matches!(c.kind, ConstKind::Rec { .. } | ConstKind::Quot { .. });
            (c.ty, is_thm_or_ind, is_rec_or_quot)
        });
        let Some((ty, is_thm_or_ind, is_rec_or_quot)) = found else {
            rt.elab().m.set_exporting(old_exp);
            return rt.fallback_fn((decl_name, core_ctx, core_st, w));
        };
        if is_thm_or_ind {
            rt.elab().m.set_exporting(old_exp);
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)));
        }
        let old_lctx = rt.elab().m.lctx();
        rt.elab().m.set_lctx(Ctx(0));
        let irrelevant = rt.elab().m.with_transparency(Transparency::Default, |m| {
            if let Ok(true) = m.is_prop(ty) {
                return Some(true);
            }
            match type_former_level(m, ty) {
                Some(Some(_)) => Some(true),
                Some(None) => Some(false),
                None => None,
            }
        });
        rt.elab().m.set_lctx(old_lctx);
        rt.elab().m.set_exporting(old_exp);
        match irrelevant {
            Some(true) => return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0))),
            Some(false) if is_rec_or_quot => {
                return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)));
            }
            _ => {}
        }
        rt.fallback_fn((decl_name, core_ctx, core_st, w))
    }
}

pub(super) fn to_mono_type_lean<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    triv_ext: Ref<'_>,
    memo_key: (Name, usize, usize, crate::meta::FindRevision, bool),
    ty: Ref<'_, lean::Expr>,
) -> R<Option<Obj<lean::Expr>>> {
    if let Some(hit) = env::expr_type_memo_get(rt, memo_key, ty.erase(), 2) {
        if let Ok(out) = hit.downcast::<lean::Expr>() {
            return Ok(Some(out));
        }
    }
    let e = boundary::to_expr_here(rt, ty)?;
    let names = LcnfTypeNames::new(&mut rt.elab().m);
    if let Some(res) = to_mono_type_native(rt, checked_env, triv_ext, &names, e)? {
        let out = boundary::lean_expr(&mut rt.host, res);
        env::expr_type_memo_insert(rt, ty.erase(), 2, out.borrow().erase());
        return Ok(Some(out));
    }
    Ok(None)
}

pub(super) type StructCtorMonoFields = std::rc::Rc<(Obj<lean::Name>, Vec<(Obj<lean::Name>, Obj<lean::Expr>)>)>;

/// Cached `(ctor_name, [(field_name, field_mono_type)])` for single-constructor structures,
/// matching `Lean.Compiler.LCNF.StructProjCases.mkFieldParamsForCtorType`.
pub(super) fn struct_ctor_mono_fields<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    triv_ext: Ref<'_>,
    memo_key: (Name, usize, usize, crate::meta::FindRevision, bool),
    type_name_lean: Ref<'_, lean::Name>,
) -> R<Option<StructCtorMonoFields>> {
    let type_name = syntax::native_name_ref(&mut rt.host, type_name_lean);
    if let Some(hit) = env::struct_ctor_fields_get(rt, memo_key, type_name) {
        return Ok(Some(hit));
    }
    let exporting = checked_env.exporting();
    let old_exp = rt.elab().m.exporting();
    rt.elab().m.set_exporting(exporting);
    let ctor_lookup = match rt.elab().m.find(type_name) {
        Some(info) => match &info.kind {
            ConstKind::Induct { ctors, .. } if ctors.len() == 1 => {
                let ctor_name = ctors[0];
                match rt.elab().m.find(ctor_name) {
                    Some(cinfo) => match &cinfo.kind {
                        ConstKind::Ctor { nparams, nfields, .. } => {
                            Some((ctor_name, *nparams as usize, *nfields as usize))
                        }
                        _ => None,
                    },
                    None => None,
                }
            }
            _ => None,
        },
        None => None,
    };
    rt.elab().m.set_exporting(old_exp);
    let Some((ctor_name, num_params, num_fields)) = ctor_lookup else {
        return Ok(None);
    };
    let Some(lcnf_ty) = get_other_decl_base_type_native(rt, checked_env, ctor_name, &[]) else {
        return Ok(None);
    };
    let names = LcnfTypeNames::new(&mut rt.elab().m);
    let Some(mut mono_ty) = to_mono_type_native(rt, checked_env, triv_ext, &names, lcnf_ty)? else {
        return Ok(None);
    };
    for _ in 0..num_params {
        match rt.elab().m.st_ref().get(mono_ty) {
            E::Pi(_, _, _, body) => mono_ty = body,
            _ => return Ok(None),
        }
    }
    let mut fields_native: Vec<(Name, Expr)> = Vec::with_capacity(num_fields);
    for _ in 0..num_fields {
        match rt.elab().m.st_ref().get(mono_ty) {
            E::Pi(bn, _, field_ty, body) => {
                fields_native.push((bn, field_ty));
                mono_ty = body;
            }
            _ => return Ok(None),
        }
    }
    let ctor_name_lean = syntax::lean_name_owned(&mut rt.host, ctor_name);
    let mut fields = Vec::with_capacity(num_fields);
    for (bn, field_ty) in fields_native {
        let bn_lean = syntax::lean_name_owned(&mut rt.host, bn);
        let ty_lean = boundary::lean_expr(&mut rt.host, field_ty);
        fields.push((bn_lean, ty_lean));
    }
    let entry = std::rc::Rc::new((ctor_name_lean, fields));
    env::struct_ctor_fields_insert(rt, type_name, entry.clone());
    Ok(Some(entry))
}

/// Computes `toMonoType (getParamTypes (instantiateForall ctorType args[..num_params]))[field_idx]`
/// natively for `ToImpureType.toImpureType` on trivial impure structures.
pub(super) fn trivial_impure_field_mono_type<C: Core>(
    rt: &mut Rt<H<C>>,
    checked_env: Env<'_>,
    triv_ext: Ref<'_>,
    ctor_name_lean: Ref<'_, lean::Name>,
    num_params: usize,
    field_idx: usize,
    args_lean: &[Obj<lean::Expr>],
) -> R<Option<Obj<lean::Expr>>> {
    let ctor_name = syntax::native_name_ref(&mut rt.host, ctor_name_lean);
    let Some(mut ctor_ty) = get_other_decl_base_type_native(rt, checked_env, ctor_name, &[]) else {
        return Ok(None);
    };
    let end = num_params.min(args_lean.len());
    let mut native_args: SmallVec<[Expr; 6]> = SmallVec::with_capacity(end);
    for a in &args_lean[..end] {
        native_args.push(boundary::to_expr_here(rt, a.borrow())?);
    }
    for &arg in &native_args {
        let hb = head_beta(&mut rt.elab().m, ctor_ty);
        let E::Pi(_, _, _, b) = rt.elab().m.st_ref().get(hb) else {
            return Ok(None);
        };
        ctor_ty = rt.elab().m.st().instantiate1(b, arg);
    }
    let mut cur = ctor_ty;
    let mut idx = 0usize;
    while let E::Pi(_, _, d, b) = rt.elab().m.st_ref().get(cur) {
        if idx == field_idx {
            let names = LcnfTypeNames::new(&mut rt.elab().m);
            let Some(mono) = to_mono_type_native(rt, checked_env, triv_ext, &names, d)? else {
                return Ok(None);
            };
            return Ok(Some(boundary::lean_expr(&mut rt.host, mono)));
        }
        idx += 1;
        cur = b;
    }
    Ok(None)
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(lcnf_should_generate_code::<C>());
    rt.over_sig(lcnf_has_trivial_structure::<C>());
    rt.over_sig(lcnf_get_other_decl_base_type::<C>());
    rt.over_sig(lcnf_to_lcnf_type::<C>());
    rt.over_sig(lcnf_to_mono_type::<C>());
    rt.over_sig(lcnf_get_other_decl_mono_type::<C>());
    rt.over_sig(lcnf_infer_proj_type::<C>());
    rt.over_sig(lcnf_simp_inline_proj_inst::<C>());
}
