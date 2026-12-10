#![forbid(unsafe_code)]

//! Native ports of `Lean.Compiler.LCNF.StructProjCases.visitDecl` and
//! `Lean.Compiler.LCNF.Decl.toMono`.

use crate::core::Core;
use crate::env::Kind as ConstKind;
use crate::meta::FindRevision;
use crate::name::Name as NativeName;
use lean_rt::interp::{R, Rt};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, List, Nat, Opt, StRef};
use lean_rt::views::{
    CompilerMState, CoreContext, CoreState, EstOut, EstOutView, Expr, ExprView, FVarId, LcnfAlt, LcnfAltView,
    LcnfArg, LcnfArgView, LcnfCases, LcnfCode, LcnfCodeView, LcnfCompilerContext, LcnfDecl,
    LcnfDeclValue, LcnfDeclValueView, LcnfFunDecl, LcnfLetDecl, LcnfLetValue, LcnfLetValueView,
    LcnfLitValue, LcnfParam, LcnfSignature, Name, NameView,
};
use lean_rt::interp::Trap;
use super::lend::Lend as _;
use smallvec::SmallVec;

use super::env::{self, Env};
use super::lcnf_simp::{FVarMap, SimpOverlay};
use super::{lcnf_types, syntax, terms, MetaHost};

type H<C> = MetaHost<C>;
type MemoKey = (NativeName, usize, usize, FindRevision, bool);

enum MonoErr {
    Bail,
    Trap(Trap),
}

impl From<Trap> for MonoErr {
    fn from(t: Trap) -> Self {
        MonoErr::Trap(t)
    }
}

type MonoR<T> = Result<T, MonoErr>;

#[inline]
fn mk_name_1(a: &str) -> Obj<Name> {
    Obj::<Name>::of_str(a)
}

#[inline]
fn mk_name_2(a: &str, b: &str) -> Obj<Name> {
    Obj::<Name>::str(Obj::<Name>::of_str(a), Obj::string_of(b))
}

#[inline]
fn is_name_1(n: Ref<'_, Name>, a: &str) -> bool {
    match n.view() {
        NameView::Str(s) => matches!(s.pre().view(), NameView::Anonymous) && s.str().bytes() == a.as_bytes(),
        _ => false,
    }
}

#[inline]
fn is_name_2(n: Ref<'_, Name>, a: &str, b: &str) -> bool {
    match n.view() {
        NameView::Str(s) => s.str().bytes() == b.as_bytes() && is_name_1(s.pre(), a),
        _ => false,
    }
}

#[inline]
fn is_erased_expr_lean<C: Core>(rt: &mut Rt<H<C>>, e: Ref<'_, Expr>) -> R<bool> {
    match e.view(rt)? {
        ExprView::Const(c) => Ok(is_name_1(c.decl_name(rt)?, "lcErased")),
        _ => Ok(false),
    }
}

/// Native port of `Lean.Compiler.LCNF.isTypeFormerType`.
fn is_type_former_type_lean<C: Core>(rt: &mut Rt<H<C>>, mut ty: Obj<Expr>) -> R<bool> {
    loop {
        match ty.borrow().view(rt)? {
            ExprView::Sort(_) => return Ok(true),
            ExprView::ForallE(f) => {
                ty = f.body(rt)?.to_owned();
            }
            ExprView::App(_) => {
                let mut head = ty.borrow();
                while let ExprView::App(a) = head.view(rt)? {
                    head = a.fn_(rt)?;
                }
                if !matches!(head.view(rt)?, ExprView::Lam(_)) {
                    return Ok(false);
                }
                let next = terms::head_beta(rt, ty.clone())?;
                if next.borrow().same(ty.borrow()) {
                    return Ok(false);
                }
                ty = next;
            }
            _ => return Ok(false),
        }
    }
}

// ---------------------------------------------------------------------------
// Pass 1: Lean.Compiler.LCNF.StructProjCases.visitDecl
// ---------------------------------------------------------------------------

struct StructProjCasesCtx<'e> {
    overlay: SimpOverlay,
    checked_env: Env<'e>,
    triv_ext: Ref<'static>,
    memo_key: MemoKey,
    proj_map: FVarMap<SmallVec<[Obj<FVarId>; 6]>>,
    fvar_map: FVarMap<Obj<FVarId>>,
}

impl<'e> StructProjCasesCtx<'e> {
    #[inline]
    fn remap_fvar(&self, fv: Ref<'_, FVarId>) -> Obj<FVarId> {
        if self.fvar_map.is_empty() {
            return fv.to_owned();
        }
        self.fvar_map.get(fv).cloned().unwrap_or_else(|| fv.to_owned())
    }

    fn visit_arg(&self, arg: Ref<'_, LcnfArg>) -> Obj<LcnfArg> {
        match arg.view() {
            LcnfArgView::Fvar(f) => {
                let fv = f.fvar_id();
                let new_fv = self.remap_fvar(fv);
                if new_fv.borrow().same(fv) {
                    arg.to_owned()
                } else {
                    Obj::<LcnfArg>::fvar(new_fv)
                }
            }
            LcnfArgView::Erased | LcnfArgView::Type(_) => arg.to_owned(),
        }
    }

    fn visit_args(&self, args: Ref<'_, Array<LcnfArg>>) -> Obj<Array<LcnfArg>> {
        if self.fvar_map.is_empty() || args.is_empty() {
            return args.to_owned();
        }
        let n = args.len();
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(n);
        for a in args.iter() {
            let na = self.visit_arg(a);
            if !na.borrow().same(a) {
                changed = true;
            }
            out.push(na);
        }
        if !changed {
            args.to_owned()
        } else {
            Obj::array_of((out).into_iter())
        }
    }

    fn visit_let_value(&self, val: Ref<'_, LcnfLetValue>) -> MonoR<Obj<LcnfLetValue>> {
        match val.view() {
            LcnfLetValueView::Const(c) => {
                let args = c.args();
                let new_args = self.visit_args(args);
                if new_args.borrow().same(args) {
                    Ok(val.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::const_(
                        c.decl_name().to_owned(),
                        c.us().to_owned(),
                        new_args,
                    ))
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let fv = f.fvar_id();
                let new_fv = self.remap_fvar(fv);
                let args = f.args();
                let new_args = self.visit_args(args);
                if new_fv.borrow().same(fv) && new_args.borrow().same(args) {
                    Ok(val.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::fvar(new_fv, new_args))
                }
            }
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(val.to_owned()),
            _ => Err(MonoErr::Bail),
        }
    }

    fn visit_code<C: Core>(&mut self, rt: &mut Rt<H<C>>, code: Ref<'_, LcnfCode>) -> MonoR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let decl = c.decl();
                let k = c.k();
                if let LcnfLetValueView::Proj(p) = decl.value().view() {
                    let type_name = p.type_name();
                    let Some(idx) = p.idx().to_machine::<usize>() else {
                        return Err(MonoErr::Bail);
                    };
                    let base_orig = p.struct_();
                    self.overlay.erase_let_id(decl.fvar_id());
                    let base = self.remap_fvar(base_orig);
                    if let Some(proj_vars) = self.proj_map.get(base.borrow()) {
                        let Some(target) = proj_vars.get(idx).cloned() else {
                            return Err(MonoErr::Bail);
                        };
                        self.fvar_map.insert(decl.fvar_id().to_owned(), target);
                        return self.visit_code(rt, k);
                    }
                    let Some(fields_rc) = lcnf_types::struct_ctor_mono_fields(
                        rt,
                        self.checked_env,
                        self.triv_ext,
                        self.memo_key,
                        type_name,
                    )? else {
                        return Err(MonoErr::Bail);
                    };
                    let (ctor_name, fields) = &*fields_rc;
                    if idx >= fields.len() {
                        return Err(MonoErr::Bail);
                    }
                    let mut params: SmallVec<[Obj<LcnfParam>; 6]> = SmallVec::with_capacity(fields.len());
                    let mut fvars: SmallVec<[Obj<FVarId>; 6]> = SmallVec::with_capacity(fields.len());
                    for (bn, ty) in fields {
                        let param = self.overlay.mk_param(bn.clone(), ty.clone(), false);
                        fvars.push(param.borrow().fvar_id().to_owned());
                        params.push(param);
                    }
                    let target = fvars[idx].clone();
                    self.proj_map.insert(base.clone(), fvars);
                    self.fvar_map.insert(decl.fvar_id().to_owned(), target);
                    let new_k = self.visit_code(rt, k)?;
                    self.proj_map.remove(base.borrow());
                    let Some(k_ty) = self.overlay.code_infer_type_lean(rt, new_k.borrow())? else {
                        return Err(MonoErr::Bail);
                    };
                    let Some(result_type) = lcnf_types::to_mono_type_lean(
                        rt,
                        self.checked_env,
                        self.triv_ext,
                        self.memo_key,
                        k_ty.borrow(),
                    )? else {
                        return Err(MonoErr::Bail);
                    };
                    let alt = Obj::<LcnfAlt>::alt(ctor_name.clone(), Obj::array_of((params).into_iter()), new_k);
                    let cases = Obj::<LcnfCases>::new(
                        type_name.to_owned(),
                        result_type,
                        base,
                        Obj::array_of(([alt]).into_iter()),
                    );
                    Ok(Obj::<LcnfCode>::cases(cases))
                } else {
                    let new_val = self.visit_let_value(decl.value())?;
                    let new_decl = if new_val.borrow().same(decl.value()) {
                        decl.to_owned()
                    } else {
                        let d = Obj::<LcnfLetDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            decl.type_().to_owned(),
                            new_val,
                        );
                        self.overlay.add_let_update(d.clone());
                        d
                    };
                    let new_k = self.visit_code(rt, k)?;
                    if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::let_(new_decl, new_k))
                    }
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_val = self.visit_code(rt, decl.value())?;
                let new_decl = if new_val.borrow().same(decl.value()) {
                    decl.to_owned()
                } else {
                    let d = Obj::<LcnfFunDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.params().to_owned(),
                        decl.type_().to_owned(),
                        new_val,
                    );
                    self.overlay.add_fun_update(d.clone());
                    d
                };
                let new_k = self.visit_code(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::fun(new_decl, new_k))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_val = self.visit_code(rt, decl.value())?;
                let new_decl = if new_val.borrow().same(decl.value()) {
                    decl.to_owned()
                } else {
                    let d = Obj::<LcnfFunDecl>::new(
                        decl.fvar_id().to_owned(),
                        decl.binder_name().to_owned(),
                        decl.params().to_owned(),
                        decl.type_().to_owned(),
                        new_val,
                    );
                    self.overlay.add_fun_update(d.clone());
                    d
                };
                let new_k = self.visit_code(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jp(new_decl, new_k))
                }
            }
            LcnfCodeView::Jmp(j) => {
                let fv = j.fvar_id();
                let new_fv = self.remap_fvar(fv);
                let args = j.args();
                let new_args = self.visit_args(args);
                if new_fv.borrow().same(fv) && new_args.borrow().same(args) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jmp(new_fv, new_args))
                }
            }
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                let discr_orig = cases.discr();
                let discr = self.remap_fvar(discr_orig);
                let alts = cases.alts();
                if alts.len() == 1 {
                    if let LcnfAltView::Alt(a) = alts.get(0).unwrap().view() {
                        let params = a.params();
                        let k = a.code();
                        if let Some(proj_vars) = self.proj_map.get(discr.borrow()).cloned() {
                            if proj_vars.len() != params.len() {
                                return Err(MonoErr::Bail);
                            }
                            for (p, pv) in params.iter().zip(proj_vars.into_iter()) {
                                self.fvar_map.insert(p.fvar_id().to_owned(), pv);
                                self.overlay.erase_param_id(p.fvar_id());
                            }
                            return self.visit_code(rt, k);
                        } else {
                            let fvars: SmallVec<[Obj<FVarId>; 6]> =
                                params.iter().map(|p| p.fvar_id().to_owned()).collect();
                            self.proj_map.insert(discr.clone(), fvars);
                            let new_k = self.visit_code(rt, k)?;
                            self.proj_map.remove(discr.borrow());
                            if discr.borrow().same(discr_orig) && new_k.borrow().same(k) {
                                return Ok(code.to_owned());
                            }
                            let alt = Obj::<LcnfAlt>::alt(
                                a.ctor_name().to_owned(),
                                params.to_owned(),
                                new_k,
                            );
                            let nc = Obj::<LcnfCases>::new(
                                cases.type_name().to_owned(),
                                cases.result_type().to_owned(),
                                discr,
                                Obj::array_of(([alt]).into_iter()),
                            );
                            return Ok(Obj::<LcnfCode>::cases(nc));
                        }
                    }
                }
                let mut changed = !discr.borrow().same(discr_orig);
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(alts.len());
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let nk = self.visit_code(rt, a.code())?;
                            if nk.borrow().same(a.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    a.params().to_owned(),
                                    nk,
                                ));
                            }
                        }
                        LcnfAltView::Default(d) => {
                            let nk = self.visit_code(rt, d.code())?;
                            if nk.borrow().same(d.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
                    }
                }
                if !changed {
                    Ok(code.to_owned())
                } else {
                    let nc = Obj::<LcnfCases>::new(
                        cases.type_name().to_owned(),
                        cases.result_type().to_owned(),
                        discr,
                        Obj::array_of((new_alts).into_iter()),
                    );
                    Ok(Obj::<LcnfCode>::cases(nc))
                }
            }
            LcnfCodeView::Return(r) => {
                let fv = r.fvar_id();
                let new_fv = self.remap_fvar(fv);
                if new_fv.borrow().same(fv) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::return_(new_fv))
                }
            }
            LcnfCodeView::Unreach(_) => Ok(code.to_owned()),
            _ => Err(MonoErr::Bail),
        }
    }
}

lean_rt::prim! {
    fn lcnf_struct_proj_cases_visit_decl[C: Core](rt: H<C>) for lean_rt::overrides::LcnfStructProjCasesVisitDecl => (decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let code_obj = match decl.borrow().value().view() {
            LcnfDeclValueView::Code(c) => c.code().to_owned(),
            LcnfDeclValueView::Extern(_) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl)),
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        let triv_ext = env::compiler::trivial_struct_ext(rt)?;
        let memo_key = (
            rt.elab().module,
            checked_env.epoch(),
            checked_env.scope(),
            rt.elab().m.find_revision().1,
            checked_env.exporting(),
        );
        let Some(overlay) = SimpOverlay::from_state(rt, compiler_st, core_st) else { return rt.fallback_fn((decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w)); };
        let mut ctx = StructProjCasesCtx {
            overlay,
            checked_env,
            triv_ext,
            memo_key,
            proj_map: FVarMap::new(),
            fvar_map: FVarMap::new(),
        };
        let new_code = match ctx.visit_code(rt, code_obj.borrow()) {
            Ok(c) => c,
            Err(MonoErr::Bail) => {
                return rt.fallback_fn((decl, state_ref, compiler_ctx, compiler_st, core_ctx, core_st, w));
            }
            Err(MonoErr::Trap(t)) => return Err(t),
        };
        ctx.overlay.flush(rt, compiler_st, core_st)?;
        let out_decl = if new_code.borrow().same(code_obj.borrow()) {
            decl
        } else {
            let mut dm = decl.into_mut();
            dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
            dm.into_obj()
        };
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(out_decl))
    }
}

// ---------------------------------------------------------------------------
// Pass 2: Lean.Compiler.LCNF.Decl.toMono
// ---------------------------------------------------------------------------

struct ToMonoCtx<'e> {
    overlay: SimpOverlay,
    env_obj: Obj<Any>,
    checked_env: Env<'e>,
    triv_ext: Ref<'static>,
    memo_key: MemoKey,
    type_params: FVarMap<()>,
    bool_expr: Option<Obj<Expr>>,
    int_expr: Option<Obj<Expr>>,
}

impl<'e> ToMonoCtx<'e> {
    fn to_mono_type<C: Core>(&self, rt: &mut Rt<H<C>>, ty: Ref<'_, Expr>) -> MonoR<Obj<Expr>> {
        match lcnf_types::to_mono_type_lean(rt, self.checked_env, self.triv_ext, self.memo_key, ty)? {
            Some(e) => Ok(e),
            None => Err(MonoErr::Bail),
        }
    }

    fn bool_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.bool_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, mk_name_1("Bool"), Obj::list_of(std::iter::empty()))?;
        self.bool_expr = Some(e.clone());
        Ok(e)
    }

    fn int_expr<C: Core>(&mut self, rt: &mut Rt<H<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.int_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, mk_name_1("Int"), Obj::list_of(std::iter::empty()))?;
        self.int_expr = Some(e.clone());
        Ok(e)
    }

    fn has_trivial_structure<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        type_name_lean: Ref<'_, Name>,
    ) -> MonoR<Option<(Obj<Name>, usize, usize)>> {
        if lcnf_types::is_runtime_builtin_lean_name(type_name_lean) {
            return Ok(None);
        }
        let native_name = syntax::native_name_ref(&mut rt.host, type_name_lean);
        let Some(opt) = lcnf_types::has_trivial_structure_in_ext(
            rt,
            self.triv_ext,
            self.checked_env,
            type_name_lean,
            native_name,
        )? else {
            return Err(MonoErr::Bail);
        };
        let Some(info) = opt.borrow().get() else {
            return Ok(None);
        };
        let Some(num_params) = info.num_params().to_machine::<usize>() else {
            return Err(MonoErr::Bail);
        };
        let Some(field_idx) = info.field_idx().to_machine::<usize>() else {
            return Err(MonoErr::Bail);
        };
        Ok(Some((info.ctor_name().to_owned(), num_params, field_idx)))
    }

    fn has_implemented_by_cases_on<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        induct_name_lean: Ref<'_, Name>,
    ) -> R<bool> {
        let native_name = syntax::native_name_ref(&mut rt.host, induct_name_lean);
        if let Some(hit) = env::impl_by_cases_on_get(rt, native_name) {
            return Ok(hit);
        }
        let cases_on_name = Obj::<Name>::str(induct_name_lean.to_owned(), Obj::string_of("casesOn"));
        let opt = lean_rt::calls::lcnf_get_implemented_by(rt, self.env_obj.clone(), cases_on_name)?;
        let has = opt.borrow().get().is_some();
        env::impl_by_cases_on_insert(rt, native_name, has);
        Ok(has)
    }

    fn param_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        param: Ref<'_, LcnfParam>,
    ) -> MonoR<Obj<LcnfParam>> {
        let ty = param.type_();
        if is_type_former_type_lean(rt, ty.to_owned())? {
            self.type_params.insert(param.fvar_id().to_owned(), ());
        }
        let new_ty = self.to_mono_type(rt, ty)?;
        if new_ty.borrow().same(ty) {
            Ok(param.to_owned())
        } else {
            let p = Obj::<LcnfParam>::new(
                param.fvar_id().to_owned(),
                param.binder_name().to_owned(),
                new_ty,
                param.borrow(),
            );
            self.overlay.add_param_update(p.clone());
            Ok(p)
        }
    }

    fn params_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        params: Ref<'_, Array<LcnfParam>>,
    ) -> MonoR<Obj<Array<LcnfParam>>> {
        if params.is_empty() {
            return Ok(params.to_owned());
        }
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(params.len());
        for p in params.iter() {
            let np = self.param_to_mono(rt, p)?;
            if !np.borrow().same(p) {
                changed = true;
            }
            out.push(np);
        }
        if !changed {
            Ok(params.to_owned())
        } else {
            Ok(Obj::array_of((out).into_iter()))
        }
    }

    #[inline]
    fn arg_to_mono(&self, arg: Ref<'_, LcnfArg>) -> Obj<LcnfArg> {
        match arg.view() {
            LcnfArgView::Erased => arg.to_owned(),
            LcnfArgView::Type(_) => Obj::<LcnfArg>::erased(),
            LcnfArgView::Fvar(f) => {
                if !self.type_params.is_empty() && self.type_params.get(f.fvar_id()).is_some() {
                    Obj::<LcnfArg>::erased()
                } else {
                    arg.to_owned()
                }
            }
        }
    }

    fn args_to_mono(&self, args: Ref<'_, Array<LcnfArg>>) -> Obj<Array<LcnfArg>> {
        if args.is_empty() {
            return args.to_owned();
        }
        let mut changed = false;
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        for a in args.iter() {
            let na = self.arg_to_mono(a);
            if !na.borrow().same(a) {
                changed = true;
            }
            out.push(na);
        }
        if !changed {
            args.to_owned()
        } else {
            Obj::array_of((out).into_iter())
        }
    }

    fn args_to_mono_with_fn_type<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        args: Ref<'_, Array<LcnfArg>>,
        fn_ty: Ref<'_, Expr>,
    ) -> R<Obj<Array<LcnfArg>>> {
        let mut remaining: Option<Obj<Expr>> = Some(fn_ty.to_owned());
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        for a in args.iter() {
            let mono_arg = if let Some(rem) = remaining.take() {
                if let ExprView::ForallE(f) = rem.borrow().view(rt)? {
                    let dom = f.binder_type(rt)?;
                    let body = f.body(rt)?.to_owned();
                    let erased = is_erased_expr_lean(rt, dom)?;
                    remaining = Some(body);
                    if erased {
                        Obj::<LcnfArg>::erased()
                    } else {
                        self.arg_to_mono(a)
                    }
                } else {
                    self.arg_to_mono(a)
                }
            } else {
                self.arg_to_mono(a)
            };
            out.push(mono_arg);
        }
        Ok(Obj::array_of((out).into_iter()))
    }

    fn arg_to_let_value(arg: Ref<'_, LcnfArg>) -> Obj<LcnfLetValue> {
        match arg.view() {
            LcnfArgView::Fvar(f) => Obj::<LcnfLetValue>::fvar(f.fvar_id().to_owned(), Obj::array_of(std::iter::empty())),
            LcnfArgView::Erased | LcnfArgView::Type(_) => Obj::<LcnfLetValue>::erased(),
        }
    }

    fn let_value_to_mono<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        val: Ref<'_, LcnfLetValue>,
    ) -> MonoR<Obj<LcnfLetValue>> {
        match val.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(val.to_owned()),
            LcnfLetValueView::Const(c) => {
                let decl_name = c.decl_name();
                let args = c.args();
                if is_name_2(decl_name, "Quot", "mk") {
                    let Some(a2) = args.get(2) else {
                        return Err(MonoErr::Bail);
                    };
                    return Ok(Self::arg_to_let_value(a2));
                }
                if is_name_2(decl_name, "Quot", "lcInv") {
                    let Some(a2) = args.get(2) else {
                        return Err(MonoErr::Bail);
                    };
                    return match a2.view() {
                        LcnfArgView::Fvar(f) => {
                            let extra_len = args.len().saturating_sub(3);
                            let mut extra: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(extra_len);
                            for i in 3..args.len() {
                                extra.push(self.arg_to_mono(args.get(i).unwrap()));
                            }
                            Ok(Obj::<LcnfLetValue>::fvar(
                                f.fvar_id().to_owned(),
                                Obj::array_of((extra).into_iter()),
                            ))
                        }
                        LcnfArgView::Erased | LcnfArgView::Type(_) => Ok(Obj::<LcnfLetValue>::erased()),
                    };
                }
                if is_name_2(decl_name, "Nat", "zero") {
                    return Ok(Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(0))));
                }
                if is_name_2(decl_name, "Nat", "succ") {
                    return Err(MonoErr::Bail);
                }

                let native_name = syntax::native_name_ref(&mut rt.host, decl_name);
                let old_exp = rt.elab().m.exporting();
                rt.elab().m.set_exporting(self.checked_env.exporting());
                let ctor_info = match rt.elab().m.find(native_name) {
                    Some(info) => match &info.kind {
                        ConstKind::Ctor { induct, nparams, .. } => Some((*induct, *nparams as usize)),
                        _ => None,
                    },
                    None => None,
                };
                rt.elab().m.set_exporting(old_exp);

                if let Some((induct_native, num_params)) = ctor_info {
                    let induct_lean = syntax::lean_name_owned(&mut rt.host, induct_native);
                    if let Some((_, _, field_idx)) = self.has_trivial_structure(rt, induct_lean.borrow())? {
                        let Some(arg) = args.get(num_params + field_idx) else {
                            return Err(MonoErr::Bail);
                        };
                        let lv = Self::arg_to_let_value(arg);
                        return self.let_value_to_mono(rt, lv.borrow());
                    }
                    let field_count = args.len().saturating_sub(num_params);
                    let mut new_args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(num_params + field_count);
                    for _ in 0..num_params {
                        new_args.push(Obj::<LcnfArg>::erased());
                    }
                    for i in num_params..args.len() {
                        new_args.push(self.arg_to_mono(args.get(i).unwrap()));
                    }
                    return Ok(Obj::<LcnfLetValue>::const_(
                        decl_name.to_owned(),
                        Obj::list_of(std::iter::empty()),
                        Obj::array_of((new_args).into_iter()),
                    ));
                }

                let Some(mono_opt) = env::compiler::lookup_mono_decl_in_env(
                    rt,
                    self.env_obj.borrow(),
                    decl_name,
                )? else {
                    return Err(MonoErr::Bail);
                };
                let new_args = if let Some(mono_decl) = mono_opt.borrow().get() {
                    self.args_to_mono_with_fn_type(rt, args, mono_decl.to_signature().type_())?
                } else {
                    self.args_to_mono(args)
                };
                Ok(Obj::<LcnfLetValue>::const_(
                    decl_name.to_owned(),
                    Obj::list_of(std::iter::empty()),
                    new_args,
                ))
            }
            LcnfLetValueView::Fvar(f) => {
                let fv = f.fvar_id();
                if !self.type_params.is_empty() && self.type_params.get(fv).is_some() {
                    Ok(Obj::<LcnfLetValue>::erased())
                } else {
                    let new_args = self.args_to_mono(f.args());
                    if new_args.borrow().same(f.args()) {
                        Ok(val.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::fvar(fv.to_owned(), new_args))
                    }
                }
            }
            LcnfLetValueView::Proj(p) => {
                let fv = p.struct_();
                if !self.type_params.is_empty() && self.type_params.get(fv).is_some() {
                    return Ok(Obj::<LcnfLetValue>::erased());
                }
                if let Some((_, _, field_idx)) = self.has_trivial_structure(rt, p.type_name())? {
                    let Some(idx) = p.idx().to_machine::<usize>() else {
                        return Err(MonoErr::Bail);
                    };
                    if field_idx == idx {
                        Ok(Obj::<LcnfLetValue>::fvar(fv.to_owned(), Obj::array_of(std::iter::empty())))
                    } else {
                        Ok(Obj::<LcnfLetValue>::erased())
                    }
                } else {
                    Ok(val.to_owned())
                }
            }
            _ => Err(MonoErr::Bail),
        }
    }

    fn let_decl_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfLetDecl>,
    ) -> MonoR<Obj<LcnfLetDecl>> {
        let new_ty = self.to_mono_type(rt, decl.type_())?;
        let new_val = self.let_value_to_mono(rt, decl.value())?;
        if new_ty.borrow().same(decl.type_()) && new_val.borrow().same(decl.value()) {
            Ok(decl.to_owned())
        } else {
            let d = Obj::<LcnfLetDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                new_ty,
                new_val,
            );
            self.overlay.add_let_update(d.clone());
            Ok(d)
        }
    }

    fn fun_decl_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        decl: Ref<'_, LcnfFunDecl>,
    ) -> MonoR<Obj<LcnfFunDecl>> {
        let new_ty = self.to_mono_type(rt, decl.type_())?;
        let new_params = self.params_to_mono(rt, decl.params())?;
        let new_val = self.code_to_mono(rt, decl.value())?;
        if new_ty.borrow().same(decl.type_())
            && new_params.borrow().same(decl.params())
            && new_val.borrow().same(decl.value())
        {
            Ok(decl.to_owned())
        } else {
            let d = Obj::<LcnfFunDecl>::new(
                decl.fvar_id().to_owned(),
                decl.binder_name().to_owned(),
                new_params,
                new_ty,
                new_val,
            );
            self.overlay.add_fun_update(d.clone());
            Ok(d)
        }
    }

    fn erase_params(&mut self, ps: Ref<'_, Array<LcnfParam>>) {
        for p in ps.iter() {
            self.overlay.erase_param_id(p.fvar_id());
        }
    }

    fn cases_single_alt_let<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        c: Ref<'_, LcnfCases>,
        fn_name: Obj<Name>,
        extra_erased_arg: bool,
    ) -> MonoR<Obj<LcnfCode>> {
        let alts = c.alts();
        if alts.len() != 1 {
            return Err(MonoErr::Bail);
        }
        let LcnfAltView::Alt(a) = alts.get(0).unwrap().view() else {
            return Err(MonoErr::Bail);
        };
        let ps = a.params();
        let Some(p) = ps.get(0) else {
            return Err(MonoErr::Bail);
        };
        let p_fv = p.fvar_id().to_owned();
        let p_bn = p.binder_name().to_owned();
        self.erase_params(ps);
        let args = if extra_erased_arg {
            Obj::array_of(([Obj::<LcnfArg>::erased(), Obj::<LcnfArg>::fvar(c.discr().to_owned())]).into_iter())
        } else {
            Obj::array_of(([Obj::<LcnfArg>::fvar(c.discr().to_owned())]).into_iter())
        };
        let any_ty = self.overlay.any_expr(rt)?;
        let decl = Obj::<LcnfLetDecl>::new(
            p_fv,
            p_bn,
            any_ty,
            Obj::<LcnfLetValue>::const_(fn_name, Obj::list_of(std::iter::empty()), args),
        );
        self.overlay.add_let_fresh(decl.clone());
        let nk = self.code_to_mono(rt, a.code())?;
        Ok(Obj::<LcnfCode>::let_(decl, nk))
    }

    fn cases_nat_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        c: Ref<'_, LcnfCases>,
    ) -> MonoR<Obj<LcnfCode>> {
        let result_ty = self.to_mono_type(rt, c.result_type())?;
        let nat_ty = self.overlay.nat_expr(rt)?;
        let bool_ty = self.bool_expr(rt)?;
        let zero_decl = self.overlay.mk_let_decl(
            mk_name_1("zero"),
            nat_ty.clone(),
            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(0))),
        );
        let is_zero_decl = self.overlay.mk_let_decl(
            mk_name_1("isZero"),
            bool_ty,
            Obj::<LcnfLetValue>::const_(
                mk_name_2("Nat", "decEq"),
                Obj::list_of(std::iter::empty()),
                Obj::array_of(([
                    Obj::<LcnfArg>::fvar(c.discr().to_owned()),
                    Obj::<LcnfArg>::fvar(zero_decl.borrow().fvar_id().to_owned()),
                ]).into_iter()),
            ),
        );
        let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(c.alts().len());
        for alt in c.alts().iter() {
            match alt.view() {
                LcnfAltView::Default(d) => {
                    let nk = self.code_to_mono(rt, d.code())?;
                    new_alts.push(Obj::<LcnfAlt>::default(nk));
                }
                LcnfAltView::Alt(a) => {
                    let ps = a.params();
                    if is_name_2(a.ctor_name(), "Nat", "succ") {
                        let Some(p) = ps.get(0) else {
                            return Err(MonoErr::Bail);
                        };
                        let p_fv = p.fvar_id().to_owned();
                        let p_bn = p.binder_name().to_owned();
                        self.erase_params(ps);
                        let one_decl = self.overlay.mk_let_decl(
                            mk_name_1("one"),
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(1))),
                        );
                        let sub_one_decl = Obj::<LcnfLetDecl>::new(
                            p_fv,
                            p_bn,
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Nat", "sub"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of(([
                                    Obj::<LcnfArg>::fvar(c.discr().to_owned()),
                                    Obj::<LcnfArg>::fvar(one_decl.borrow().fvar_id().to_owned()),
                                ]).into_iter()),
                            ),
                        );
                        self.overlay.add_let_fresh(sub_one_decl.clone());
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "false"),
                            Obj::array_of(std::iter::empty()),
                            Obj::<LcnfCode>::let_(one_decl, Obj::<LcnfCode>::let_(sub_one_decl, nk)),
                        ));
                    } else {
                        self.erase_params(ps);
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "true"),
                            Obj::array_of(std::iter::empty()),
                            nk,
                        ));
                    }
                }
                LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
            }
        }
        let cases = Obj::<LcnfCases>::new(
            mk_name_1("Bool"),
            result_ty,
            is_zero_decl.borrow().fvar_id().to_owned(),
            Obj::array_of((new_alts).into_iter()),
        );
        Ok(Obj::<LcnfCode>::let_(
            zero_decl,
            Obj::<LcnfCode>::let_(is_zero_decl, Obj::<LcnfCode>::cases(cases)),
        ))
    }

    fn cases_int_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        c: Ref<'_, LcnfCases>,
    ) -> MonoR<Obj<LcnfCode>> {
        let result_ty = self.to_mono_type(rt, c.result_type())?;
        let nat_ty = self.overlay.nat_expr(rt)?;
        let int_ty = self.int_expr(rt)?;
        let bool_ty = self.bool_expr(rt)?;
        let zero_nat_decl = self.overlay.mk_let_decl(
            mk_name_1("natZero"),
            nat_ty.clone(),
            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(0))),
        );
        let zero_int_decl = self.overlay.mk_let_decl(
            mk_name_1("intZero"),
            int_ty,
            Obj::<LcnfLetValue>::const_(
                mk_name_2("Int", "ofNat"),
                Obj::list_of(std::iter::empty()),
                Obj::array_of(([Obj::<LcnfArg>::fvar(zero_nat_decl.borrow().fvar_id().to_owned())]).into_iter()),
            ),
        );
        let is_neg_decl = self.overlay.mk_let_decl(
            mk_name_1("isNeg"),
            bool_ty,
            Obj::<LcnfLetValue>::const_(
                mk_name_2("Int", "decLt"),
                Obj::list_of(std::iter::empty()),
                Obj::array_of(([
                    Obj::<LcnfArg>::fvar(c.discr().to_owned()),
                    Obj::<LcnfArg>::fvar(zero_int_decl.borrow().fvar_id().to_owned()),
                ]).into_iter()),
            ),
        );
        let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(c.alts().len());
        for alt in c.alts().iter() {
            match alt.view() {
                LcnfAltView::Default(d) => {
                    let nk = self.code_to_mono(rt, d.code())?;
                    new_alts.push(Obj::<LcnfAlt>::default(nk));
                }
                LcnfAltView::Alt(a) => {
                    let ps = a.params();
                    let Some(p) = ps.get(0) else {
                        return Err(MonoErr::Bail);
                    };
                    let p_fv = p.fvar_id().to_owned();
                    let p_bn = p.binder_name().to_owned();
                    self.erase_params(ps);
                    if is_name_2(a.ctor_name(), "Int", "negSucc") {
                        let abs_decl = self.overlay.mk_let_decl(
                            mk_name_1("abs"),
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Int", "natAbs"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of(([Obj::<LcnfArg>::fvar(c.discr().to_owned())]).into_iter()),
                            ),
                        );
                        let one_decl = self.overlay.mk_let_decl(
                            mk_name_1("one"),
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(1))),
                        );
                        let sub_one_decl = Obj::<LcnfLetDecl>::new(
                            p_fv,
                            p_bn,
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Nat", "sub"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of(([
                                    Obj::<LcnfArg>::fvar(abs_decl.borrow().fvar_id().to_owned()),
                                    Obj::<LcnfArg>::fvar(one_decl.borrow().fvar_id().to_owned()),
                                ]).into_iter()),
                            ),
                        );
                        self.overlay.add_let_fresh(sub_one_decl.clone());
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "true"),
                            Obj::array_of(std::iter::empty()),
                            Obj::<LcnfCode>::let_(
                                abs_decl,
                                Obj::<LcnfCode>::let_(one_decl, Obj::<LcnfCode>::let_(sub_one_decl, nk)),
                            ),
                        ));
                    } else {
                        let abs_decl = Obj::<LcnfLetDecl>::new(
                            p_fv,
                            p_bn,
                            nat_ty.clone(),
                            Obj::<LcnfLetValue>::const_(
                                mk_name_2("Int", "natAbs"),
                                Obj::list_of(std::iter::empty()),
                                Obj::array_of(([Obj::<LcnfArg>::fvar(c.discr().to_owned())]).into_iter()),
                            ),
                        );
                        self.overlay.add_let_fresh(abs_decl.clone());
                        let nk = self.code_to_mono(rt, a.code())?;
                        new_alts.push(Obj::<LcnfAlt>::alt(
                            mk_name_2("Bool", "false"),
                            Obj::array_of(std::iter::empty()),
                            Obj::<LcnfCode>::let_(abs_decl, nk),
                        ));
                    }
                }
                LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
            }
        }
        let cases = Obj::<LcnfCases>::new(
            mk_name_1("Bool"),
            result_ty,
            is_neg_decl.borrow().fvar_id().to_owned(),
            Obj::array_of((new_alts).into_iter()),
        );
        Ok(Obj::<LcnfCode>::let_(
            zero_nat_decl,
            Obj::<LcnfCode>::let_(
                zero_int_decl,
                Obj::<LcnfCode>::let_(is_neg_decl, Obj::<LcnfCode>::cases(cases)),
            ),
        ))
    }

    fn trivial_struct_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        ctor_name: Ref<'_, Name>,
        field_idx: usize,
        c: Ref<'_, LcnfCases>,
    ) -> MonoR<Obj<LcnfCode>> {
        let alts = c.alts();
        if alts.len() != 1 {
            return Err(MonoErr::Bail);
        }
        let LcnfAltView::Alt(a) = alts.get(0).unwrap().view() else {
            return Err(MonoErr::Bail);
        };
        if !lean_rt::name::eq(a.ctor_name(), ctor_name) {
            return Err(MonoErr::Bail);
        }
        let ps = a.params();
        let Some(p) = ps.get(field_idx) else {
            return Err(MonoErr::Bail);
        };
        let p_fv = p.fvar_id().to_owned();
        let p_bn = p.binder_name().to_owned();
        let p_ty = p.type_().to_owned();
        self.erase_params(ps);
        let mono_ty = self.to_mono_type(rt, p_ty.borrow())?;
        let decl = Obj::<LcnfLetDecl>::new(
            p_fv,
            p_bn,
            mono_ty,
            Obj::<LcnfLetValue>::fvar(c.discr().to_owned(), Obj::array_of(std::iter::empty())),
        );
        self.overlay.add_let_fresh(decl.clone());
        let nk = self.code_to_mono(rt, a.code())?;
        Ok(Obj::<LcnfCode>::let_(decl, nk))
    }

    fn code_to_mono<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> MonoR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let decl = c.decl();
                let k = c.k();
                if let LcnfLetValueView::Const(cv) = decl.value().view() {
                    if is_name_2(cv.decl_name(), "Nat", "succ") {
                        let args = cv.args();
                        if args.len() != 1 {
                            return Err(MonoErr::Bail);
                        }
                        let arg0 = args.get(0).unwrap().to_owned();
                        let nat_ty = self.overlay.nat_expr(rt)?;
                        let bn = self.overlay.mk_fresh_x_name();
                        let one_decl = self.overlay.mk_let_decl(
                            bn,
                            nat_ty,
                            Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::<Nat>::of_u64(1))),
                        );
                        let new_val = Obj::<LcnfLetValue>::const_(
                            mk_name_2("Nat", "add"),
                            Obj::list_of(std::iter::empty()),
                            Obj::array_of(([
                                arg0,
                                Obj::<LcnfArg>::fvar(one_decl.borrow().fvar_id().to_owned()),
                            ]).into_iter()),
                        );
                        let new_decl = Obj::<LcnfLetDecl>::new(
                            decl.fvar_id().to_owned(),
                            decl.binder_name().to_owned(),
                            decl.type_().to_owned(),
                            new_val,
                        );
                        self.overlay.add_let_update(new_decl.clone());
                        let nk = self.code_to_mono(rt, k)?;
                        return Ok(Obj::<LcnfCode>::let_(
                            one_decl,
                            Obj::<LcnfCode>::let_(new_decl, nk),
                        ));
                    }
                }
                let new_decl = self.let_decl_to_mono(rt, decl)?;
                let new_k = self.code_to_mono(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::let_(new_decl, new_k))
                }
            }
            LcnfCodeView::Fun(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_decl = self.fun_decl_to_mono(rt, decl)?;
                let new_k = self.code_to_mono(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::fun(new_decl, new_k))
                }
            }
            LcnfCodeView::Jp(c) => {
                let decl = c.decl();
                let k = c.k();
                let new_decl = self.fun_decl_to_mono(rt, decl)?;
                let new_k = self.code_to_mono(rt, k)?;
                if new_decl.borrow().same(decl) && new_k.borrow().same(k) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jp(new_decl, new_k))
                }
            }
            LcnfCodeView::Unreach(u) => {
                let ty = u.type_();
                let new_ty = self.to_mono_type(rt, ty)?;
                if new_ty.borrow().same(ty) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::unreach(new_ty))
                }
            }
            LcnfCodeView::Jmp(j) => {
                let args = j.args();
                let new_args = self.args_to_mono(args);
                if new_args.borrow().same(args) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::jmp(j.fvar_id().to_owned(), new_args))
                }
            }
            LcnfCodeView::Return(_) => Ok(code.to_owned()),
            LcnfCodeView::Cases(c) => {
                let cases = c.cases();
                let tn = cases.type_name();
                if let NameView::Str(s) = tn.view() {
                    if matches!(s.pre().view(), NameView::Anonymous) {
                        match s.str().bytes() {
                            b"Nat" => return self.cases_nat_to_mono(rt, cases),
                            b"Int" => return self.cases_int_to_mono(rt, cases),
                            b"UInt8" => return self.cases_single_alt_let(rt, cases, mk_name_2("UInt8", "toBitVec"), false),
                            b"UInt16" => return self.cases_single_alt_let(rt, cases, mk_name_2("UInt16", "toBitVec"), false),
                            b"UInt32" => return self.cases_single_alt_let(rt, cases, mk_name_2("UInt32", "toBitVec"), false),
                            b"UInt64" => return self.cases_single_alt_let(rt, cases, mk_name_2("UInt64", "toBitVec"), false),
                            b"Array" => return self.cases_single_alt_let(rt, cases, mk_name_2("Array", "toList"), true),
                            b"ByteArray" => return self.cases_single_alt_let(rt, cases, mk_name_2("ByteArray", "data"), false),
                            b"FloatArray" => return self.cases_single_alt_let(rt, cases, mk_name_2("FloatArray", "data"), false),
                            b"String" => return self.cases_single_alt_let(rt, cases, mk_name_2("String", "toByteArray"), false),
                            b"Float" => return self.cases_single_alt_let(rt, cases, mk_name_2("Float", "toModel"), false),
                            b"Float32" => return self.cases_single_alt_let(rt, cases, mk_name_2("Float32", "toModel"), false),
                            b"Thunk" => return Err(MonoErr::Bail),
                            b"Task" => return self.cases_single_alt_let(rt, cases, mk_name_2("Task", "get"), true),
                            _ => {}
                        }
                    }
                }
                if let Some((ctor_name, _, field_idx)) = self.has_trivial_structure(rt, tn)? {
                    return self.trivial_struct_to_mono(rt, ctor_name.borrow(), field_idx, cases);
                }
                let result_ty = self.to_mono_type(rt, cases.result_type())?;
                let native_tn = syntax::native_name_ref(&mut rt.host, tn);
                let old_exp = rt.elab().m.exporting();
                rt.elab().m.set_exporting(self.checked_env.exporting());
                let is_induct = matches!(
                    rt.elab().m.find(native_tn).map(|i| &i.kind),
                    Some(ConstKind::Induct { .. })
                );
                rt.elab().m.set_exporting(old_exp);
                if !is_induct {
                    return Err(MonoErr::Bail);
                }
                if self.has_implemented_by_cases_on(rt, tn)? {
                    return Err(MonoErr::Bail);
                }
                let mut changed = !result_ty.borrow().same(cases.result_type());
                let mut new_alts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(cases.alts().len());
                for alt in cases.alts().iter() {
                    match alt.view() {
                        LcnfAltView::Default(d) => {
                            let nk = self.code_to_mono(rt, d.code())?;
                            if nk.borrow().same(d.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::Alt(a) => {
                            let nps = self.params_to_mono(rt, a.params())?;
                            let nk = self.code_to_mono(rt, a.code())?;
                            if nps.borrow().same(a.params()) && nk.borrow().same(a.code()) {
                                new_alts.push(alt.to_owned());
                            } else {
                                changed = true;
                                new_alts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    nps,
                                    nk,
                                ));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(MonoErr::Bail),
                    }
                }
                if !changed {
                    Ok(code.to_owned())
                } else {
                    let nc = Obj::<LcnfCases>::new(
                        tn.to_owned(),
                        result_ty,
                        cases.discr().to_owned(),
                        Obj::array_of((new_alts).into_iter()),
                    );
                    Ok(Obj::<LcnfCode>::cases(nc))
                }
            }
            _ => Err(MonoErr::Bail),
        }
    }
}

lean_rt::prim! {
    fn lcnf_decl_to_mono[C: Core](rt: H<C>) for lean_rt::overrides::LcnfDeclToMono => (decl, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        env::to_lcnf_flags_begin(rt, checked_env)?;
        let triv_ext = env::compiler::trivial_struct_ext(rt)?;
        let memo_key = (
            rt.elab().module,
            checked_env.epoch(),
            checked_env.scope(),
            rt.elab().m.find_revision().1,
            checked_env.exporting(),
        );
        let Some(overlay) = SimpOverlay::from_state(rt, compiler_st, core_st) else { return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w)); };
        let mut ctx = ToMonoCtx {
            overlay,
            env_obj: env_obj.clone(),
            checked_env,
            triv_ext,
            memo_key,
            type_params: FVarMap::new(),
            bool_expr: None,
            int_expr: None,
        };
        let sig = decl.borrow().to_signature().to_owned();
        let val = decl.borrow().value().to_owned();
        let res: MonoR<(Obj<Expr>, Obj<Array<LcnfParam>>, Obj<LcnfDeclValue>)> = (|| {
            let new_type = ctx.to_mono_type(rt, sig.borrow().type_())?;
            let new_params = ctx.params_to_mono(rt, sig.borrow().params())?;
            let new_val = match val.borrow().view() {
                LcnfDeclValueView::Code(c) => {
                    let nc = ctx.code_to_mono(rt, c.code())?;
                    if nc.borrow().same(c.code()) {
                        val.clone()
                    } else {
                        Obj::<LcnfDeclValue>::code(nc)
                    }
                }
                LcnfDeclValueView::Extern(_) => val.clone(),
            };
            Ok((new_type, new_params, new_val))
        })();
        let (new_type, new_params, new_val) = match res {
            Ok(v) => v,
            Err(MonoErr::Bail) => {
                return rt.fallback_fn((decl, compiler_ctx, compiler_st, core_ctx, core_st, w));
            }
            Err(MonoErr::Trap(t)) => return Err(t),
        };
        ctx.overlay.flush(rt, compiler_st, core_st)?;
        let new_sig = Obj::<LcnfSignature>::new(
            sig.borrow().name().to_owned(),
            Obj::list_of(std::iter::empty()),
            new_type,
            new_params,
            sig.borrow().safe(),
        );
        let new_decl = Obj::<LcnfDecl>::new(
            new_sig,
            new_val,
            decl.borrow().recursive(),
            decl.borrow().inline_attr().to_owned(),
        );
        let save_res = lean_rt::calls::lcnf_decl_save_mono(rt, new_decl.clone(), core_ctx, core_st, Erased)?;
        if matches!(save_res.borrow().view(), EstOutView::Error(_)) {
            return Ok(save_res.erase().downcast().map_err(Trap)?);
        }
        Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(new_decl))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(lcnf_struct_proj_cases_visit_decl::<C>());
    rt.over_sig(lcnf_decl_to_mono::<C>());
}
