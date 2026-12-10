#![forbid(unsafe_code)]

//! Native fast paths for `Lean.Compiler.LCNF.Specialize.main`.

use crate::core::Core;
use lean_rt::interp::{R, Rt, Trap};
use lean_rt::obj::{Any, Obj, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, StRef};
use lean_rt::views::{
    CompilerMState, CoreContext, CoreState, EstOut, EstOutView, Expr, ExprView, FVarId, LcnfAltView,
    LcnfArg, LcnfArgView, LcnfCode, LcnfCodeView, LcnfCompilerContext, LcnfDecl, LcnfDeclValueView,
    LcnfFunDecl, LcnfLetValue, LcnfLetValueView, LcnfSpecEntry, LcnfSpecParamInfoView, Name,
};
use smallvec::SmallVec;

use super::env::{self, Env};
use super::lcnf_simp::{FVarMap, SimpOverlay};
use super::{terms, MetaHost};

type H<C> = MetaHost<C>;

enum SpecScan {
    NoSpec,
    NeedsLean,
}

fn is_type_former_type_lean<C: Core>(rt: &mut Rt<H<C>>, mut ty: Obj<Expr>) -> R<bool> {
    loop {
        match ty.borrow().view(rt)? {
            ExprView::Sort(_) => return Ok(true),
            ExprView::ForallE(f) => ty = f.body(rt)?.to_owned(),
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

fn is_arrow_class_lean<C: Core>(
    rt: &mut Rt<H<C>>,
    ty: Obj<Expr>,
    core_ctx: Ref<'_, CoreContext>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Option<bool>> {
    let res = lean_rt::calls::lcnf_is_arrow_class(rt, ty, core_ctx, core_st, Erased)?;
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(Some(ok.field0().get().is_some())),
        EstOutView::Error(_) => Ok(None),
    }
}

fn is_decl_template_like<C: Core>(
    rt: &mut Rt<H<C>>,
    decl: Obj<LcnfDecl>,
    core_ctx: Ref<'_, CoreContext>,
    core_st: Ref<'_, StRef<CoreState>>,
) -> R<Option<bool>> {
    let res = lean_rt::calls::lcnf_decl_is_template_like(rt, 0, decl, core_ctx, core_st, Erased)?;
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(Some(ok.field0().erase().unbox() != 0)),
        EstOutView::Error(_) => Ok(None),
    }
}

fn prescan_has_candidate<C: Core>(
    rt: &mut Rt<H<C>>,
    env_obj: &Obj<Any>,
    scc_names: &[Obj<Name>],
    code: Ref<'_, LcnfCode>,
) -> R<Option<bool>> {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    stack.push(code);
    let mut has_cand = false;
    while let Some(cur) = stack.pop() {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                let d = c.decl();
                if let LcnfLetValueView::Const(cv) = d.value().view() {
                    if !cv.args().is_empty() {
                        let dn = cv.decl_name();
                        for s in scc_names {
                            if s.borrow().same(dn) || lean_rt::name::eq(s.borrow(), dn) {
                                return Ok(None);
                            }
                        }
                        if !has_cand {
                            let Some(opt) =
                                env::compiler::lookup_spec_entry_in_env(rt, env_obj.borrow(), dn)?
                            else {
                                return Ok(None);
                            };
                            if opt.borrow().get().is_some() {
                                let inst_red = lean_rt::calls::is_instance_reducible_core(
                                    rt,
                                    env_obj.clone(),
                                    dn.to_owned(),
                                )?;
                                if !inst_red {
                                    has_cand = true;
                                }
                            }
                        }
                    }
                }
                stack.push(c.k());
            }
            LcnfCodeView::Fun(c) => {
                stack.push(c.k());
                stack.push(c.decl().value());
            }
            LcnfCodeView::Jp(c) => {
                stack.push(c.k());
                stack.push(c.decl().value());
            }
            LcnfCodeView::Cases(c) => {
                for alt in c.cases().alts().iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => stack.push(a.code()),
                        LcnfAltView::Default(d) => stack.push(d.code()),
                        LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                    }
                }
            }
            LcnfCodeView::Jmp(_) | LcnfCodeView::Return(_) | LcnfCodeView::Unreach(_) => {}
            _ => return Ok(None),
        }
    }
    Ok(Some(has_cand))
}

struct SpecializeCheckCtx<'a> {
    overlay: SimpOverlay,
    env_obj: Obj<Any>,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    scope: FVarMap<()>,
    ground: FVarMap<()>,
}

impl<'a> SpecializeCheckCtx<'a> {
    fn all_fvar_in_expr<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
        rt: &mut Rt<H<C>>,
        e: Ref<'_, Expr>,
        pred: &F,
    ) -> R<bool> {
        if !terms::has_fvar(rt, e)? {
            return Ok(true);
        }
        let mut stack: SmallVec<[Obj<Expr>; 16]> = SmallVec::new();
        stack.push(e.to_owned());
        while let Some(cur) = stack.pop() {
            if !terms::has_fvar(rt, cur.borrow())? {
                continue;
            }
            match cur.borrow().view(rt)? {
                ExprView::Fvar(f) => {
                    if !pred(f.fvar_id(rt)?) {
                        return Ok(false);
                    }
                }
                ExprView::App(a) => {
                    stack.push(a.arg(rt)?.to_owned());
                    stack.push(a.fn_(rt)?.to_owned());
                }
                ExprView::Lam(l) => {
                    stack.push(l.body(rt)?.to_owned());
                    stack.push(l.binder_type(rt)?.to_owned());
                }
                ExprView::ForallE(f) => {
                    stack.push(f.body(rt)?.to_owned());
                    stack.push(f.binder_type(rt)?.to_owned());
                }
                ExprView::LetE(l) => {
                    stack.push(l.body(rt)?.to_owned());
                    stack.push(l.value(rt)?.to_owned());
                    stack.push(l.type_(rt)?.to_owned());
                }
                ExprView::Mdata(m) => stack.push(m.expr(rt)?.to_owned()),
                ExprView::Proj(p) => stack.push(p.struct_(rt)?.to_owned()),
                _ => {}
            }
        }
        Ok(true)
    }

    fn all_fvar_in_arg<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
        rt: &mut Rt<H<C>>,
        arg: Ref<'_, LcnfArg>,
        pred: &F,
    ) -> R<bool> {
        match arg.view() {
            LcnfArgView::Erased => Ok(true),
            LcnfArgView::Fvar(f) => Ok(pred(f.fvar_id())),
            LcnfArgView::Type(t) => Self::all_fvar_in_expr(rt, t.expr(), pred),
        }
    }

    fn all_fvar_in_let_value<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
        rt: &mut Rt<H<C>>,
        val: Ref<'_, LcnfLetValue>,
        pred: &F,
    ) -> R<bool> {
        match val.view() {
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => Ok(true),
            LcnfLetValueView::Proj(p) => Ok(pred(p.struct_())),
            LcnfLetValueView::Const(c) => {
                for a in c.args().iter() {
                    if !Self::all_fvar_in_arg(rt, a, pred)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            LcnfLetValueView::Fvar(f) => {
                if !pred(f.fvar_id()) {
                    return Ok(false);
                }
                for a in f.args().iter() {
                    if !Self::all_fvar_in_arg(rt, a, pred)? {
                        return Ok(false);
                    }
                }
                Ok(true)
            }
            _ => Ok(false),
        }
    }

    fn all_fvar_in_code<C: Core, F: Fn(Ref<'_, FVarId>) -> bool>(
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
        pred: &F,
    ) -> R<bool> {
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        stack.push(code);
        while let Some(cur) = stack.pop() {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let d = c.decl();
                    if !Self::all_fvar_in_expr(rt, d.type_(), pred)?
                        || !Self::all_fvar_in_let_value(rt, d.value(), pred)?
                    {
                        return Ok(false);
                    }
                    stack.push(c.k());
                }
                LcnfCodeView::Fun(c) => {
                    let d = c.decl();
                    if !Self::all_fvar_in_expr(rt, d.type_(), pred)? {
                        return Ok(false);
                    }
                    for p in d.params().iter() {
                        if !Self::all_fvar_in_expr(rt, p.type_(), pred)? {
                            return Ok(false);
                        }
                    }
                    stack.push(c.k());
                    stack.push(d.value());
                }
                LcnfCodeView::Jp(c) => {
                    let d = c.decl();
                    if !Self::all_fvar_in_expr(rt, d.type_(), pred)? {
                        return Ok(false);
                    }
                    for p in d.params().iter() {
                        if !Self::all_fvar_in_expr(rt, p.type_(), pred)? {
                            return Ok(false);
                        }
                    }
                    stack.push(c.k());
                    stack.push(d.value());
                }
                LcnfCodeView::Cases(c) => {
                    let cases = c.cases();
                    if !pred(cases.discr())
                        || !Self::all_fvar_in_expr(rt, cases.result_type(), pred)?
                    {
                        return Ok(false);
                    }
                    for alt in cases.alts().iter() {
                        match alt.view() {
                            LcnfAltView::Alt(a) => {
                                for p in a.params().iter() {
                                    if !Self::all_fvar_in_expr(rt, p.type_(), pred)? {
                                        return Ok(false);
                                    }
                                }
                                stack.push(a.code());
                            }
                            LcnfAltView::Default(d) => stack.push(d.code()),
                            LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                        }
                    }
                }
                LcnfCodeView::Jmp(j) => {
                    if !pred(j.fvar_id()) {
                        return Ok(false);
                    }
                    for a in j.args().iter() {
                        if !Self::all_fvar_in_arg(rt, a, pred)? {
                            return Ok(false);
                        }
                    }
                }
                LcnfCodeView::Return(r) => {
                    if !pred(r.fvar_id()) {
                        return Ok(false);
                    }
                }
                LcnfCodeView::Unreach(u) => {
                    if !Self::all_fvar_in_expr(rt, u.type_(), pred)? {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn should_specialize<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        entry: Ref<'_, LcnfSpecEntry>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> R<bool> {
        let already_spec = entry.already_specialized();
        let infos = entry.params_info();
        let n = infos.len().min(args.len());
        for i in 0..n {
            let info = infos.get(i).unwrap();
            let arg = args.get(i).unwrap();
            match info.view() {
                LcnfSpecParamInfoView::Other | LcnfSpecParamInfoView::FixedNeutral => {}
                LcnfSpecParamInfoView::FixedInst(fi) => {
                    if !fi.weak()
                        && Self::all_fvar_in_arg(rt, arg, &|fv| self.ground.get(fv).is_some())?
                    {
                        return Ok(true);
                    }
                }
                LcnfSpecParamInfoView::User => {
                    if Self::all_fvar_in_arg(rt, arg, &|fv| self.ground.get(fv).is_some())? {
                        return Ok(true);
                    }
                }
                LcnfSpecParamInfoView::FixedHO => {
                    let ho_ok = if already_spec {
                        match arg.view() {
                            LcnfArgView::Fvar(f) => self.overlay.find_param(f.fvar_id()).is_none(),
                            LcnfArgView::Erased | LcnfArgView::Type(_) => false,
                        }
                    } else {
                        true
                    };
                    if ho_ok {
                        return Ok(true);
                    }
                }
            }
        }
        Ok(false)
    }

    fn check_let_app<C: Core>(
        &self,
        rt: &mut Rt<H<C>>,
        val: Ref<'_, LcnfLetValue>,
    ) -> R<SpecScan> {
        let LcnfLetValueView::Const(c) = val.view() else {
            return Ok(SpecScan::NoSpec);
        };
        let args = c.args();
        if args.is_empty() {
            return Ok(SpecScan::NoSpec);
        }
        let dn = c.decl_name();
        let Some(opt) = env::compiler::lookup_spec_entry_in_env(rt, self.env_obj.borrow(), dn)?
        else {
            return Ok(SpecScan::NeedsLean);
        };
        let Some(entry) = opt.borrow().get() else {
            return Ok(SpecScan::NoSpec);
        };
        if lean_rt::calls::is_instance_reducible_core(rt, self.env_obj.clone(), dn.to_owned())? {
            return Ok(SpecScan::NoSpec);
        }
        if !self.should_specialize(rt, entry, args)? {
            return Ok(SpecScan::NoSpec);
        }
        let Some(base_opt) = env::compiler::lookup_base_decl_in_env(rt, self.env_obj.borrow(), dn)?
        else {
            return Ok(SpecScan::NeedsLean);
        };
        if let Some(base_decl) = base_opt.borrow().get() {
            if matches!(base_decl.value().view(), LcnfDeclValueView::Code(_)) {
                return Ok(SpecScan::NeedsLean);
            }
        }
        Ok(SpecScan::NoSpec)
    }

    fn scan_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        d: Ref<'_, LcnfFunDecl>,
    ) -> R<SpecScan> {
        let params = d.params();
        for p in params.iter() {
            self.scope.insert(p.fvar_id().to_owned(), ());
        }
        let res = self.scan_code(rt, d.value())?;
        for p in params.iter() {
            self.scope.remove(p.fvar_id());
        }
        Ok(res)
    }

    fn scan_code<C: Core>(
        &mut self,
        rt: &mut Rt<H<C>>,
        code: Ref<'_, LcnfCode>,
    ) -> R<SpecScan> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let d = c.decl();
                if matches!(self.check_let_app(rt, d.value())?, SpecScan::NeedsLean) {
                    return Ok(SpecScan::NeedsLean);
                }
                let mut grd = Self::all_fvar_in_let_value(rt, d.value(), &|fv| {
                    self.ground.get(fv).is_some()
                })?;
                if !grd {
                    let Some(is_ac) =
                        is_arrow_class_lean(rt, d.type_().to_owned(), self.core_ctx, self.core_st)?
                    else {
                        return Ok(SpecScan::NeedsLean);
                    };
                    grd = is_ac;
                }
                let fv = d.fvar_id();
                self.scope.insert(fv.to_owned(), ());
                if grd {
                    self.ground.insert(fv.to_owned(), ());
                }
                let res = self.scan_code(rt, c.k())?;
                self.scope.remove(fv);
                if grd {
                    self.ground.remove(fv);
                }
                Ok(res)
            }
            LcnfCodeView::Fun(c) => {
                let d = c.decl();
                if matches!(self.scan_fun_decl(rt, d)?, SpecScan::NeedsLean) {
                    return Ok(SpecScan::NeedsLean);
                }
                let grd = Self::all_fvar_in_code(rt, d.value(), &|fv| {
                    self.scope.get(fv).is_none() || self.ground.get(fv).is_some()
                })?;
                let fv = d.fvar_id();
                self.scope.insert(fv.to_owned(), ());
                if grd {
                    self.ground.insert(fv.to_owned(), ());
                }
                let res = self.scan_code(rt, c.k())?;
                self.scope.remove(fv);
                if grd {
                    self.ground.remove(fv);
                }
                Ok(res)
            }
            LcnfCodeView::Jp(c) => {
                let d = c.decl();
                if matches!(self.scan_fun_decl(rt, d)?, SpecScan::NeedsLean) {
                    return Ok(SpecScan::NeedsLean);
                }
                let fv = d.fvar_id();
                self.scope.insert(fv.to_owned(), ());
                let res = self.scan_code(rt, c.k())?;
                self.scope.remove(fv);
                Ok(res)
            }
            LcnfCodeView::Cases(c) => {
                for alt in c.cases().alts().iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let ps = a.params();
                            for p in ps.iter() {
                                self.scope.insert(p.fvar_id().to_owned(), ());
                            }
                            let res = self.scan_code(rt, a.code())?;
                            for p in ps.iter() {
                                self.scope.remove(p.fvar_id());
                            }
                            if matches!(res, SpecScan::NeedsLean) {
                                return Ok(SpecScan::NeedsLean);
                            }
                        }
                        LcnfAltView::Default(d) => {
                            if matches!(self.scan_code(rt, d.code())?, SpecScan::NeedsLean) {
                                return Ok(SpecScan::NeedsLean);
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Ok(SpecScan::NeedsLean),
                    }
                }
                Ok(SpecScan::NoSpec)
            }
            LcnfCodeView::Unreach(_) | LcnfCodeView::Jmp(_) | LcnfCodeView::Return(_) => {
                Ok(SpecScan::NoSpec)
            }
            _ => Ok(SpecScan::NeedsLean),
        }
    }
}

lean_rt::prim! {
    fn lcnf_specialize_main[C: Core](rt: H<C>) for lean_rt::overrides::LcnfSpecializeMain => (decls, compiler_ctx, compiler_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, Array<LcnfDecl>>> {
        if core_ctx.to_cold().options().has_trace() {
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
        }

        let scc_names: SmallVec<[Obj<Name>; 4]> = decls
            .borrow()
            .iter()
            .map(|d| d.to_signature().name().to_owned())
            .collect();

        let mut need_deep: SmallVec<[usize; 4]> = SmallVec::new();
        let n_decls = decls.borrow().len();
        for idx in 0..n_decls {
            let d = decls.borrow().get(idx).unwrap().to_owned();
            let code_obj = match d.borrow().value().view() {
                LcnfDeclValueView::Code(c) => c.code().to_owned(),
                LcnfDeclValueView::Extern(_) => continue,
            };
            let Some(is_tmpl) = is_decl_template_like(rt, d, core_ctx, core_st)? else {
                return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
            };
            if is_tmpl {
                continue;
            }
            let Some(has_cand) = prescan_has_candidate(rt, &env_obj, &scc_names, code_obj.borrow())? else {
                return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
            };
            if has_cand {
                need_deep.push(idx);
            }
        }

        if !need_deep.is_empty() {
            let Some(overlay) = SimpOverlay::from_state(rt, compiler_st, core_st) else {
                return rt.fallback_fn((decls, compiler_ctx, compiler_st, core_ctx, core_st, w));
            };
            let mut ctx = SpecializeCheckCtx {
                overlay,
                env_obj: env_obj.clone(),
                core_ctx,
                core_st,
                scope: FVarMap::new(),
                ground: FVarMap::new(),
            };
            for idx in need_deep {
                let d = decls.borrow().get(idx).unwrap().to_owned();
                let params = d.borrow().to_signature().params();
                ctx.scope.clear();
                ctx.ground.clear();
                for p in params.iter() {
                    let fv = p.fvar_id();
                    ctx.scope.insert(fv.to_owned(), ());
                    let ty = p.type_().to_owned();
                    let is_tf = is_type_former_type_lean(rt, ty.clone())?;
                    let is_grd = if is_tf {
                        true
                    } else {
                        match is_arrow_class_lean(rt, ty, core_ctx, core_st)? {
                            Some(v) => v,
                            None => {
                                return rt.fallback_fn((
                                    decls, compiler_ctx, compiler_st, core_ctx, core_st, w,
                                ));
                            }
                        }
                    };
                    if is_grd {
                        ctx.ground.insert(fv.to_owned(), ());
                    }
                }
                if let LcnfDeclValueView::Code(c) = d.borrow().value().view() {
                    if matches!(ctx.scan_code(rt, c.code())?, SpecScan::NeedsLean) {
                        return rt.fallback_fn((
                            decls, compiler_ctx, compiler_st, core_ctx, core_st, w,
                        ));
                    }
                }
            }
        }

        let save = lean_rt::calls::lcnf_save_spec_entries(
            rt,
            decls.clone(),
            compiler_ctx,
            compiler_st,
            core_ctx,
            core_st,
            Erased,
        )?;
        if matches!(save.borrow().view(), EstOutView::Error(_)) {
            return Ok(save.erase().downcast().map_err(Trap)?);
        }
        Ok(Obj::<EstOut<Any, Any, Array<LcnfDecl>>>::ok(decls))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_sig(lcnf_specialize_main::<C>());
}
