//! One frame for every entry into Lean code: the contexts and states the native elaborator gives a run of Lean code
//! (`Leap.FrameSpec`, from which Lean makes its Core, Meta, Term and Command contexts and states), and one account of
//! what the run leaves (`Leap.Out`).
use crate::elab::lean_meta::lend::Lend as _;
use super::{handles, state, syntax, MetaHost};
use crate::core::Core;
use crate::expr::Expr;
use crate::meta::Ctx;
use lean_rt::{interp::{R, Rt}, obj::*};

type H<C> = MetaHost<C>;

/// What an entry gives its run beyond the native elaborator's state.
pub(super) struct FrameIn<'a> {
    /// The local context the code runs in.
    pub lctx: Ctx,
    /// The terms whose metavariables (with their assignments) the run's metavariable context declares.
    pub roots: &'a [Expr],
    /// The syntax the run elaborates (`Core.Context.ref`), consumed.
    pub ref_stx: O,
    /// Whether the run is a command's: its universe names are the scope's (`Command.Scope.levelNames`), not those of
    /// the term being elaborated.
    pub command: bool,
}

/// `Leap.mkFrameSpec` for the current module and the native elaborator's scope, declaration and term settings.
pub(super) fn spec<C: Core>(rt: &mut Rt<H<C>>, input: FrameIn) -> R<O> {
    spec_with(rt, input, state::initial)
}

/// `spec` for a native simp callback, whose metavariable context continues the last callback's
/// (`state::callback_context`).
pub(super) fn callback_spec<C: Core>(rt: &mut Rt<H<C>>, input: FrameIn) -> R<O> {
    spec_with(rt, input, state::callback_context)
}

fn spec_with<C: Core>(rt: &mut Rt<H<C>>, input: FrameIn, mctx_of: fn(&mut Rt<H<C>>, &[Expr]) -> R<O>) -> R<O> {
    let f = rt.host.fns.mk_frame_spec;
    // Lean code can inspect a local's type or let value even when the expression it
    // received contains only the free variable. Project assignments reachable there too.
    let el = rt.elab();
    let locals = el.m.ctx_fvars(input.lctx);
    let mut roots = std::borrow::Cow::Borrowed(input.roots);
    for &local in &locals {
        let decl = el.m.fdecl(local);
        for term in std::iter::once(decl.ty).chain(decl.val) {
            if el.m.st_ref().ex.has_any_mvar(term) { roots.to_mut().push(term); }
        }
    }
    if !input.command {
        super::postponed::extend_roots(&mut rt.elab().m, &mut roots);
    }
    let mctx = mctx_of(rt, &roots)?;
    let lctx = state::lean_lctx(rt, input.lctx)?;
    inc(lctx);
    // `Meta.Context.localInstances`: the context's instances, as Lean elaborates in it.
    let insts = state::lean_insts(rt, input.lctx)?;
    inc(insts);
    let opts = super::options::caller(rt)?;
    let module_n = rt.elab().module;
    // Lean code's `mainModule` is its quotation context.
    let qctx = crate::elab::hygiene::quot_context(&mut rt.elab().m.st().names, module_n);
    let main_module = syntax::lean_name(&mut rt.host, qctx);
    let ns = rt.elab().scope.ns;
    let ns = syntax::lean_name(&mut rt.host, ns);
    let opens = super::open_decls(&mut rt.host);
    // A command's code runs in the command's scope, which its `elabCommand` took (`withFreshMacroScope`); other code
    // runs in a fresh scope of its own.
    let (curr, next) = if input.command {
        (rt.elab().command_scope as usize, crate::elab::hygiene::next_scope() as usize)
    } else {
        let k = crate::elab::hygiene::next_scope() as usize;
        (k, k + 1)
    };
    rt.host.runs += 1;
    let lmvars = rt.elab().m.num_lmvars() as u32;
    rt.host.run_lmvar_counts.push(lmvars);
    let prefix = lean_rt::name::mk_name_num(lean_rt::name::mk_name_str(bx(0), "_leap_uniq"), rt.host.runs);
    let config_key = rt.elab().m.meta_config_key();
    let decl_name = {
        let n = rt.elab().decl_name;
        if n == crate::name::Name::ANON {
            bx(0)
        } else {
            let ln = syntax::lean_name(&mut rt.host, n);
            unsafe {
                let o = alloc_ctor(1, 1, 0);
                ctor_set(o, 0, ln);
                o
            }
        }
    };
    let names = if input.command { rt.elab().scope.univs.clone() } else { rt.elab().level_names.clone() };
    let levels = encode_levels(rt, &names);
    let autos = match rt.elab().auto_bound.clone() {
        None => bx(0),
        Some(xs) => unsafe {
            let xs: Vec<_> = xs.into_iter().map(|x| handles::expr(&mut rt.host, x).into_raw()).collect();
            let opt = alloc_ctor(1, 1, 0);
            ctor_set(opt, 0, lean_rt::prims::array::mk_array(&xs));
            opt
        },
    };
    // `Term.Context.sectionFVars`: the section variables among the frame's locals (those of the declaration being
    // elaborated; the engine keeps the last declaration's after it ends). A local `instantiateLCtxMVars` redeclared
    // is an alias of the section variable's free variable, the same `FVarId`.
    let section: Vec<(crate::name::Name, Expr)> = {
        let e = rt.elab();
        let st = e.m.st_ref();
        let locals: rustc_hash::FxHashSet<u32> = locals.into_iter().map(|x| st.fvar_root(x)).collect();
        e.section_fvars.iter().copied()
            .filter(|&(_, x)| matches!(st.get(x), crate::expr::E::FVar(id) if locals.contains(&st.fvar_root(id))))
            .collect()
    };
    let section: Vec<O> = section.into_iter().map(|(n, e)| unsafe {
        let p = alloc_ctor(0, 2, 0);
        ctor_set(p, 0, syntax::lean_name(&mut rt.host, n));
        ctor_set(p, 1, handles::expr(&mut rt.host, e).into_raw());
        p
    }).collect();
    let section = lean_rt::prims::array::mk_array(&section);
    let var_arrays = section_variables(rt).map(|a| a as u64);
    let e = rt.elab();
    let flags = [e.may_postpone, e.err_to_sorry, e.heed_elab_as_elim, e.save_rec_app_syntax, e.in_pattern, e.scope.noncomputable, e.scope.meta, e.scope.public, e.scope.expose, e.exporting()];
    let modes = [e.check_deprecated as u64, e.ignore_tc_failures as u64, e.holes_as_synthetic_opaque as u64];
    let env = super::env::environment(rt, module_n)?;
    let mut args = vec![env.argument(rt, f, 0), opts, super::trace_classes() as u64, main_module as u64, ns as u64,
        opens as u64, bx(curr) as u64, bx(next) as u64, prefix as u64, input.ref_stx as u64, lctx as u64, insts as u64, mctx as u64,
        config_key, decl_name as u64, levels as u64, autos as u64, section as u64];
    args.extend(var_arrays);
    args.push(super::term_reader::macro_stack(rt) as u64);
    let fixed = rt.elab().term_reader.fixed.clone();
    args.push(fixed_array(rt, &fixed)? as u64);
    // `Scope.header`, `includedVars`, `omittedVars`, and for a command the scopes around this one.
    let header = super::scopes::current_header_string(rt);
    let (includes, omits) = { let s = &rt.elab().scope; (s.includes.clone(), s.omits.clone()) };
    let to_list = |rt: &mut Rt<H<C>>, ns: &[crate::name::Name]| ns.iter().rev().fold(bx(0), |l, &n| unsafe {
        let c = alloc_ctor(1, 2, 0);
        ctor_set(c, 0, syntax::lean_name(&mut rt.host, n));
        ctor_set(c, 1, l);
        c
    });
    let includes = to_list(rt, &includes);
    let omits = to_list(rt, &omits);
    let outer = if input.command { super::scopes::outer(rt)? } else { bx(0) };
    args.extend([mk_string(&header) as u64, includes as u64, omits as u64, outer as u64]);
    let depth = rt.elab().m.recursion_depth();
    args.push(bx(depth.current as usize) as u64);
    args.push(depth.limit.map_or(bx(0), |n| syntax::mk(1, &[bx(n as usize)])) as u64);
    let postponed = if input.command { Vec::new() } else { rt.elab().m.postponed_levels().to_vec() };
    let reference = unsafe { Ref::from_raw(input.ref_stx) };
    args.push(super::postponed::encode(rt, &postponed, reference, unsafe { Ref::from_raw(bx(0)) }).into_raw() as u64);
    args.extend(flags.iter().map(|&b| b as u64));
    args.extend(modes);
    Ok(rt.call(f, &args)? as O)
}

/// Export the lexical callback array to the term reader without copying an interpreted prefix
/// when the native elaborator has not extended it.
fn fixed_array<C: Core>(rt: &mut Rt<H<C>>, scope: &crate::elab::do_elab::FixedScope) -> R<O> {
    if scope.native_ids().is_empty() && let Some(prefix) = &scope.interpreted {
        return Ok(prefix.clone().into_raw());
    }
    let mut entries = Vec::new();
    if let Some(prefix) = &scope.interpreted {
        entries.extend(super::boundary::objs(prefix.borrow().raw()).iter().map(|&f| {
            inc(f);
            f
        }));
    }
    for &id in scope.native_ids() {
        let f = rt.host.fns.native_fixed_term;
        entries.push(rt.call(f, &[bx(id) as u64])? as O);
    }
    Ok(lean_rt::prims::array::mk_array(&entries))
}

/// Universe names, oldest first, as Lean lists them (`Term.State.levelNames`, `Command.Scope.levelNames`): newest first.
pub(super) fn encode_levels<C: Core>(rt: &mut Rt<H<C>>, names: &[crate::name::Name]) -> O {
    let mut list = bx(0);
    for &name in names {
        let ln = syntax::lean_name(&mut rt.host, name);
        unsafe {
            let cell = alloc_ctor(1, 2, 0);
            ctor_set(cell, 0, ln);
            ctor_set(cell, 1, list);
            list = cell;
        }
    }
    list
}

pub(super) fn decode_levels<C: Core>(rt: &mut Rt<H<C>>, mut list: O) -> Vec<crate::name::Name> {
    let mut names = Vec::new();
    while !is_scalar(list) {
        unsafe {
            names.push(syntax::native_name(&mut rt.host, ctor_get(list, 0)));
            list = ctor_get(list, 1);
        }
    }
    names.reverse();
    names
}

/// `Scope.varDecls` and `varUIds`, owned: the scope's `variable` binders as written and their unique names, which
/// Lean's `runTermElabM` elaborates. Frames of one scope share them.
fn section_variables<C: Core>(rt: &mut Rt<MetaHost<C>>) -> [O; 2] {
    let (decls, uids) = { let s = &rt.elab().scope; (s.var_decls.clone(), s.var_uids.clone()) };
    if let Some(((k, u), arrays)) = &rt.host.section_vars
        && *u == uids && k.len() == decls.len() && k.iter().zip(&decls).all(|(a, b)| std::rc::Rc::ptr_eq(&a.0, &b.0) && a.1 == b.1)
    {
        for &a in arrays { inc(a); }
        return *arrays;
    }
    let ds: Vec<O> = decls.iter().map(|d| syntax::to_lean(&mut rt.host, d)).collect();
    let us: Vec<O> = uids.iter().map(|&u| syntax::lean_name(&mut rt.host, u)).collect();
    let arrays = [lean_rt::prims::array::mk_array(&ds), lean_rt::prims::array::mk_array(&us)];
    for &a in &arrays { inc(a); }
    if let Some((_, old)) = rt.host.section_vars.replace(((decls, uids), arrays)) {
        for o in old { dec(o); }
    }
    arrays
}

/// What a run left, taken up by the native elaborator: its macro scope, metavariable context and trace messages; the
/// value or what it threw.
pub(super) struct Ran {
    /// The run's `Out`, whose remaining fields the entry reads.
    pub out: Owned,
    pub result: Result<O, crate::meta::Ex>,
}

/// An owned Lean object, released when dropped.
pub(super) struct Owned(pub O);

impl Drop for Owned {
    fn drop(&mut self) {
        dec(self.0);
    }
}

/// `FrameSpec.env`, the environment a run starts in.
pub(super) const SPEC_ENV: usize = 0;

/// `Out`'s fields: result, env, mctx, nextMacroScope, levelNames, pending, infoTrees, postponed, diagnostics?, traces.
pub(super) const OUT_ENV: usize = 1;
pub(super) const OUT_LEVEL_NAMES: usize = 4;
pub(super) const OUT_PENDING: usize = 5;
pub(super) const OUT_INFO_TREES: usize = 6;
const OUT_POSTPONED: usize = 7;
const OUT_DIAGNOSTICS: usize = 8;
const OUT_TRACES: usize = 9;

/// Share `Core.State.nextMacroScope` with the native elaborator across a callback.
pub(super) fn take_macro_scope(state: O) {
    let next = unsafe { unbx(ctor_get(*cell_val(state), 1)) };
    crate::elab::hygiene::advance_next_scope(next as u64);
}

pub(super) fn give_macro_scope(state: O) {
    unsafe {
        let mut st = *cell_val(state);
        let next = bx(crate::elab::hygiene::next_scope() as usize);
        if ctor_get(st, 1) == next {
            return;
        }
        if !is_exclusive(st) {
            let copy = copy_ctor(st);
            dec(st);
            st = copy;
        }
        ctor_set(st, 1, next);
        *cell_val(state) = st;
    }
}

/// Take up the `EST.Out.ok (Out α)` a runner returns (`r`, owned) of a run that started in environment `env0` and at
/// constants epoch `epoch0`: the next macro scope, the constants the run dropped, what the run's Lean code changed in the
/// environment's extensions (in a file build, as a command's are taken up: Lean code shares one environment with the code
/// it calls), the metavariable context, the info trees, and the value (borrowed from `Ran.out`) or the exception
/// (`exception`).
pub(super) fn finish<C: Core>(rt: &mut Rt<H<C>>, env0: &super::env::State, r: O, epoch0: usize) -> R<Ran> {
    let out = unsafe { ctor_get(r, 0) };
    inc(out);
    dec(r);
    let owned_out = Owned(out);
    let ran = |result| Ran { out: owned_out, result };
    unsafe {
        crate::elab::hygiene::advance_next_scope(unbx(ctor_get(out, 3)) as u64);
        super::env::frame_ended(rt, ctor_get(out, OUT_ENV));
        // What the frame added and dropped with its environment (`withoutModifyingEnv`, as `nativeEqTrue` does with
        // its auxiliary definition) leaves now, before a later kernel request makes it part of the module.
        if rt.host.exts.epoch() != epoch0 {
            super::forget_unseen(rt, epoch0, ctor_get(out, OUT_ENV)).map_err(lean_rt::interp::Trap)?;
        }
        if super::file_build() && rt.host.realizing.is_empty() {
            let recs = super::take_up_environment(rt, env0, ctor_get(out, OUT_ENV)).map_err(lean_rt::interp::Trap)?;
            rt.elab().take_records(recs).map_err(|x| lean_rt::interp::Trap(format!("{x:?}")))?;
        }
        state::sync(rt, ctor_get(out, 2))?;
        let levels = super::postponed::decode(rt, Ref::from_raw(ctor_get(out, OUT_POSTPONED)))?;
        rt.elab().m.replace_postponed_levels(levels);
        super::diagnostics::collect(rt, ctor_get(out, OUT_DIAGNOSTICS))?;
        // The info trees the run recorded, the native elaborator's where it ran the code.
        let trees = super::info::lean_trees(ctor_get(out, OUT_INFO_TREES));
        rt.elab().push_lean_info_trees(trees);
        // The traces the run added, the command's until it ends.
        super::traces::retain_frame_traces(rt, ctor_get(out, OUT_TRACES))?;
        let result = ctor_get(out, 0);
        if tag(result) == 1 {
            return Ok(ran(Ok(ctor_get(result, 0))));
        }
        let ex = ctor_get(result, 0);
        Ok(ran(Err(exception(rt, ex)?)))
    }
}

/// The Lean exception `ex` (borrowed) as the native elaborator's, as `Leap.exceptionInfo` classifies it: an error
/// keeps its `MessageData` and its reference as thrown, an internal exception its identity.
pub(super) fn exception<C: Core>(rt: &mut Rt<H<C>>, ex: O) -> R<crate::meta::Ex> {
    use crate::meta::Ex;
    unsafe {
        let f = rt.host.fns.exception_info;
        let r = rt.call_borrowing(f, &[ex as u64, bx(0) as u64])? as O;
        let info = Owned(super::env::est_value(rt, r, "an exception")?);
        let k = unbx(ctor_get(info.0, 0));
        let text = || str_ref(ctor_get(info.0, 1)).to_string();
        Ok(match k {
            // An error, or a runtime error (whose text native code reads, `Ex::is_runtime`).
            0 | 8 => {
                let reference = syntax::of_lean(&mut rt.host, ctor_get(ex, 0));
                let data = super::StructuredMessage::thrown(rt, ctor_get(ex, 1))?;
                Ex::Error(crate::meta::ErrMsg::thrown(reference, data, (k == 8).then(text)))
            }
            1 => Ex::Postpone,
            2 => Ex::Stuck,
            3 => Ex::UnsupportedSyntax,
            4 => Ex::Abort,
            6 => Ex::AbortTactic,
            7 => Ex::AbortTerm,
            _ => {
                let f = rt.find_str("Lean.Elab.isAutoBoundImplicitLocalException?").expect("auto-bound exception predicate");
                let opt = Owned(rt.call_borrowing(f, &[ex as u64])? as O);
                if is_scalar(opt.0) {
                    Ex::Internal(super::InternalException { value: super::env::State(super::env::retain_value(rt, ex)?), name: text() })
                } else {
                    Ex::AutoBound(syntax::native_name(&mut rt.host, ctor_get(opt.0, 0)))
                }
            }
        })
    }
}
