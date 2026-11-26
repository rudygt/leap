//! Transfer native inference events into Lean's Meta.Diagnostics at the end of a Meta call or scope.
use crate::elab::lean_meta::lend::Lend as _;
use super::*;
use crate::elab::app::IdentComponent;
use crate::expr::Expr;
use crate::meta::diagnostics::{PendingFailure, Reduction};

fn counters<C: Core>(rt: &mut Rt<MetaHost<C>>, counts: rustc_hash::FxHashMap<Name, u64>) -> Obj {
    Obj::array(counts.into_iter().map(|(name, count)| {
        let name = syntax::lean_name(&mut rt.host, name);
        let name = unsafe { Ref::from_raw(name) }.to_owned();
        let count = unsafe { Obj::from_raw(lean_rt::prims::num::mk_nat_u64(count)) };
        Obj::ctor(0, [name, count], 0)
    }))
}

fn encode<C: Core>(rt: &mut Rt<MetaHost<C>>, events: Reduction) -> lean_rt::interp::R<Obj> {
    let mut pending = Vec::with_capacity(events.pending.len());
    for failure in events.pending {
        let args = match failure {
            PendingFailure::Native(ty, msg) => {
                let ty = handles::expr(&mut rt.host, ty);
                let msg = msg.structure().expect("synthesis diagnostic has a reader").data(rt)?;
                [ty, unsafe { Obj::from_raw(msg.into_object()) }]
            }
            PendingFailure::Lean(ty, msg) => [ty, msg],
        };
        pending.push(Obj::ctor(0, args, 0));
    }
    Ok(Obj::ctor(0, [
        counters(rt, events.unfolded), counters(rt, events.axioms),
        counters(rt, events.heuristics), counters(rt, events.instances),
        Obj::array(pending.into_iter()),
    ], 0))
}

pub(super) fn publish<C: Core>(rt: &mut Rt<MetaHost<C>>, cell: O, reduction: Reduction) -> lean_rt::interp::R<()> {
    if reduction.is_empty() { return Ok(()); }
    let events = encode(rt, reduction)?;
    let f = fun(rt, "Leap.addNativeDiagnostics");
    let st = unsafe { *cell_val(cell) };
    let updated = rt.call_borrowing(f, &[st as u64, events.borrow().raw() as u64])?;
    unsafe { *cell_val(cell) = updated as O; }
    dec(st);
    Ok(())
}

/// A fresh interpreted frame carries its unreported events back to the enclosing native state.
pub(super) fn collect<C: Core>(rt: &mut Rt<MetaHost<C>>, reduction: O) -> lean_rt::interp::R<()> {
    if is_scalar(reduction) { return Ok(()); }
    unsafe {
        let events = ctor_get(reduction, 0);
        let decode = |rt: &mut Rt<MetaHost<C>>, field| {
            let array = ctor_get(events, field);
            (0..array_size(array)).map(|i| {
                let p = array_get(array, i);
                let name = syntax::native_name(&mut rt.host, ctor_get(p, 0));
                (name, lean_rt::prims::num::nat_u64(ctor_get(p, 1)))
            }).collect::<Vec<_>>()
        };
        let unfolded = decode(rt, 0);
        let axioms = decode(rt, 1);
        let heuristics = decode(rt, 2);
        let instances = decode(rt, 3);
        let failures = ctor_get(events, 4);
        let mut pending = Vec::with_capacity(array_size(failures));
        for i in 0..array_size(failures) {
            let pair = array_get(failures, i);
            let ty = Obj::from_raw(env::retain_value(rt, ctor_get(pair, 0))?);
            let message = Obj::from_raw(env::retain_value(rt, ctor_get(pair, 1))?);
            pending.push(PendingFailure::Lean(ty, message));
        }
        let native = rt.elab().m.reduction_diagnostics();
        for (counts, incoming) in [
            (&mut native.unfolded, unfolded), (&mut native.axioms, axioms),
            (&mut native.heuristics, heuristics), (&mut native.instances, instances),
        ] {
            for (name, count) in incoming {
                *counts.entry(name).or_default() += count;
            }
        }
        native.pending.extend(pending);
        Ok(())
    }
}

impl<C: Core> Elab<C> {
    /// Check only the resolution being elaborated, so speculative application branches own their messages.
    pub(in crate::elab) fn check_term_deprecation(&mut self, reference: &Stx, e: Expr, component: Option<IdentComponent>, allow_suggestion: bool) -> R<()> {
        if self.check_deprecated == crate::elab::DeprecationCheck::None { return Ok(()); }
        let Some(name) = self.m.st_ref().head_const(e) else { return Ok(()); };
        let (module, lctx) = (self.module, self.m.lctx());
        let reference = if reference.is_missing() { self.get_ref().clone() } else { reference.clone() };
        let Some(mut meta) = Meta::enter(self) else { return Ok(()); };
        let rt = &mut meta.rt;
        let result = (|| -> R<()> {
            let env = env::environment(rt, module).map_err(crate::meta::Ex::trap)?;
            let name = syntax::lean_name(&mut rt.host, name);
            let lookup = fun(rt, "Leap.isDeprecatedDecl");
            if rt.call_borrowing(lookup, &[env.0 as u64, name as u64]).map_err(crate::meta::Ex::trap)? == 0 { return Ok(()); }
            let none = || Obj::scalar(0);
            let component = component.map_or_else(none, |component| {
                let fields = component.fields.map_or_else(none, |n| Obj::ctor(1, [Obj::scalar(n)], 0));
                let pair = Obj::ctor(0, [Obj::scalar(component.index), fields], 0);
                Obj::ctor(1, [pair], 0)
            });
            messages::run_frame(rt, &reference, lctx, &[], |rt, spec| {
                let check = fun(rt, "Leap.checkTermDeprecation");
                rt.call_borrowing(check, &[spec as u64, name as u64, component.borrow().raw() as u64, allow_suggestion as u64, bx(0) as u64])
            }).map(drop)
        })();
        drop(meta);
        result
    }

    pub(in crate::elab) fn report_reduction_diagnostics(&mut self) -> R<()> {
        if !self.m.opts().diagnostics || self.m.reduction_diagnostics().is_empty() { return Ok(()); }
        let reduction = std::mem::take(self.m.reduction_diagnostics());
        let reference = self.get_ref().clone();
        let lctx = self.m.lctx();
        let mut meta = Meta::enter(self).ok_or_else(|| crate::meta::Ex::error("reduction diagnostics require the Lean meta layer"))?;
        let rt = &mut meta.rt;
        let result = messages::run_frame(rt, &reference, lctx, &[], |rt, spec| {
            let events = encode(rt, reduction)?;
            let f = fun(rt, "Leap.reportNativeDiagnostics");
            rt.call_borrowing(f, &[spec as u64, events.borrow().raw() as u64, bx(0) as u64])
        });
        drop(meta);
        result.map(drop)
    }
}
