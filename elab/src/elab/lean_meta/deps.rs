#![forbid(unsafe_code)]
//! Declaration-fingerprint-guarded native fast paths for broadly used ecosystem dependencies
//! (Batteries, Aesop). Every replacement is bound via [`Rt::over_if_matches`] against the exact
//! structural `blake3` fingerprint of the Lean IR declaration it replaces; if a dependency changes,
//! leap automatically falls back to running the dependency's own Lean IR.

use super::handles;
use super::phm;
use super::terms::queries::name_tree_insert_prim;
use super::MetaHost;
type H<C> = MetaHost<C>;
use crate::core::Core;
use crate::expr::{E, Expr};
use lean_rt::interp::Rt;
use lean_rt::name::mix_hash;
use lean_rt::obj::Ref;
use lean_rt::views::{self as lean, LocalContext};
use rustc_hash::FxHashSet;
use smallvec::SmallVec;

const INSERT_NAME: &str = "Std.DTreeMap.Internal.Impl.insert._at_.Lean.registerNameMapExtension.spec_0._redArg";
const AESOP_HAS_UNKNOWN_FVAR_NAME: &str =
    "_private.Lean.Expr.0.Lean.Expr.hasAnyFVar.visit._at_._private.Aesop.RuleTac.GoalDiff.0.Aesop.hasUnknownFVar.spec_0";

/// Pinned structural IR hashes (`lean_rt::interp::decl_hash`) for the exact Batteries / Aesop versions supported.
const HASH_INSERT: [u8; 32] = [
    0x2a, 0x72, 0x12, 0xfa, 0x91, 0x02, 0xc9, 0x02, 0x01, 0xf1, 0x2a, 0xfe, 0xab, 0xc7, 0x4f, 0xca,
    0x14, 0x00, 0x94, 0x28, 0x51, 0x14, 0x31, 0x5e, 0xfb, 0x34, 0x2a, 0x66, 0x82, 0xe3, 0xc6, 0xa1,
];
const HASH_AESOP_HAS_UNKNOWN_FVAR: [u8; 32] = [182, 236, 191, 120, 220, 51, 87, 8, 231, 230, 82, 39, 126, 53, 93, 190, 185, 92, 82, 223, 69, 185, 180, 125, 65, 109, 158, 116, 114, 171, 27, 187];

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed_if_matches(INSERT_NAME, HASH_INSERT, name_tree_insert_prim::<C>().typed());
    rt.over_typed_if_matches(
        AESOP_HAS_UNKNOWN_FVAR_NAME,
        HASH_AESOP_HAS_UNKNOWN_FVAR,
        aesop_has_unknown_fvar::<C>(),
    );
}

#[inline(always)]
fn lctx_contains(root: Ref<'_, lean::PhmNode<lean::FVarId, lean::LocalDecl>>, fvar: Ref<'_, lean::Name>) -> bool {
    let h = mix_hash(0, lean_rt::name::hash(fvar));
    phm::phm_find(root, h, |k| Ok::<bool, ()>(lean_rt::name::eq(k, fvar)))
        .ok()
        .flatten()
        .is_some()
}

lean_rt::prim! {
    /// Aesop `Expr.hasAnyFVar.visit._at_.Aesop.hasUnknownFVar.spec_0 (lctx, e) -> Bool`.
    fn aesop_has_unknown_fvar[C: Core](rt: H<C>, lctx_raw: Ref, e_raw: Ref) -> bool {
        let Ok(lctx) = lctx_raw.downcast::<LocalContext>() else {
            return rt.fallback_fn((lctx_raw, e_raw));
        };
        let root = lctx.fvar_id_to_decl();

        enum Work<'a> {
            Engine(Expr),
            Lean(Ref<'a>),
        }

        let mut stack: SmallVec<[Work<'_>; 32]> = SmallVec::new();
        let mut seen_engine: FxHashSet<Expr> = FxHashSet::default();
        let mut seen_lean: FxHashSet<usize> = FxHashSet::default();

        if let Some(eng) = handles::expr_handle(&mut rt.host, e_raw)? {
            if !rt.host.elab_held().m.st_ref().has_fvar(eng) {
                return Ok(false);
            }
            stack.push(Work::Engine(eng));
        } else if !e_raw.is_external() {
            if e_raw.scalar_field::<u64>(e_raw.num_objs(), 0) & (1u64 << 40) == 0 {
                return Ok(false);
            }
            stack.push(Work::Lean(e_raw));
        } else {
            return rt.fallback_fn((lctx_raw, e_raw));
        }

        while let Some(item) = stack.pop() {
            match item {
                Work::Engine(e) => {
                    if !seen_engine.insert(e) {
                        continue;
                    }
                    let node = {
                        let st = rt.host.elab_held().m.st_ref();
                        if !st.has_fvar(e) {
                            continue;
                        }
                        st.get(e)
                    };
                    match node {
                        E::FVar(i) => {
                            let name = handles::fvar_name(&mut rt.host, i);
                            if !lctx_contains(root, name.borrow()) {
                                return Ok(true);
                            }
                        }
                        E::App(f, a) => {
                            stack.push(Work::Engine(a));
                            stack.push(Work::Engine(f));
                        }
                        E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                            stack.push(Work::Engine(b));
                            stack.push(Work::Engine(t));
                        }
                        E::Let(_, t, v, b, _) => {
                            stack.push(Work::Engine(b));
                            stack.push(Work::Engine(v));
                            stack.push(Work::Engine(t));
                        }
                        E::MData(_, x) | E::Proj(_, _, x) => {
                            stack.push(Work::Engine(x));
                        }
                        _ => {}
                    }
                }
                Work::Lean(o) => {
                    if o.is_external() {
                        if let Some(eng) = handles::expr_handle(&mut rt.host, o)? {
                            stack.push(Work::Engine(eng));
                            continue;
                        }
                        return rt.fallback_fn((lctx_raw, e_raw));
                    }
                    if !seen_lean.insert(o.addr()) {
                        continue;
                    }
                    if o.scalar_field::<u64>(o.num_objs(), 0) & (1u64 << 40) == 0 {
                        continue;
                    }
                    match o.tag() {
                        1 => {
                            let Ok(fid) = o.field(0).downcast::<lean::Name>() else {
                                return rt.fallback_fn((lctx_raw, e_raw));
                            };
                            if !lctx_contains(root, fid) {
                                return Ok(true);
                            }
                        }
                        5 => {
                            stack.push(Work::Lean(o.field(1)));
                            stack.push(Work::Lean(o.field(0)));
                        }
                        6 | 7 => {
                            stack.push(Work::Lean(o.field(2)));
                            stack.push(Work::Lean(o.field(1)));
                        }
                        8 => {
                            stack.push(Work::Lean(o.field(3)));
                            stack.push(Work::Lean(o.field(2)));
                            stack.push(Work::Lean(o.field(1)));
                        }
                        10 => {
                            stack.push(Work::Lean(o.field(1)));
                        }
                        11 => {
                            stack.push(Work::Lean(o.field(2)));
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(false)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::elab::lean_meta::lend::Lend;
    use crate::elab::lean_meta::env;
    use lean_rt::images::Images;
    use lean_rt::obj::{Any, Obj};
    use lean_rt::typed::Value;
    use std::path::PathBuf;

    use crate::elab::lean_meta as layer;

    fn with_dependency(module: &'static str, check: impl FnOnce(&mut Rt<H<crate::meta::Meta>>) + Send + 'static) {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(move || {
            let root = PathBuf::from(std::env::var_os("LEAP_VERIFY_LIB").unwrap());
            let images = Images::new(vec![root]);
            let ir = images.find_ir(module).unwrap().unwrap();
            let entries = Images::entries(ir.root(), "Lean.IR.declMapExt").unwrap()
                .downcast::<lean_rt::view::Array<lean::IrDecl>>().unwrap();
            layer::set_imports(&["Lean".into()]);
            let mut meta = layer::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            meta.rt.with_test_elab(&mut elab, |rt| {
                for decl in entries.iter() { rt.add_ir_decl(decl); }
                check(rt);
            });
        }).unwrap().join().unwrap();
    }

    fn replace_with_unreachable(rt: &mut Rt<H<crate::meta::Meta>>, name: &str) {
        let helper = rt.find_str(name).unwrap();
        let src = rt.fns[helper as usize].head.as_ref().unwrap().source().unwrap();
        let lean::IrDeclView::Fdecl(f) = src.view() else { panic!("expected a helper definition") };
        let replacement = Obj::<lean::IrDecl>::fdecl(
            f.f().to_owned(), f.xs().to_owned(), f.type_().to_owned(),
            Obj::<lean::IrFnBody>::unreachable(), f.info().to_owned(),
        );
        rt.replace_ir_decl(replacement.borrow());
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and the Batteries build in LEAP_VERIFY_LIB"]
    fn linter_traversal_uses_the_loaded_helper() {
        const HELPER: &str = "Batteries.Linter.UnnecessarySeqFocus.markUsedTactics";
        const WRAPPER: &str = "Batteries.Linter.UnnecessarySeqFocus.markUsedTacticsList";
        with_dependency("Batteries.Linter.UnnecessarySeqFocus", |rt| {
            let wrapper = rt.find_str(WRAPPER).unwrap();
            let env = env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
            let hole = Obj::<lean::InfoTree>::hole(Obj::<lean::Name>::of_str("goal"));
            let trees = layer::state::pa_push(layer::state::pa_empty(), hole);
            let empty = Obj::<lean::HashMapRaw<Any, Any>>::new(
                Obj::small(0), Obj::array_of((0..8).map(|_| Obj::<lean::AssocList<_, _>>::nil())),
            );
            let state = Obj::new_cell(empty.erase());
            let args = || vec![Value::Obj(env.clone()), Value::Obj(trees.clone().erase()),
                               Value::Obj(state.clone()), Value::Scalar(0)];
            rt.call_values(wrapper, args()).unwrap();
            replace_with_unreachable(rt, HELPER);
            let error = rt.call_values(wrapper, args()).err().expect("the changed helper must run");
            assert!(error.0.contains(HELPER), "{}", error.0);
        });
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and the Batteries build in LEAP_VERIFY_LIB"]
    fn name_map_imports_run_the_loaded_fold() {
        use lean_rt::views::TreeImpl;
        use layer::terms::queries::name_tree_value;
        const FOLD: &str = "_private.Init.Data.Array.Basic.0.Array.foldlMUnsafe.fold._at_.Lean.registerNameMapExtension.spec_2._redArg";
        with_dependency("Batteries.Lean.NameMapAttribute", |rt| {
            let build = rt.find_str("Lean.registerNameMapExtension._redArg._lam_3").unwrap();
            let insert = rt.find_str(INSERT_NAME).unwrap();
            assert!(rt.fns[insert as usize].host);
            let key = Obj::<lean::Name>::of_str("Attribute.key");
            let entries = Obj::array([2, 3].into_iter().map(|value| {
                let pair = Obj::ctor(0, [key.clone().erase(), Obj::scalar(value)], 0);
                Obj::array(std::iter::once(pair))
            }));
            let args = || vec![Value::Obj(entries.clone()), Value::Obj(Obj::scalar(0))];
            let tree = rt.call_values(build, args()).unwrap().downcast::<TreeImpl<lean::Name, Any>>().unwrap();
            assert_eq!(name_tree_value(tree.borrow(), key.borrow()).unwrap().unbox(), 3);
            replace_with_unreachable(rt, FOLD);
            let error = rt.call_values(build, args()).err().expect("the changed fold must run");
            assert!(error.0.contains(FOLD), "{}", error.0);
        });
    }
    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and the Aesop build in LEAP_VERIFY_LIB"]
    fn unknown_fvars_match_aesop_on_engine_and_lean_terms() {
        with_dependency("Aesop.RuleTac.GoalDiff", |rt| {
            let visit = rt.find_str(AESOP_HAS_UNKNOWN_FVAR_NAME).unwrap();
            assert!(rt.fns[visit as usize].host);
            let name = Obj::<lean::Name>::of_str("goal.x");
            let local = handles::undeclared_fvar(&mut rt.host, name.borrow());
            let engine = handles::term(&mut rt.host, local);
            let lean = handles::native_expr(rt, engine.borrow()).unwrap();
            let closed = layer::terms::mk_bvar(rt, 0).unwrap();
            let mixed = layer::terms::constructors::mk_app(rt, lean.clone(), engine.clone()).unwrap();
            let empty = layer::state::lctx_empty_obj();
            let populated = layer::state::lctx_mk_local_decl(
                empty.clone(), name.clone(), name, closed.clone(), 0, 0,
            );
            for (ctx, has_local) in [(empty, false), (populated, true)] {
                for (term, has_fvar) in [(&closed, false), (&engine, true), (&lean, true), (&mixed, true)] {
                    let args = || vec![Value::Obj(ctx.clone().erase()), Value::Obj(term.clone().erase())];
                    let expected = rt.call_ir_values_scalar(visit, args()).unwrap();
                    assert_eq!(expected != 0, has_fvar && !has_local);
                    assert_eq!(rt.call_values_scalar(visit, args()).unwrap(), expected);
                }
            }
        });
    }

}
