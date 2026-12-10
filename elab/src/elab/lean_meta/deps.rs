#![forbid(unsafe_code)]
//! Declaration-fingerprint-guarded native fast paths for broadly used ecosystem dependencies
//! (Batteries, Aesop). Every replacement is bound via [`Rt::over_if_matches`] against the exact
//! structural `blake3` fingerprint of the Lean IR declaration it replaces; if a dependency changes,
//! leap automatically falls back to running the dependency's own Lean IR.

use super::env::{self, Env};
use super::handles;
use super::phm;
use super::terms::queries::{name_tree_insert, name_tree_value, tree_leaf};
use super::MetaHost;
type H<C> = MetaHost<C>;
use crate::core::Core;
use crate::expr::{E, Expr};
use lean_rt::interp::Rt;
use lean_rt::name::{NameKey, NameMap, NameRef, mix_hash};
use lean_rt::obj::{Any, Identity, Obj, Ref};
use lean_rt::views::{self as lean, LocalContext, TreeImpl};
use rustc_hash::FxHashSet;
use smallvec::SmallVec;

pub const NAME_MAP_FIND_NAME: &str = "Lean.NameMapExtension.find?._redArg";
pub const NAME_MAP_LAM0_NAME: &str = "Lean.registerNameMapExtension._redArg._lam_0";
pub const NAME_MAP_LAM3_NAME: &str = "Lean.registerNameMapExtension._redArg._lam_3";
pub const AESOP_HAS_UNKNOWN_FVAR_NAME: &str =
    "_private.Lean.Expr.0.Lean.Expr.hasAnyFVar.visit._at_._private.Aesop.RuleTac.GoalDiff.0.Aesop.hasUnknownFVar.spec_0";

/// Pinned structural IR hashes (`lean_rt::interp::decl_hash`) for the exact Batteries / Aesop versions supported.
const HASH_NAME_MAP_FIND: [u8; 32] = [217, 74, 248, 160, 178, 146, 146, 178, 159, 110, 201, 32, 216, 42, 42, 6, 164, 90, 6, 210, 64, 55, 188, 196, 38, 65, 156, 69, 115, 149, 40, 146];
const HASH_NAME_MAP_LAM0: [u8; 32] = [199, 214, 138, 136, 142, 169, 232, 130, 113, 120, 48, 202, 233, 162, 161, 205, 245, 157, 49, 16, 97, 225, 118, 144, 232, 82, 44, 137, 72, 62, 2, 221];
const HASH_NAME_MAP_LAM3: [u8; 32] = [201, 223, 25, 253, 156, 78, 166, 215, 33, 121, 170, 48, 15, 238, 206, 214, 218, 104, 145, 185, 45, 0, 251, 228, 164, 25, 71, 129, 170, 86, 183, 244];
const HASH_AESOP_HAS_UNKNOWN_FVAR: [u8; 32] = [182, 236, 191, 120, 220, 51, 87, 8, 231, 230, 82, 39, 126, 53, 93, 190, 185, 92, 82, 223, 69, 185, 180, 125, 65, 109, 158, 116, 114, 171, 27, 187];

/// A closure may be interpreted from its captures only while its runtime ID still names the checked body.
struct VerifiedClosure {
    id: u32,
    body: Obj<lean::IrDecl>,
}

impl VerifiedClosure {
    fn find<C: Core>(rt: &Rt<H<C>>, name: &str, expected: [u8; 32]) -> Option<Self> {
        let id = rt.find_str(name)?;
        let body = rt.fns[id as usize].head.as_ref()?.source()?;
        (lean_rt::interp::decl_hash(body) == expected).then(|| Self { id, body: body.to_owned() })
    }

    fn current<C: Core>(&self, rt: &Rt<H<C>>) -> Option<u32> {
        if self.id as usize >= rt.fns.len() { return None; }
        let head = rt.fns[self.id as usize].head.as_ref()?;
        (head.source_addr() == self.body.borrow().addr()).then_some(self.id)
    }
}

#[derive(Default)]
pub(super) struct DepFnIds {
    entries: Option<(Option<VerifiedClosure>, Option<VerifiedClosure>)>,
}

impl DepFnIds {
    pub(super) fn clear(&mut self) {
        self.entries = None;
    }

    fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> (Option<u32>, Option<u32>) {
        if rt.host.exts.dep_fn_ids.entries.is_none() {
            rt.host.exts.dep_fn_ids.entries = Some((
                VerifiedClosure::find(rt, NAME_MAP_LAM0_NAME, HASH_NAME_MAP_LAM0),
                VerifiedClosure::find(rt, NAME_MAP_LAM3_NAME, HASH_NAME_MAP_LAM3),
            ));
        }
        let (add, imported) = rt.host.exts.dep_fn_ids.entries.as_ref().unwrap();
        (add.as_ref().and_then(|f| f.current(rt)), imported.as_ref().and_then(|f| f.current(rt)))
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed_if_matches(NAME_MAP_FIND_NAME, HASH_NAME_MAP_FIND, name_map_ext_find::<C>());
    rt.over_typed_if_matches(NAME_MAP_LAM3_NAME, HASH_NAME_MAP_LAM3, name_map_ext_build_tree::<C>());
    rt.over_typed_if_matches(
        AESOP_HAS_UNKNOWN_FVAR_NAME,
        HASH_AESOP_HAS_UNKNOWN_FVAR,
        aesop_has_unknown_fvar::<C>(),
    );
}

/// Look up `key` in a `NameMapExtension` thunk without forcing the imported `NameMap` RB-tree thunk.
fn lookup_name_map_thunk<C: Core>(
    rt: &mut Rt<H<C>>,
    mut thunk: Ref<'_>,
    key: Ref<'_, lean::Name>,
    lam0: Option<u32>,
    lam3: Option<u32>,
) -> Option<Obj> {
    let mut hops = 0usize;
    loop {
        if let Some(val) = thunk.thunk_value_ref() {
            let tree = val.downcast::<TreeImpl<lean::Name, Any>>().ok()?;
            return Some(
                name_tree_value(tree, key)
                    .map_or_else(Obj::none, |v| Obj::some(v.to_owned()))
                    .erase(),
            );
        }
        let closure = thunk.thunk_closure_ref()?;
        let (fun_id, captures) = closure.closure_captures()?;
        if Some(fun_id) == lam0 && captures.len() == 2 {
            let pair = captures[0];
            let k = pair.field(0).downcast::<lean::Name>().ok()?;
            if lean_rt::name::eq(k, key) {
                return Some(Obj::some(pair.field(1).to_owned()).erase());
            }
            thunk = captures[1];
            hops += 1;
            if hops > 4096 {
                return None;
            }
            continue;
        }
        if Some(fun_id) == lam3 && captures.len() == 1 {
            let arr = captures[0];
            let arr_id = arr.id();
            if let Some(entry) = rt.host.exts.name_map_ext_cache.get(&arr_id) {
                return Some(
                    entry
                        .1
                        .get(&NameRef(key))
                        .map_or_else(Obj::none, |v| Obj::some(v.clone()))
                        .erase(),
                );
            }
            let outer_n = arr.array_size();
            let mut total = 0usize;
            for i in 0..outer_n {
                total += arr.array_get(i).array_size();
            }
            let mut map: NameMap<Obj> = NameMap::with_capacity_and_hasher(total, Default::default());
            for i in 0..outer_n {
                let inner = arr.array_get(i);
                let inner_n = inner.array_size();
                for j in 0..inner_n {
                    let pair = inner.array_get(j);
                    let k = pair.field(0).downcast::<lean::Name>().ok()?;
                    map.insert(NameKey::of(k), pair.field(1).to_owned());
                }
            }
            let res = map
                .get(&NameRef(key))
                .map_or_else(Obj::none, |v| Obj::some(v.clone()))
                .erase();
            rt.host.exts.name_map_ext_cache.insert(arr_id, (Identity::new(arr.to_owned()), map));
            return Some(res);
        }
        return None;
    }
}

lean_rt::prim! {
    /// Batteries `Lean.NameMapExtension.find?._redArg (ext, env, name)`.
    fn name_map_ext_find[C: Core](rt: H<C>, ext: Ref, env: Obj, name: Ref) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let async_mode = ext.field(0).field(2);
        if !async_mode.is_scalar() || env::lean_states(checked_env.exts()) {
            return rt.fallback_fn((ext, env, name));
        }
        let Ok(key) = name.downcast::<lean::Name>() else {
            return rt.fallback_fn((ext, env, name));
        };
        let (lam0, lam3) = DepFnIds::resolve(rt);
        let thunk_obj = env::with_simple_state(rt, ext, checked_env, async_mode, |s| Ok(s.to_owned()))?;
        if let Some(res) = lookup_name_map_thunk(rt, thunk_obj.borrow(), key, lam0, lam3) {
            return Ok(res);
        }
        rt.fallback_fn((ext, env, name))
    }
}

lean_rt::prim! {
    /// Batteries `Lean.registerNameMapExtension._redArg._lam_3 (arr, unit)`: build Lean `NameMap` in Rust.
    fn name_map_ext_build_tree[C: Core](rt: H<C>, arr: Ref, unit: Obj) -> Obj {
        let mut tree: Obj<TreeImpl<lean::Name, Any>> = tree_leaf();
        let outer_n = arr.array_size();
        for i in 0..outer_n {
            let inner = arr.array_get(i);
            let inner_n = inner.array_size();
            for j in 0..inner_n {
                let pair = inner.array_get(j);
                let Ok(k) = pair.field(0).downcast::<lean::Name>() else {
                    return rt.fallback_fn((arr, unit));
                };
                tree = name_tree_insert(tree, k.to_owned(), pair.field(1).to_owned())?;
            }
        }
        Ok(tree.erase())
    }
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
    use lean_rt::images::Images;
    use lean_rt::typed::Value;
    use std::path::PathBuf;

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH and the Batteries build in LEAP_VERIFY_LIB"]
    fn linter_traversal_uses_the_loaded_helper() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            use crate::elab::lean_meta as layer;
            const HELPER: &str = "Batteries.Linter.UnnecessarySeqFocus.markUsedTactics";
            const WRAPPER: &str = "Batteries.Linter.UnnecessarySeqFocus.markUsedTacticsList";
            let root = PathBuf::from(std::env::var_os("LEAP_VERIFY_LIB").unwrap());
            let images = Images::new(vec![root]);
            let ir = images.find_ir("Batteries.Linter.UnnecessarySeqFocus").unwrap().unwrap();
            let entries = Images::entries(ir.root(), "Lean.IR.declMapExt").unwrap()
                .downcast::<lean_rt::view::Array<lean::IrDecl>>().unwrap();

            layer::set_imports(&["Lean".into()]);
            let mut meta = layer::Meta::<crate::meta::Meta>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(crate::meta::Meta::new(
                crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default(),
            ));
            meta.rt.with_test_elab(&mut elab, |rt| {
                for decl in entries.iter() {
                    rt.add_ir_decl(decl);
                }
                let wrapper = rt.find_str(WRAPPER).unwrap();
                let helper = rt.find_str(HELPER).unwrap();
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
                let src = rt.fns[helper as usize].head.as_ref().unwrap().source().unwrap();
                let lean::IrDeclView::Fdecl(f) = src.view() else { panic!("expected a helper definition") };
                let replacement = Obj::<lean::IrDecl>::fdecl(
                    f.f().to_owned(), f.xs().to_owned(), f.type_().to_owned(),
                    Obj::<lean::IrFnBody>::unreachable(), f.info().to_owned(),
                );
                rt.replace_ir_decl(replacement.borrow());
                let error = rt.call_values(wrapper, args()).err().expect("the changed helper must run");
                assert!(error.0.contains(HELPER), "{}", error.0);
            });
        }).unwrap().join().unwrap();
    }
}
