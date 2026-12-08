//! Name-keyed staged maps: imported hash buckets and a persistent map of local entries.
#![forbid(unsafe_code)]
use super::*;
use lean_rt::name::{eq as name_eq, hash as name_hash};

const CONTAINS: &str = "Lean.SMap.contains._at_.Lean.isClass.spec_0";
const FIND: [&str; 2] = [
    "Lean.SMap.find?._at_.Lean.ScopedEnvExtension.ScopedEntries.insert.spec_0",
    "Lean.SMap.find?._at_.Lean.Compiler.LCNF.Simp.ConstantFold.applyFolders.spec_0",
];

#[inline]
fn imported<'a>(map: Ref<'a, lean::HashMapRaw<lean::Name, Any>>, key: Ref<'_, lean::Name>, hash: u64) -> Option<Ref<'a>> {
    let buckets = map.buckets();
    let fold = hash ^ (hash >> 32);
    let index = ((fold ^ (fold >> 16)) as usize) & (buckets.len() - 1);
    let Some(mut list) = buckets.get(index) else { return None };
    while let lean::AssocListView::Cons(c) = list.view() {
        if name_eq(c.key(), key) { return Some(c.value()); }
        list = c.tail();
    }
    None
}

#[inline]
fn local<'a>(map: Ref<'a, lean::PersistentHashMap<lean::Name, Any>>, key: Ref<'_, lean::Name>, hash: u64) -> Option<Ref<'a>> {
    super::super::phm::phm_find(map, hash, |other| Ok::<_, std::convert::Infallible>(name_eq(key, other)))
        .unwrap().map(|(_, value)| value)
}

#[inline]
fn lookup<'a>(map: Ref<'a, lean::SMap<lean::Name, Any>>, key: Ref<'_, lean::Name>) -> Option<Ref<'a>> {
    let hash = name_hash(key);
    if map.field0() {
        imported(map.field1(), key, hash)
    } else {
        local(map.field2(), key, hash).or_else(|| imported(map.field1(), key, hash))
    }
}

/// Lean's class queries read the state of this environment, including local extension versions: `f` of the entry for
/// `name` in map `map` (0: classes, 1: out-level parameters) of the class extension's state in `env` (both borrowed).
fn class_entry<C: Core, T>(
    rt: &mut Rt<H<C>>,
    env: Ref<'_>,
    name: Ref<'_>,
    map: usize,
    f: impl FnOnce(Option<Ref<'_>>) -> T,
) -> R<Option<T>> {
    let checked = super::Env::resolve(rt, env)?;
    if !checked.engine() {
        return Ok(None);
    }
    let p = match rt.host.exts.class_extension {
        Some(p) => p,
        None => {
            let f = rt.find_str("Lean.classExtension").expect("class extension");
            let p = rt.call_values(f, Vec::new())?.persist();
            rt.host.exts.class_extension = Some(p);
            p
        }
    };
    let mode = p.field(0).field(2);
    let key = name.downcast::<lean::Name>().map_err(Trap)?;
    super::with_simple_state(rt, p, checked, mode, |s| {
        let smap = s.field(map).downcast::<lean::SMap<lean::Name, Any>>().map_err(Trap)?;
        Ok(Some(f(lookup(smap, key))))
    })
}

/// An entry's positions, an `Option`.
fn positions(value: Option<Ref<'_>>) -> Obj {
    value.map_or_else(|| Obj::scalar(0), |value| some_obj(value.to_owned()))
}

/// Whether an entry has out-parameters.
fn has_out(value: Option<Ref<'_>>) -> bool {
    value.is_some_and(|value| value.array_size() != 0)
}

lean_rt::prim! {
    /// `isClass (env) (n : @&)`.
    fn is_class[C: Core](rt: H<C>, env: Obj, name: Ref) -> bool {
        match class_entry(rt, env.borrow(), name, 0, |v| v.is_some())? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    fn is_class_boxed[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        match class_entry(rt, env.borrow(), name.borrow(), 0, |v| Obj::scalar(v.is_some() as usize))? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    /// `getOutParamPositions? (env) (n : @&)`.
    fn out_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> Obj {
        match class_entry(rt, env.borrow(), name, 0, positions)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    /// `getOutLevelParamPositions? (env) (n : @&)`.
    fn out_level_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> Obj {
        match class_entry(rt, env.borrow(), name, 1, positions)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    /// `hasOutParams (env) (n : @&)`.
    fn has_out_params[C: Core](rt: H<C>, env: Obj, name: Ref) -> bool {
        match class_entry(rt, env.borrow(), name, 0, has_out)? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}
lean_rt::prim! {
    fn has_out_params_boxed[C: Core](rt: H<C>, env: Obj, name: Obj) -> Obj {
        match class_entry(rt, env.borrow(), name.borrow(), 0, |v| Obj::scalar(has_out(v) as usize))? {
            Some(v) => Ok(v),
            None => rt.fallback_fn((env, name)),
        }
    }
}

fn find<C: Core>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = a.len();
    let Some([map, key]) = rt.object_args(a, [n - 2, n - 1]) else {
        return rt.fallback(a);
    };
    let map = map.downcast::<lean::SMap<lean::Name, Any>>().map_err(Trap)?;
    let key = key.downcast::<lean::Name>().map_err(Trap)?;
    Ok(positions(lookup(map, key)).into_raw() as u64)
}

fn contains<C: Core, const BOXED: bool>(rt: &mut Rt<H<C>>, a: &[u64]) -> R<u64> {
    let n = a.len();
    let Some([map, key]) = rt.object_args(a, [n - 2, n - 1]) else {
        return rt.fallback(a);
    };
    let map = map.downcast::<lean::SMap<lean::Name, Any>>().map_err(Trap)?;
    let key = key.downcast::<lean::Name>().map_err(Trap)?;
    let hash = name_hash(key);
    let found = imported(map.field1(), key, hash).is_some()
        || (!map.field0() && local(map.field2(), key, hash).is_some());
    Ok(if BOXED { Obj::scalar(found as usize).into_raw() as u64 } else { found as u64 })
}

lean_rt::prim! {
    /// `getAliases (env) (a : @&) (skipProtected)`.
    fn get_aliases[C: Core](rt: H<C>, _env: Obj, name: Ref, skip_protected: u8) -> Obj {
        Ok(aliases(rt, name, skip_protected & 1 != 0))
    }
}
lean_rt::prim! {
    fn get_aliases_boxed[C: Core](rt: H<C>, _env: Obj, name: Obj, skip_protected: Obj) -> Obj {
        Ok(aliases(rt, name.borrow(), skip_protected.borrow().unbox() != 0))
    }
}

/// The aliases of `name` (borrowed), a `List Name`.
fn aliases<C: Core>(rt: &mut Rt<H<C>>, name: Ref<'_>, skip_protected: bool) -> Obj {
    let key = super::super::syntax::native_name_ref(&mut rt.host, name);
    let targets: Vec<crate::name::Name> = {
        let info = rt.elab().m.info();
        info.alias_targets(key).into_iter().filter(|t| !skip_protected || !info.protected.contains(t)).collect()
    };
    let mut list = Obj::scalar(0);
    for t in targets.into_iter().rev() {
        let head = super::super::syntax::lean_name_owned(&mut rt.host, t).erase();
        list = Obj::ctor(1, [head, list], 0);
    }
    list
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Lean.isClass", is_class::<C>());
    rt.over_typed("Lean.isClass._boxed", is_class_boxed::<C>());
    rt.over_typed("Lean.getOutParamPositions?", out_params::<C>());
    rt.over_typed("Lean.getOutLevelParamPositions?", out_level_params::<C>());
    rt.over_typed("Lean.hasOutParams", has_out_params::<C>());
    rt.over_typed("Lean.hasOutParams._boxed", has_out_params_boxed::<C>());
    rt.over_typed("Lean.getAliases", get_aliases::<C>());
    rt.over_typed("Lean.getAliases._boxed", get_aliases_boxed::<C>());
    // `find` and `contains` serve each variant's arity.
    for suffix in ["", "._redArg"] {
        for name in FIND { rt.over(&format!("{name}{suffix}"), find, Own::Borrow); }
        rt.over(&format!("{CONTAINS}{suffix}"), contains::<C, false>, Own::Borrow);
        for name in FIND { rt.over(&format!("{name}{suffix}._boxed"), find, Own::Borrow); }
        rt.over(&format!("{CONTAINS}{suffix}._boxed"), contains::<C, true>, Own::Borrow);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use super::super::super::phm::{Keys, phm_insert};
    use lean_rt::typed::Value;

    struct Names;
    impl Keys<lean::Name> for Names {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: Ref<'_, lean::Name>) -> Result<u64, Self::Error> { Ok(name_hash(key)) }
        fn equal(&mut self, a: Ref<'_, lean::Name>, b: Ref<'_, lean::Name>) -> Result<bool, Self::Error> { Ok(name_eq(a, b)) }
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn class_queries_follow_saved_extension_versions() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(), crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.host.set_test_elab(&mut elab);
            let rt = &mut layer.rt;
            let initial = super::super::environment(rt, Name::ANON).unwrap().into_obj();
            let extension = rt.find_str("Lean.classExtension").unwrap();
            let p = rt.call_values(extension, Vec::new()).unwrap();
            let ext = p.borrow().field(0);
            let base = super::super::state(rt, ext, 0).unwrap();
            let payload = base.ref_handle().field(1);
            let add = super::super::super::fun(rt, "Lean.ClassState.addEntry");
            let name = Obj::<lean::Name>::of_str("ClassTest.C").erase();
            let mut branches = Vec::new();
            for out_params in [vec![], vec![0usize, 2]] {
                let entry = Obj::ctor(0, [
                    name.clone(),
                    Obj::array(out_params.into_iter().map(Obj::scalar)),
                    Obj::array([Obj::scalar(1)].into_iter()),
                ], 0);
                let value = rt.call_values(add, vec![Value::Obj(payload.field(1).to_owned()), Value::Obj(entry)]).unwrap();
                let updated = State::from(Obj::ctor(0, [
                    base.ref_handle().field(0).to_owned(),
                    Obj::ctor(0, [payload.field(0).to_owned(), value], 0),
                ], 0));
                let mut states = ExtensionStates::default();
                states.insert(super::super::ext_idx(ext), updated);
                let version = rt.host.exts.push_version(states, 0);
                let mut kernel = initial.borrow().field(0).field(0).copy_ctor();
                kernel.set(3, version);
                let checked = Obj::completed_task(kernel.clone(), rt.tasks.owner_id());
                let mut env = initial.borrow().copy_ctor();
                env.set(0, Obj::ctor(0, [kernel.clone(), kernel], 0));
                env.set(2, checked);
                branches.push(env);
            }
            let names = [name, Obj::<lean::Name>::of_str("Inhabited").erase(), Obj::<lean::Name>::of_str("ClassTest.absent").erase()];
            for (query, returns_obj) in [
                ("Lean.isClass", false),
                ("Lean.isClass._boxed", true),
                ("Lean.getOutParamPositions?", true),
                ("Lean.getOutLevelParamPositions?", true),
                ("Lean.hasOutParams", false),
                ("Lean.hasOutParams._boxed", true),
            ] {
                let f = super::super::super::fun(rt, query);
                for source in [&initial, &branches[0], &branches[1], &branches[0], &initial] {
                    for n in &names {
                        let args = || vec![Value::Obj(source.clone()), Value::Obj(n.clone())];
                        if returns_obj {
                            let expected = rt.call_ir_values(f, args()).unwrap();
                            let actual = rt.call_values(f, args()).unwrap();
                            if query.ends_with('?') {
                                assert_eq!(actual.borrow().is_scalar(), expected.borrow().is_scalar(), "{query}");
                                if expected.borrow().is_scalar() {
                                    assert!(actual.borrow().same(expected.borrow()));
                                } else {
                                    let (a, e) = (actual.borrow().field(0), expected.borrow().field(0));
                                    assert_eq!(a.array_size(), e.array_size());
                                    for i in 0..a.array_size() { assert!(a.array_get(i).same(e.array_get(i))); }
                                }
                            } else {
                                assert!(actual.borrow().same(expected.borrow()), "{query}");
                            }
                        } else {
                            let expected = rt.call_ir_values_scalar(f, args()).unwrap();
                            let actual = rt.call_values_scalar(f, args()).unwrap();
                            assert_eq!(actual, expected, "{query}");
                        }
                    }
                }
            }
            rt.host.set_test_elab(std::ptr::null_mut());
        }).unwrap().join().unwrap();
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn staged_name_maps_match_lean_with_shadowing_collisions_and_both_stages() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::super::Meta::<Native>::load().expect("meta image");
            let rt = &mut layer.rt;
            let names: Vec<Obj<lean::Name>> = (0..128).map(|i| Obj::<lean::Name>::of_str(&format!("keys.κ{i}"))).collect();
            let mut buckets: Vec<Obj<lean::AssocList<lean::Name, Any>>> = (0..16).map(|_| Obj::<lean::AssocList<_, _>>::nil()).collect();
            for (i, key) in names.iter().enumerate().take(96) {
                let hash = name_hash(key.borrow());
                let fold = hash ^ (hash >> 32);
                let index = ((fold ^ (fold >> 16)) as usize) & 15;
                let tail = std::mem::replace(&mut buckets[index], Obj::<lean::AssocList<_, _>>::nil());
                buckets[index] = Obj::<lean::AssocList<_, _>>::cons(key.clone(), Obj::scalar(i), tail);
            }
            let imported = Obj::<lean::HashMapRaw<lean::Name, Any>>::new(
                Obj::small(96),
                Obj::<lean_rt::view::Array<_>>::array_of(buckets.into_iter()),
            );
            let mut local = Obj::ctor(0, [Obj::array((0..32).map(|_| Obj::scalar(2)))], 0)
                .downcast::<lean::PersistentHashMap<lean::Name, Any>>().unwrap();
            for (i, key) in names.iter().enumerate().take(112).skip(64) {
                local = phm_insert(&mut Names, local, name_hash(key.borrow()), 1, key.clone(), Obj::scalar(i + 200)).unwrap();
            }
            for stage in [false, true] {
                let map = Obj::<lean::SMap<lean::Name, Any>>::new(stage, imported.clone(), local.clone()).erase();
                for suffix in ["", "._redArg", "._boxed", "._redArg._boxed"] {
                    for (name, contains_) in FIND.into_iter().map(|n| (n, false)).chain([(CONTAINS, true)]) {
                        let f = super::super::super::fun(rt, &format!("{name}{suffix}"));
                        let returns_obj = !contains_ || suffix.ends_with("._boxed");
                        for key in &names {
                            let args = || {
                                let mut a = vec![Value::Obj(map.clone()), Value::Obj(key.clone().erase())];
                                if !suffix.starts_with("._redArg") { a.insert(0, Value::Obj(Obj::scalar(0))); }
                                a
                            };
                            if returns_obj {
                                let expected = rt.call_ir_values(f, args()).unwrap();
                                let actual = rt.call_values(f, args()).unwrap();
                                if contains_ || expected.borrow().is_scalar() {
                                    assert!(actual.borrow().same(expected.borrow()));
                                } else {
                                    assert!(!actual.borrow().is_scalar());
                                    assert!(actual.borrow().field(0).same(expected.borrow().field(0)));
                                }
                            } else {
                                let expected = rt.call_ir_values_scalar(f, args()).unwrap();
                                let actual = rt.call_values_scalar(f, args()).unwrap();
                                assert_eq!(actual, expected);
                            }
                        }
                    }
                }
            }
        }).unwrap().join().unwrap();
    }
}
