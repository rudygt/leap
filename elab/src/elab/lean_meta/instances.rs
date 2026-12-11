//! The instances Lean code's environment adds to the module's, skipping the maps' shared branches.
#![forbid(unsafe_code)]
use super::{MetaHost, env::State};
use crate::core::Core;
use lean_rt::{calls, interp::{R, Rt}, obj::*, typed::Erased, view::{Array, Nat, Prod}};
use lean_rt::views::{self as lean, PhmNode};

type H<C> = MetaHost<C>;
pub(super) const EXTENSION: &str = "Lean.Meta.instanceExtension";

/// The instances `top` adds to `below`, the instance maps of two scopes: each one's name and priority.
fn added_names(top: Ref<'_, PhmNode<Any, Any>>, below: Ref<'_, PhmNode<Any, Any>>) -> Obj<Array<Prod<Any, Any>>> {
    let mut changes = Vec::new();
    let mut removed = false;
    super::phm::phm_diff::<Any, Any>(Some(below), top, &|a, b| lean_rt::name::eq(a.downcast().expect("instance name"), b.downcast().expect("instance name")), &mut changes, &mut removed);
    let pairs: Vec<_> = changes.into_iter().filter(|(_, _, old)| old.is_none())
        .map(|(name, entry, _)| Obj::pair(name.to_owned(), entry.field(2).to_owned())).collect();
    Obj::array_of(pairs.into_iter())
}

/// The instance map of the innermost scope of the instance extension's state in `env`, when `env` has a scope.
fn top_instances<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Option<Obj<PhmNode<Any, Any>>>> {
    let extension = calls::instance_extension(rt)?;
    let persistent = extension.borrow().ext().erase().downcast::<lean::PersistentEnvExtension<Any, Any, Any>>().map_err(lean_rt::interp::Trap)?;
    let mode = persistent.to_env_extension().async_mode();
    let state = calls::pext_get_state(rt, Obj::scalar(0), persistent, env.to_owned(), mode, Obj::<lean::Name>::anonymous_impl(), false)?;
    let stack = state.borrow().field(0);
    if stack.is_scalar() { return Ok(None); }
    let map = stack.field(0).field(0).field(1).downcast::<PhmNode<Any, Any>>().map_err(lean_rt::interp::Trap)?;
    Ok(Some(map.to_owned()))
}

/// `Leap.addedInstances env₀ env`: the instances `env`'s innermost scope adds to `env₀`'s.
fn added_instances_of<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Obj<Array<Prod<Any, Any>>>> {
    let (Some(top), Some(top0)) = (top_instances(rt, env)?, top_instances(rt, env0)?) else {
        return Ok(Obj::array_of(std::iter::empty()));
    };
    Ok(added_names(top.borrow(), top0.borrow()))
}

/// The changed instance leaves and scope sets of Lean's caller environment `env` over `env0` (both borrowed).
pub(super) fn view_change<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Option<crate::info::InstanceViewChange>> {
    let change = calls::instance_view_change(rt, env0.to_owned(), env.to_owned())?;
    change.borrow().get().map(|c| decode_view_change(rt, c)).transpose()
}

/// Changes to the enclosing scopes a forwarded command returned, outermost first.
pub(super) fn scope_changes<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Vec<(usize, crate::info::InstanceViewChange)>> {
    let changes = calls::instance_scope_changes(rt, env0.to_owned(), env.to_owned())?;
    changes.borrow().iter().map(|change| {
        let depth = small(change.fst(), "instance scope depth out of range")?;
        Ok((depth, decode_view_change(rt, change.snd())?))
    }).collect()
}

fn small<T: TryFrom<u64>>(n: Ref<'_, Nat>, what: &str) -> R<T> {
    n.to_machine().ok_or_else(|| lean_rt::interp::Trap(what.into()))
}

fn decode_names<C: Core>(rt: &mut Rt<H<C>>, names: Ref<'_, Array<lean::Name>>) -> Vec<crate::name::Name> {
    names.iter().map(|n| super::syntax::native_name_ref(&mut rt.host, n)).collect()
}

fn decode_view_change<C: Core>(rt: &mut Rt<H<C>>, change: Ref<'_, lean::LeapInstanceViewChange>) -> R<crate::info::InstanceViewChange> {
    use crate::info::{InstanceLeafChange, InstanceViewChange};
    let opened = decode_names(rt, change.opened());
    let closed = decode_names(rt, change.closed());
    let erased = decode_names(rt, change.erased());
    let restored = decode_names(rt, change.restored());
    let leaves = change.leaves().iter().map(|leaf| {
        let keys = leaf.fst().iter().map(|k| k.as_str().to_owned()).collect();
        let values = leaf.snd().iter().map(|value| {
            let name = super::syntax::native_name_ref(&mut rt.host, value.fst());
            let data = value.snd();
            let priority = small(data.fst(), "instance priority out of range")?;
            let order = data.snd().iter().map(|i| small(i, "instance argument index out of range")).collect::<R<_>>()?;
            Ok((name, priority, order))
        }).collect::<R<_>>()?;
        Ok(InstanceLeafChange { keys, values })
    }).collect::<R<_>>()?;
    Ok(InstanceViewChange { leaves, opened, closed, erased, restored })
}

lean_rt::prim! {
    /// `Leap.addedInstances (env₀ env)`.
    fn added_instances[C: Core](rt: H<C>, env0: Obj, env: Obj) -> Obj {
        added_instances_of(rt, env0.borrow(), env.borrow()).map(Obj::erase)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed("Leap.addedInstances", added_instances::<C>());
}

#[cfg(test)]
mod tests {
    use crate::elab::lean_meta::lend::Lend as _;
    use super::*;
    use lean_rt::typed::Value;

    struct NameKeys;
    impl super::super::phm::Keys<Any> for NameKeys {
        type Error = std::convert::Infallible;
        fn hash(&mut self, key: Ref) -> Result<u64, Self::Error> { Ok(lean_rt::name::hash(key.downcast().expect("instance name"))) }
        fn equal(&mut self, a: Ref, b: Ref) -> Result<bool, Self::Error> { Ok(lean_rt::name::eq(a.downcast().expect("instance name"), b.downcast().expect("instance name"))) }
    }

    fn insert(root: Obj<lean::PersistentHashMap<Any, Any>>, i: usize, kind: u8) -> Obj<lean::PersistentHashMap<Any, Any>> {
        let name = Obj::<lean::Name>::of_str(&format!("LocalInstances.entry{i}")).erase();
        let array = Obj::array(std::iter::empty());
        let mut entry = Obj::ctor(0, [array.clone(), Obj::scalar(0), Obj::scalar(i + 10), Obj::scalar(0), array], 1);
        entry.set_scalar_field::<u8>(5, 0, kind);
        let hash = lean_rt::name::hash(name.borrow().downcast().expect("instance name"));
        super::super::phm::phm_insert::<Any, Any, _>(&mut NameKeys, root, hash, 1, name, entry).unwrap()
    }

    #[test]
    #[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
    fn added_instance_differences_match_lean_in_fold_order() {
        std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
            type Native = crate::meta::Meta;
            super::super::set_imports(&["Lean".into()]);
            let mut layer = super::super::Meta::<Native>::load().expect("meta image");
            let mut elab = crate::elab::Elab::new(Native::new(crate::env::Store::empty(),
                crate::env::Env::new(Vec::new()), crate::info::Info::default()));
            layer.rt.with_test_elab(&mut elab, |rt| {
                let env = super::super::env::environment(rt, crate::name::Name::ANON).unwrap().into_obj();
                let extension = calls::instance_extension(rt).unwrap();
                let set_state = super::super::fun(rt, "Lean.PersistentEnvExtension.setState._redArg");
                let pure = super::super::fun(rt, "Leap.addedInstances");
                let persistent = extension.borrow().erase().field(1);
                let mode = persistent.field(0).field(2);
                let persistent_ref = persistent.downcast::<lean::PersistentEnvExtension<Any, Any, Any>>().unwrap();
                let state = calls::pext_get_state(rt, Obj::scalar(0), persistent_ref, env.clone(), mode,
                    Obj::<lean::Name>::anonymous_impl(), false).unwrap();
                let instance = Obj::scalar(0);
                let empty = calls::phm_empty(rt, Erased, Erased, instance.borrow(), instance.borrow()).unwrap()
                    .erase().downcast::<lean::PersistentHashMap<Any, Any>>().unwrap();
                let mut below = empty.clone();
                for i in 0..300 { below = insert(below, i, (i % 3) as u8); }
                let mut top = below.clone();
                for i in (100..500).step_by(3) { top = insert(top, i, (i % 3) as u8); }
                let independent = insert(empty.clone(), 1, 1);
                let with_stack = |rt: &mut Rt<H<Native>>, maps: &[&Obj<lean::PersistentHashMap<Any, Any>>]| {
                    let mut stack = Obj::scalar(0);
                    for &map in maps.iter().rev() {
                        let instances = Obj::ctor(0, [Obj::scalar(0), map.clone().erase(), empty.clone().erase()], 0);
                        let frame = Obj::ctor(0, [instances, empty.clone().erase()], 1);
                        stack = Obj::ctor(1, [frame, stack], 0);
                    }
                    let mut payload = state.borrow().copy_ctor();
                    payload.set(0, stack);
                    // `log := .missing`, `setState`'s default.
                    rt.call_values(set_state, vec![Value::Obj(persistent.to_owned()), Value::Obj(env.clone()), Value::Obj(payload), Value::Obj(Obj::scalar(0))]).unwrap()
                };
                for (top, top0) in [(&empty, &empty), (&below, &below), (&top, &below), (&below, &top), (&top, &independent)] {
                    for depth in 0..=3 {
                        let maps: Vec<_> = (0..depth).map(|i| if i == 0 { top } else { &below }).collect();
                        let env = with_stack(rt, &maps);
                        for depth0 in 0..=1 {
                            let env0 = with_stack(rt, &vec![top0; depth0]);
                            let expected = rt.call_values(pure, vec![Value::Obj(env0.clone()), Value::Obj(env.clone())]).unwrap();
                            let actual = added_instances_of(rt, env0.borrow(), env.borrow()).unwrap();
                            let (e, a) = (expected.borrow(), actual.borrow().erase());
                            assert_eq!(e.array_size(), a.array_size());
                            for i in 0..e.array_size() {
                                let (x, y) = (e.array_get(i), a.array_get(i));
                                assert!(lean_rt::name::eq(x.field(0).downcast().expect("instance name"), y.field(0).downcast().expect("instance name")));
                                assert!(x.field(1).same(y.field(1)));
                            }
                        }
                    }
                }
            });
        }).unwrap().join().unwrap();
    }
}
