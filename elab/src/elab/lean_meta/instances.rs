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
    let state = calls::pext_get_state(rt, Obj::scalar(0), persistent, env.to_owned(), mode, Obj::<lean::Name>::anonymous_impl())?;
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

/// The state stack of `Lean.Meta.instanceExtension` in `env` (`ScopedEnvExtension.StateStack.stateStack`), newest first.
fn instance_state_stack<C: Core>(rt: &mut Rt<H<C>>, env: Ref<'_>) -> R<Obj<lean_rt::view::List<lean::ScopedState<lean::MetaInstances>>>> {
    let extension = calls::instance_extension(rt)?;
    let persistent = extension.borrow().ext().erase().downcast::<lean::PersistentEnvExtension<Any, Any, Any>>().map_err(lean_rt::interp::Trap)?;
    let mode = persistent.to_env_extension().async_mode();
    let state = calls::pext_get_state(rt, Obj::scalar(0), persistent, env.to_owned(), mode, Obj::<lean::Name>::anonymous_impl())?;
    let stack = state.borrow().field(0).downcast::<lean_rt::view::List<lean::ScopedState<lean::MetaInstances>>>().map_err(lean_rt::interp::Trap)?;
    Ok(stack.to_owned())
}

fn format_discr_key<C: Core>(rt: &mut Rt<H<C>>, key: Ref<'_, lean::DiscrKey>) -> R<String> {
    use lean_rt::views::{DiscrKeyView, LiteralView};
    match key.view() {
        DiscrKeyView::Star => Ok("*".into()),
        DiscrKeyView::Other => Ok("other".into()),
        DiscrKeyView::Arrow => Ok("arrow".into()),
        DiscrKeyView::Fvar(_) => Ok("fvar".into()),
        DiscrKeyView::Lit(l) => match l.field0().view() {
            LiteralView::NatVal(n) => {
                if let Some(v) = n.val().to_machine::<u64>() {
                    Ok(format!("lit:{v}"))
                } else {
                    Ok(calls::key_to_string(rt, key.to_owned())?.borrow().as_str().to_owned())
                }
            }
            LiteralView::StrVal(_) => Ok(calls::key_to_string(rt, key.to_owned())?.borrow().as_str().to_owned()),
        },
        DiscrKeyView::Const(_) | DiscrKeyView::Proj(_) => {
            Ok(calls::key_to_string(rt, key.to_owned())?.borrow().as_str().to_owned())
        }
    }
}

fn find_child<'a>(
    children: Ref<'a, Array<Prod<lean::DiscrKey, lean::DiscrTrie<Any>>>>,
    key: Ref<'_, lean::DiscrKey>,
) -> Option<Ref<'a, lean::DiscrTrie<Any>>> {
    let n = children.len();
    if n == 0 { return None; }
    children.bin_search(0, n - 1, |entry| {
        let other = entry.fst();
        if super::simp::trie::key_lt_typed(other, key) {
            std::cmp::Ordering::Less
        } else if super::simp::trie::key_lt_typed(key, other) {
            std::cmp::Ordering::Greater
        } else {
            std::cmp::Ordering::Equal
        }
    }).map(|e| e.snd())
}

fn instance_leaf_changes<C: Core>(
    rt: &mut Rt<H<C>>,
    keys: &mut Vec<Obj<lean::DiscrKey>>,
    before: Option<Ref<'_, lean::DiscrTrie<Any>>>,
    after: Option<Ref<'_, lean::DiscrTrie<Any>>>,
    changes: &mut Vec<crate::info::InstanceLeafChange>,
) -> R<()> {
    if let (Some(b), Some(a)) = (before, after)
        && b.same(a)
    {
        return Ok(());
    }
    let b_res = match before {
        Some(b) => Some(super::simp::trie::lazy::resolved_any(rt, b)?.to_owned()),
        None => None,
    };
    let a_res = match after {
        Some(a) => Some(super::simp::trie::lazy::resolved_any(rt, a)?.to_owned()),
        None => None,
    };
    if let (Some(b), Some(a)) = (b_res.as_ref(), a_res.as_ref())
        && b.borrow().same(a.borrow())
    {
        return Ok(());
    }
    let empty_vals = Obj::<Array<Any>>::empty();
    let empty_children = Obj::<Array<Prod<lean::DiscrKey, lean::DiscrTrie<Any>>>>::empty();
    let old_vals = match b_res.as_ref() {
        Some(b) => b.borrow().vs(rt)?,
        None => empty_vals.borrow(),
    };
    let vals = match a_res.as_ref() {
        Some(a) => a.borrow().vs(rt)?,
        None => empty_vals.borrow(),
    };
    if (!old_vals.is_empty() || !vals.is_empty()) && !old_vals.same(vals) {
        let mut key_strs = Vec::with_capacity(keys.len());
        for k in keys.iter() {
            key_strs.push(format_discr_key(rt, k.borrow())?);
        }
        let mut values = Vec::with_capacity(vals.len());
        for raw in vals.iter() {
            let entry = raw.downcast::<lean::MetaInstanceEntry>().map_err(lean_rt::interp::Trap)?;
            if let Some(gname) = entry.global_name().get() {
                let name = super::syntax::native_name_ref(&mut rt.host, gname);
                let priority = small(entry.priority(), "instance priority out of range")?;
                let order = entry.synth_order().iter()
                    .map(|i| small(i, "instance argument index out of range"))
                    .collect::<R<Vec<_>>>()?;
                values.push((name, priority, order));
            }
        }
        changes.push(crate::info::InstanceLeafChange { keys: key_strs, values });
    }
    let old_children = match b_res.as_ref() {
        Some(b) => b.borrow().children(rt)?,
        None => empty_children.borrow(),
    };
    let children = match a_res.as_ref() {
        Some(a) => a.borrow().children(rt)?,
        None => empty_children.borrow(),
    };
    for pair in children.iter() {
        let k = pair.fst();
        let child = pair.snd();
        let old_child = find_child(old_children, k);
        keys.push(k.to_owned());
        instance_leaf_changes(rt, keys, old_child, Some(child), changes)?;
        keys.pop();
    }
    for pair in old_children.iter() {
        let k = pair.fst();
        if find_child(children, k).is_none() {
            keys.push(k.to_owned());
            instance_leaf_changes(rt, keys, Some(pair.snd()), None, changes)?;
            keys.pop();
        }
    }
    Ok(())
}

fn name_set_contains(mut tree: Ref<'_, lean::TreeImpl<lean::Name, Any>>, key: Ref<'_, lean::Name>) -> bool {
    while let lean::TreeImplView::Inner(n) = tree.view() {
        match lean_rt::name::name_quick_cmp(key.erase(), n.k().erase()) {
            std::cmp::Ordering::Less => tree = n.l(),
            std::cmp::Ordering::Greater => tree = n.r(),
            std::cmp::Ordering::Equal => return true,
        }
    }
    false
}

fn name_set_diff<C: Core>(
    rt: &mut Rt<H<C>>,
    src: Ref<'_, lean::TreeImpl<lean::Name, Any>>,
    other: Ref<'_, lean::TreeImpl<lean::Name, Any>>,
    out: &mut Vec<crate::name::Name>,
) {
    if src.same(other) { return; }
    if let lean::TreeImplView::Inner(n) = src.view() {
        name_set_diff(rt, n.l(), other, out);
        let k = n.k();
        if !name_set_contains(other, k) {
            out.push(super::syntax::native_name_ref(&mut rt.host, k));
        }
        name_set_diff(rt, n.r(), other, out);
    }
}

fn phm_name_set_diff<C: Core>(
    rt: &mut Rt<H<C>>,
    old: Ref<'_, PhmNode<lean::Name, Any>>,
    new: Ref<'_, PhmNode<lean::Name, Any>>,
) -> (Vec<crate::name::Name>, Vec<crate::name::Name>) {
    if old.same(new) {
        return (Vec::new(), Vec::new());
    }
    let mut added_changes = Vec::new();
    let mut has_removed = false;
    super::phm::phm_diff(Some(old), new, &|a, b| lean_rt::name::eq(a, b), &mut added_changes, &mut has_removed);
    let added: Vec<crate::name::Name> = added_changes.into_iter()
        .filter(|(_, _, prev)| prev.is_none())
        .map(|(k, _, _)| super::syntax::native_name_ref(&mut rt.host, k))
        .collect();
    let removed = if has_removed {
        let mut rem_changes = Vec::new();
        let mut dummy = false;
        super::phm::phm_diff(Some(new), old, &|a, b| lean_rt::name::eq(a, b), &mut rem_changes, &mut dummy);
        rem_changes.into_iter()
            .filter(|(_, _, prev)| prev.is_none())
            .map(|(k, _, _)| super::syntax::native_name_ref(&mut rt.host, k))
            .collect()
    } else {
        Vec::new()
    };
    (added, removed)
}

fn changed_instance_view<C: Core>(
    rt: &mut Rt<H<C>>,
    before: Ref<'_, lean::ScopedState<lean::MetaInstances>>,
    after: Ref<'_, lean::ScopedState<lean::MetaInstances>>,
) -> R<Option<crate::info::InstanceViewChange>> {
    if before.same(after) {
        return Ok(None);
    }
    let before_inst = before.state();
    let after_inst = after.state();
    let old_root = before_inst.discr_tree().erase()
        .downcast::<PhmNode<lean::DiscrKey, lean::DiscrTrie<Any>>>()
        .map_err(lean_rt::interp::Trap)?;
    let root = after_inst.discr_tree().erase()
        .downcast::<PhmNode<lean::DiscrKey, lean::DiscrTrie<Any>>>()
        .map_err(lean_rt::interp::Trap)?;

    let mut leaves = Vec::new();
    if !old_root.same(root) {
        let mut changed = Vec::new();
        let mut has_removed = false;
        super::phm::phm_diff(
            Some(old_root),
            root,
            &|a, b| super::simp::trie::key_eq_typed(a, b),
            &mut changed,
            &mut has_removed,
        );
        let changed_owned: Vec<(Obj<lean::DiscrKey>, Obj<lean::DiscrTrie<Any>>, Option<Obj<lean::DiscrTrie<Any>>>)> =
            changed.into_iter().map(|(k, new_v, old_v)| (k.to_owned(), new_v.to_owned(), old_v.map(Ref::to_owned))).collect();
        let removed_owned: Vec<(Obj<lean::DiscrKey>, Obj<lean::DiscrTrie<Any>>)> = if has_removed {
            let mut rem = Vec::new();
            let mut dummy = false;
            super::phm::phm_diff(
                Some(root),
                old_root,
                &|a, b| super::simp::trie::key_eq_typed(a, b),
                &mut rem,
                &mut dummy,
            );
            rem.into_iter()
                .filter(|(_, _, in_new)| in_new.is_none())
                .map(|(k, old_v, _)| (k.to_owned(), old_v.to_owned()))
                .collect()
        } else {
            Vec::new()
        };
        let mut keys = Vec::with_capacity(8);
        for (k, new_child, old_child) in &changed_owned {
            keys.push(k.clone());
            instance_leaf_changes(rt, &mut keys, old_child.as_ref().map(Obj::borrow), Some(new_child.borrow()), &mut leaves)?;
            keys.pop();
        }
        for (k, old_child) in &removed_owned {
            keys.push(k.clone());
            instance_leaf_changes(rt, &mut keys, Some(old_child.borrow()), None, &mut leaves)?;
            keys.pop();
        }
    }

    let before_scopes = before.active_scopes();
    let after_scopes = after.active_scopes();
    let mut opened = Vec::new();
    let mut closed = Vec::new();
    if !before_scopes.same(after_scopes) {
        name_set_diff(rt, after_scopes, before_scopes, &mut opened);
        name_set_diff(rt, before_scopes, after_scopes, &mut closed);
    }

    let before_erased = before_inst.erased().erase()
        .downcast::<PhmNode<lean::Name, Any>>()
        .map_err(lean_rt::interp::Trap)?;
    let after_erased = after_inst.erased().erase()
        .downcast::<PhmNode<lean::Name, Any>>()
        .map_err(lean_rt::interp::Trap)?;
    let (erased, restored) = phm_name_set_diff(rt, before_erased, after_erased);

    if leaves.is_empty() && opened.is_empty() && closed.is_empty() && erased.is_empty() && restored.is_empty() {
        return Ok(None);
    }
    Ok(Some(crate::info::InstanceViewChange { leaves, opened, closed, erased, restored }))
}

/// The changed instance leaves and scope sets of Lean's caller environment `env` over `env0` (both borrowed).
pub(super) fn view_change<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Option<crate::info::InstanceViewChange>> {
    let stack0 = instance_state_stack(rt, env0)?;
    let stack = instance_state_stack(rt, env)?;
    let (Some((top0, _)), Some((top, _))) = (stack0.borrow().uncons(), stack.borrow().uncons()) else {
        return Ok(None);
    };
    changed_instance_view(rt, top0, top)
}

/// Changes to the enclosing scopes a forwarded command returned, outermost first.
pub(super) fn scope_changes<C: Core>(rt: &mut Rt<H<C>>, env0: Ref<'_>, env: Ref<'_>) -> R<Vec<(usize, crate::info::InstanceViewChange)>> {
    let stack0 = instance_state_stack(rt, env0)?;
    let stack = instance_state_stack(rt, env)?;
    let mut before: Vec<Obj<lean::ScopedState<lean::MetaInstances>>> = stack0.borrow().iter().map(Ref::to_owned).collect();
    let mut after: Vec<Obj<lean::ScopedState<lean::MetaInstances>>> = stack.borrow().iter().map(Ref::to_owned).collect();
    before.reverse();
    after.reverse();
    let mut changes = Vec::new();
    for i in 0..after.len() {
        let old = if i < before.len() {
            before[i].borrow()
        } else if i > 0 {
            after[i - 1].borrow()
        } else {
            continue;
        };
        if let Some(change) = changed_instance_view(rt, old, after[i].borrow())? {
            changes.push((i, change));
        }
    }
    Ok(changes)
}

fn small<T: TryFrom<u64>>(n: Ref<'_, Nat>, what: &str) -> R<T> {
    n.to_machine().ok_or_else(|| lean_rt::interp::Trap(what.into()))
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
                    Obj::<lean::Name>::anonymous_impl()).unwrap();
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
                    rt.call_values(set_state, vec![Value::Obj(persistent.to_owned()), Value::Obj(env.clone()), Value::Obj(payload)]).unwrap()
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
