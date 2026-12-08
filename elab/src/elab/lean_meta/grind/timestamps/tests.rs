#![forbid(unsafe_code)]
use super::*;
use super::super::super as boundary;
use super::super::super::test_util::{call_prim_obj, force_ir};
use lean_rt::typed::Value;
use lean_rt::view::{Nat, StRef};

const E_NODE_MAP: usize = 1;
const PARENTS: usize = 3;
const EMATCH: usize = 12;
const NODE_TIME: usize = 9;

// Use the missing expression as the exception payload to observe the order of a failed walk.
lean_rt::prim! {
    fn lookup[C: Core](_rt: H<C>, goal: Ref, key: Ref) -> Obj {
        let state = goal.field(0);
        let map: Ref<'_, lean::PhmNode<lean::Expr, lean::GrindENode>> = state.field(E_NODE_MAP).downcast().unwrap();
        let key_typed: Ref<'_, lean::Expr> = key.downcast().unwrap();
        let entry = nodes::entry::<lean::GrindENode>(map, key_typed);
        let payload = entry.map_or(key, Ref::erase).to_owned();
        Ok(Obj::ctor(u8::from(entry.is_none()), [payload], 0))
    }
}

#[test]
#[ignore = "requires LEAP_LEAN_PATH with the matching LeapMeta image"]
fn modification_times_match_ir_on_shared_cyclic_parent_lists() {
    std::thread::Builder::new().stack_size(crate::stack::STACK_BYTES).spawn(|| {
        type Native = crate::meta::Meta;
        boundary::set_imports(&["Lean".into()]);
        let mut layer = boundary::Meta::<Native>::load().expect("meta image");
        let rt = &mut layer.rt;
        let visit = boundary::fun(rt, "_private.Lean.Meta.Tactic.Grind.Core.0.Lean.Meta.Grind.updateMT");
        force_ir(rt, visit);

        let get_node = boundary::fun(rt, "Lean.Meta.Grind.Goal.getENode");
        let h = lookup::<Native>();
        rt.fns[get_node as usize].kind = lean_rt::interp::Kind::Prim(h.imp, lean_rt::interp::Own::Typed(h.sig));
        rt.fns[get_node as usize].host = true;
        let init_goal = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedGoal");
        let init_node = boundary::fun(rt, "Lean.Meta.Grind.instInhabitedENode");
        let prototype = rt.call_objs(init_node, Vec::new()).unwrap();
        let insert = |map: Obj, key: &Obj, value: Obj| -> Obj {
            let map: Obj<lean::PhmNode<lean::Expr, Any>> = map.downcast().unwrap();
            let key: Obj<lean::Expr> = key.clone().downcast().unwrap();
            nodes::insert_entry(map, key, value).erase()
        };
        let keys: Vec<Obj> = (0..30).map(|i| {
            Obj::ctor(1, [Obj::<lean::Name>::of_str(&format!("Timestamps.x{i}")).erase()], 8)
        }).collect();
        for (time, incomplete) in [
            (Obj::<Nat>::small(0).erase(), false),
            (Obj::<Nat>::small(3).erase(), false),
            (Obj::<Nat>::of_u64(u64::MAX).erase(), false),
            (Obj::<Nat>::small(3).erase(), true),
        ] {
            let mut original = rt.call_objs(init_goal, Vec::new()).unwrap().unshared();
            let mut state = original.borrow().field(0).to_owned().unshared();
            let mut nodes_map = state.borrow().field(E_NODE_MAP).to_owned();
            let mut parents_map = state.borrow().field(PARENTS).to_owned();
            for (i, key) in keys.iter().enumerate() {
                let mut node = prototype.borrow().copy_ctor();
                for field in 0..4 {
                    node.set(field, key.clone());
                }
                node.set(NODE_TIME, Obj::<Nat>::small(i % 5).erase());
                if !(incomplete && matches!(i, 2 | 7)) {
                    nodes_map = insert(nodes_map, key, node);
                }
                let list = Obj::list([i + 1, i + 3, i + 1, 2 * i].into_iter().rev().map(|j| keys[j % keys.len()].clone()));
                parents_map = insert(parents_map, key, list);
            }
            state.set(E_NODE_MAP, nodes_map);
            state.set(PARENTS, parents_map);
            let mut ematch = state.borrow().field(EMATCH).to_owned().unshared();
            ematch.set(1, time);
            state.set(EMATCH, ematch);
            original.set(0, state);
            let actual: Obj<StRef<Any>> = Obj::unattached(original.clone());
            let expected: Obj<StRef<Any>> = Obj::unattached(original.clone());
            let mut failures = 0;
            for root in &keys {
                let mk_args = |goal_ref: &Obj<StRef<Any>>| -> Vec<Value> {
                    let mut args: Vec<Value> = (0..12).map(|_| Value::Obj(Obj::scalar(0))).collect();
                    args[0] = Value::Obj(root.clone());
                    args[1] = Value::Obj(goal_ref.clone().erase());
                    args[11] = Value::Obj(Obj::scalar(0));
                    args
                };
                let reference = rt.call_values(visit, mk_args(&expected)).unwrap();
                let result = call_prim_obj(rt, visit, update::<Native>().typed(), mk_args(&actual));
                assert_eq!(result.borrow().tag(), reference.borrow().tag());
                assert!(result.borrow().field(0).same(reference.borrow().field(0)));
                failures += usize::from(result.borrow().tag() != 0);
                for (i, key) in keys.iter().enumerate() {
                    let key_typed: Ref<'_, lean::Expr> = key.borrow().downcast().unwrap();
                    let stamp = |goal: Ref<'_>| -> Option<usize> {
                        let map: Ref<'_, lean::PhmNode<lean::Expr, lean::GrindENode>> = goal.field(0).field(E_NODE_MAP).downcast().unwrap();
                        nodes::entry::<lean::GrindENode>(map, key_typed).map(|node| node.mt().addr())
                    };
                    let act_goal = actual.borrow().get_owned();
                    let exp_goal = expected.borrow().get_owned();
                    assert_eq!(stamp(act_goal.borrow()), stamp(exp_goal.borrow()));
                    assert_eq!(stamp(original.borrow()), (!(incomplete && matches!(i, 2 | 7))).then(|| Obj::<Nat>::small(i % 5).borrow().addr()));
                }
            }
            assert_eq!(failures > 0, incomplete);
        }
    }).unwrap().join().unwrap();
}
