//! Universe handles and exact parameter occurrence for Sort and Const leaves.
use crate::{arena::Arena, expr_ast::Node, level_ast::Univ};

pub fn levels_before(node: &Node, length: usize) -> bool {
    match node {
        Node::Sort(index) => (*index as usize) < length,
        Node::Const(_, indices) => {
            let levels = indices.as_slice();
            let mut i = 0usize;
            while i < levels.len() {
                if levels[i] as usize >= length {
                    return false;
                }
                i += 1;
            }
            true
        }
        _ => true,
    }
}

pub fn parameters(node: &Node, source: &Arena<Univ>) -> bool {
    let params: &[u32] = &[];
    match node {
        Node::Sort(index) => !crate::verified_level_scope::allowed(source, *index, params),
        Node::Const(_, indices) => {
            let levels = indices.as_slice();
            let mut index = 0usize;
            while index < levels.len() {
                if !crate::verified_level_scope::allowed(source, levels[index], params) {
                    return true;
                }
                index += 1;
            }
            false
        }
        _ => false,
    }
}
