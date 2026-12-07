//! Node shapes and free-variable metadata combination.
#![allow(clippy::question_mark)]
use crate::expr_ast::Node;

pub fn max_free(a: u32, b: u32) -> u32 {
    if a >= b { a } else { b }
}

pub fn shape(node: &Node, key: u32) -> crate::scope_store::Shape {
    use crate::scope_store::Shape;
    match node {
        Node::Bound(i) => Shape::Bound(*i),
        Node::App(a, b) => Shape::App(*a, *b),
        Node::Lam(a, b) => Shape::Bind(true, *a, *b),
        Node::Pi(a, b) => Shape::Bind(false, *a, *b),
        Node::Let(a, v, b) => Shape::Let(*a, *v, *b),
        Node::Proj(n, i, a) => Shape::Proj(*n, *i, *a),
        _ => Shape::Rigid(key),
    }
}
