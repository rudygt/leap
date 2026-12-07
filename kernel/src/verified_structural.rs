//! Exact syntactic subtree comparison. No reduction or proof irrelevance.
use crate::{expr_ast::Node, verified_arena::Arena};

pub fn same(nodes: &Arena<Node>, a: u32, b: u32) -> bool {
    if a == b {
        return true;
    }
    let left = &nodes[a as usize];
    let right = &nodes[b as usize];
    match (left, right) {
        (Node::App(x, y), Node::App(u, v))
        | (Node::Lam(x, y), Node::Lam(u, v))
        | (Node::Pi(x, y), Node::Pi(u, v)) => same(nodes, *x, *u) && same(nodes, *y, *v),
        (Node::Let(x, y, z), Node::Let(u, v, w)) => {
            same(nodes, *x, *u) && same(nodes, *y, *v) && same(nodes, *z, *w)
        }
        (Node::Proj(n, i, x), Node::Proj(m, j, y)) => n == m && i == j && same(nodes, *x, *y),
        _ => crate::verified_node_eq::same(left, right),
    }
}

pub fn sort_telescope(nodes: &Arena<Node>, e: u32) -> Option<(usize, u32)> {
    let mut body = e;
    let mut count = 0usize;
    while (body as usize) < nodes.len() {
        match nodes[body as usize] {
            Node::Pi(_, tail) => {
                count += 1;
                body = tail;
            }
            Node::Sort(level) => return Some((count, level)),
            _ => return None,
        }
    }
    None
}

pub fn head_arity(nodes: &Arena<Node>, e: u32) -> (u32, usize) {
    let mut head = e;
    let mut count = 0usize;
    while matches!(nodes[head as usize], Node::App(..)) {
        match nodes[head as usize] {
            Node::App(f, _) => {
                head = f;
                count += 1;
            }
            _ => unreachable!(),
        }
    }
    (head, count)
}

pub fn spine(nodes: &Arena<Node>, e: u32) -> (u32, crate::small_args::Arguments) {
    let mut head = e;
    let mut args = crate::small_args::Arguments::new();
    while matches!(nodes[head as usize], Node::App(..)) {
        match nodes[head as usize] {
            Node::App(f, a) => {
                args.push(a);
                head = f;
            }
            _ => unreachable!(),
        }
    }
    args.reverse();
    (head, args)
}
