//! Universe interning validates every hint against the actual constructor.
#![allow(clippy::collapsible_if)]
use crate::{arena::Arena, level_ast::Univ, verified_interner::Interner};

pub fn same(a: &Univ, b: &Univ) -> bool {
    match (a, b) {
        (Univ::Zero, Univ::Zero) => true,
        (Univ::Param(a), Univ::Param(b)) => a == b,
        (Univ::Succ(a), Univ::Succ(b)) => a == b,
        (Univ::Max(a, b), Univ::Max(c, d)) | (Univ::IMax(a, b), Univ::IMax(c, d)) => a == c && b == d,
        _ => false,
    }
}

pub fn fits(node: Univ, length: usize) -> bool {
    match node {
        Univ::Succ(a) => (a as usize) < length,
        Univ::Max(a, b) | Univ::IMax(a, b) => (a as usize) < length && (b as usize) < length,
        _ => true,
    }
}

pub fn intern(source: &mut Arena<Univ>, hints: &mut Interner<Univ>, node: Univ) -> Option<u32> {
    let length = source.len();
    if !fits(node, length) {
        return None;
    }
    if let Some(index) = hints.get(&node) {
        let index = *index;
        if let Some(old) = source.try_get(index as usize) {
            if same(old, &node) {
                return Some(index);
            }
        }
    }
    if length == usize::MAX || length > u32::MAX as usize {
        return None;
    }
    let index = length as u32;
    source.push(node);
    hints.insert(node, index);
    Some(index)
}

pub fn rewind(source: &mut Arena<Univ>, hints: &mut Interner<Univ>, length: usize) -> bool {
    let Some(mut removed) = source.drain_from(length) else {
        return false;
    };
    while !removed.is_empty() {
        let node = removed.pop().unwrap();
        let _ignored = hints.remove(&node);
    }
    true
}

pub fn make_max(source: &mut Arena<Univ>, hints: &mut Interner<Univ>, a: u32, b: u32) -> Option<u32> {
    if a == 0 || a == b {
        return Some(b);
    }
    if b == 0 {
        return Some(a);
    }
    intern(source, hints, Univ::Max(a, b))
}

pub fn make_imax(source: &mut Arena<Univ>, hints: &mut Interner<Univ>, a: u32, b: u32) -> Option<u32> {
    if b == 0 {
        return Some(0);
    }
    if a == 0 || a == b {
        return Some(b);
    }
    if crate::verified_universe::definitely_positive(source, b) {
        return make_max(source, hints, a, b);
    }
    intern(source, hints, Univ::IMax(a, b))
}
