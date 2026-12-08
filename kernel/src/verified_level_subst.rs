//! Universe substitution.
#![allow(clippy::question_mark)]
use crate::{arena::Arena, level_ast::Univ, verified_interner::Interner};

pub fn identity(source: &Arena<Univ>, params: &[u32], args: &[u32]) -> bool {
    if params.len() != args.len() {
        return false;
    }
    let mut i = 0usize;
    while i < params.len() {
        if args[i] as usize >= source.len() {
            return false;
        }
        match source.get(args[i] as usize) {
            Univ::Param(name) => {
                if *name != params[i] {
                    return false;
                }
            }
            _ => return false,
        }
        i += 1;
    }
    true
}

pub fn lookup(params: &[u32], args: &[u32], name: u32) -> Option<u32> {
    let mut i = 0usize;
    while i < params.len() {
        if params[i] == name {
            return Some(args[i]);
        }
        i += 1;
    }
    None
}

pub fn substitute(
    source: &mut Arena<Univ>,
    hints: &mut Interner<Univ>,
    index: u32,
    params: &[u32],
    args: &[u32],
) -> Option<u32> {
    let node = *source.get(index as usize);
    match node {
        Univ::Zero => Some(0),
        Univ::Param(name) => {
            let result = lookup(params, args, name);
            match result {
                Some(result) => Some(result),
                None => Some(index),
            }
        }
        Univ::Succ(child) => {
            let Some(a) = substitute(source, hints, child, params, args) else {
                return None;
            };
            crate::verified_level_store::intern(source, hints, Univ::Succ(a))
        }
        Univ::Max(left, right) | Univ::IMax(left, right) => {
            let Some(a) = substitute(source, hints, left, params, args) else {
                return None;
            };
            let Some(b) = substitute(source, hints, right, params, args) else {
                return None;
            };
            if let Univ::Max(..) = node {
                crate::verified_level_store::make_max(source, hints, a, b)
            } else {
                crate::verified_level_store::make_imax(source, hints, a, b)
            }
        }
    }
}
