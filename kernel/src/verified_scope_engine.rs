//! Shared executable lifting and substitution traversal.
use crate::scope_store::{Shape, Store};
use crate::verified_scope as indices;

pub fn shift<S: Store>(store: &mut S, e: u32, cutoff: u32, amount: u32) -> Option<u32> {
    #[cfg(feature = "diagnostic")]
    let _guard = crate::diagnostic::enter("scope", e);
    if amount == 0 || store.bound(e) <= u64::from(cutoff) {
        return Some(e);
    }
    let node = store.shape(e);
    let rebuilt = match node {
        Shape::Bound(i) => {
            let shifted = indices::shifted_index(i, cutoff, amount);
            let j = shifted?;
            Shape::Bound(j)
        }
        Shape::Rigid(_) => return Some(e),
        Shape::App(a, b) => {
            let x = shift(store, a, cutoff, amount)?;
            let y = shift(store, b, cutoff, amount)?;
            Shape::App(x, y)
        }
        Shape::Bind(k, a, b) => {
            let next = cutoff.checked_add(1)?;
            let x = shift(store, a, cutoff, amount)?;
            let y = shift(store, b, next, amount)?;
            Shape::Bind(k, x, y)
        }
        Shape::Let(a, v, b) => {
            let next = cutoff.checked_add(1)?;
            let x = shift(store, a, cutoff, amount)?;
            let z = shift(store, v, cutoff, amount)?;
            let y = shift(store, b, next, amount)?;
            Shape::Let(x, z, y)
        }
        Shape::Proj(n, i, a) => {
            let x = shift(store, a, cutoff, amount)?;
            Shape::Proj(n, i, x)
        }
    };
    let r = store.intern(rebuilt)?;
    Some(r)
}

pub fn subst<S: Store>(store: &mut S, e: u32, value: u32, depth: u32) -> Option<u32> {
    #[cfg(feature = "diagnostic")]
    let _guard = crate::diagnostic::enter("scope", e);
    if store.bound(e) <= u64::from(depth) {
        return Some(e);
    }
    if let Some(r) = store.cached_subst(e, value, depth) {
        return Some(r);
    }
    let node = store.shape(e);
    let rebuilt = match node {
        Shape::Bound(i) => {
            let (replace, index) = indices::substitution_index(i, depth, 1);
            if replace {
                let result = shift(store, value, 0, depth);
                return result;
            }
            Shape::Bound(index)
        }
        Shape::Rigid(_) => return Some(e),
        Shape::App(a, b) => {
            let x = subst(store, a, value, depth)?;
            let y = subst(store, b, value, depth)?;
            Shape::App(x, y)
        }
        Shape::Bind(k, a, b) => {
            let next = depth.checked_add(1)?;
            let x = subst(store, a, value, depth)?;
            let y = subst(store, b, value, next)?;
            Shape::Bind(k, x, y)
        }
        Shape::Let(a, v, b) => {
            let next = depth.checked_add(1)?;
            let x = subst(store, a, value, depth)?;
            let z = subst(store, v, value, depth)?;
            let y = subst(store, b, value, next)?;
            Shape::Let(x, z, y)
        }
        Shape::Proj(n, i, a) => {
            let x = subst(store, a, value, depth)?;
            Shape::Proj(n, i, x)
        }
    };
    let r = store.intern(rebuilt)?;
    store.save_subst(e, value, depth, r);
    Some(r)
}

pub fn block<S: Store>(store: &mut S, e: u32, depth: u32) -> Option<u32> {
    #[cfg(feature = "diagnostic")]
    let _guard = crate::diagnostic::enter("scope", e);
    if store.bound(e) <= u64::from(depth) {
        return Some(e);
    }
    if let Some(r) = store.cached_block(e, depth) {
        return Some(r);
    }
    let node = store.shape(e);
    let rebuilt = match node {
        Shape::Bound(i) => {
            let count = store.argument_count();
            if count > u32::MAX as usize {
                return None;
            }
            let (replace, index) = indices::substitution_index(i, depth, count as u32);
            if replace {
                let value = store.argument(index as usize);
                let result = shift(store, value, 0, depth);
                return result;
            }
            Shape::Bound(index)
        }
        Shape::Rigid(_) => return Some(e),
        Shape::App(a, b) => {
            let x = block(store, a, depth)?;
            let y = block(store, b, depth)?;
            Shape::App(x, y)
        }
        Shape::Bind(k, a, b) => {
            let next = depth.checked_add(1)?;
            let x = block(store, a, depth)?;
            let y = block(store, b, next)?;
            Shape::Bind(k, x, y)
        }
        Shape::Let(a, v, b) => {
            let next = depth.checked_add(1)?;
            let x = block(store, a, depth)?;
            let z = block(store, v, depth)?;
            let y = block(store, b, next)?;
            Shape::Let(x, z, y)
        }
        Shape::Proj(n, i, a) => {
            let x = block(store, a, depth)?;
            Shape::Proj(n, i, x)
        }
    };
    let r = store.intern(rebuilt)?;
    store.save_block(e, depth, r);
    Some(r)
}

pub fn close_atom<S: Store>(store: &mut S, e: u32, target: u32, depth: u32) -> Option<u32> {
    #[cfg(feature = "diagnostic")]
    let _guard = crate::diagnostic::enter("scope", e);
    if !store.may_contain_atom(e, target) {
        return Some(e);
    }
    if let Some(r) = store.cached_abstract(e, target, depth) {
        return Some(r);
    }
    let node = store.shape(e);
    let rebuilt = match node {
        Shape::Bound(_) => return Some(e),
        Shape::Rigid(token) => {
            if token != target {
                return Some(e);
            }
            Shape::Bound(depth)
        }
        Shape::App(a, b) => {
            let x = close_atom(store, a, target, depth)?;
            let y = close_atom(store, b, target, depth)?;
            Shape::App(x, y)
        }
        Shape::Bind(k, a, b) => {
            let next = depth.checked_add(1)?;
            let x = close_atom(store, a, target, depth)?;
            let y = close_atom(store, b, target, next)?;
            Shape::Bind(k, x, y)
        }
        Shape::Let(a, v, b) => {
            let next = depth.checked_add(1)?;
            let x = close_atom(store, a, target, depth)?;
            let z = close_atom(store, v, target, depth)?;
            let y = close_atom(store, b, target, next)?;
            Shape::Let(x, z, y)
        }
        Shape::Proj(n, i, a) => {
            let x = close_atom(store, a, target, depth)?;
            Shape::Proj(n, i, x)
        }
    };
    let r = store.intern(rebuilt)?;
    store.save_abstract(e, target, depth, r);
    Some(r)
}
