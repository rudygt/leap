//! Lean `Name`s as objects: `anonymous` is the scalar 0, `str p s` and `num p n` are constructors 1 and 2
//! with the fields `p` and `s`/`n` and the cached hash (a computed field) as an 8-byte scalar.
use crate::obj::*;
use std::hash::{Hash, Hasher};

use crate::view::{Nat, Str};
use crate::views::{Name, NameView};

/// The hash a numeric component adds to a name: its value when it fits 64 bits, else 17.
fn nat_hash(i: Ref<'_, Nat>) -> u64 {
    match i.small() {
        Some(k) => k as u64,
        None => {
            let n = i.big();
            if n.bits() <= 64 { n.iter_u64_digits().next().unwrap_or(0) } else { 17 }
        }
    }
}

/// `Name.str p s`, with Lean's computed hash.
pub fn str_node(p: Obj<Name>, s: Obj<Str>) -> Obj<Name> {
    let h = mix_hash(hash(p.borrow()), string_hash(s.borrow().bytes()));
    Obj::<Name>::str_impl(h, p, s)
}

/// `Name.num p i`, with Lean's computed hash.
pub fn num_node(p: Obj<Name>, i: Obj<Nat>) -> Obj<Name> {
    let h = mix_hash(hash(p.borrow()), nat_hash(i.borrow()));
    Obj::<Name>::num_impl(h, p, i)
}

/// `Name.appendCore`.
pub fn append(prefix: Ref<'_, Name>, suffix: Ref<'_, Name>) -> Obj<Name> {
    let mut components = Vec::new();
    let mut n = suffix;
    loop {
        match n.view() {
            NameView::Anonymous => break,
            v @ (NameView::Str(_) | NameView::Num(_)) => {
                components.push(v);
                n = match v { NameView::Str(x) => x.pre(), NameView::Num(x) => x.pre(), NameView::Anonymous => unreachable!() };
            }
        }
    }
    let mut result = prefix.to_owned();
    for c in components.into_iter().rev() {
        result = match c {
            NameView::Str(x) => str_node(result, x.str().to_owned()),
            NameView::Num(x) => num_node(result, x.i().to_owned()),
            NameView::Anonymous => unreachable!(),
        };
    }
    result
}

/// Lean's `Name.hash` of `n`.
#[inline(always)]
pub fn hash(n: Ref<'_, Name>) -> u64 {
    match n.view() {
        NameView::Anonymous => 1723,
        NameView::Str(x) => x.hash(),
        NameView::Num(x) => x.hash(),
    }
}

/// Lean's `Name.quickCmp`: hash first, then components from the last component to the prefix.
#[inline(always)]
pub fn name_quick_cmp(a: Ref<'_>, b: Ref<'_>) -> std::cmp::Ordering {
    // SAFETY: the caller lends two names.
    unsafe { quick_cmp(a.cast(), b.cast()) }
}

/// Lean's `Name.beq`.
#[inline(always)]
pub fn eq(a: Ref<'_, Name>, b: Ref<'_, Name>) -> bool {
    if a.same(b) { return true; }
    if a.is_scalar() || b.is_scalar() { return false; }
    if hash(a) != hash(b) { return false; }
    eq_same_hash(a, b)
}

#[inline(never)]
fn eq_same_hash(mut a: Ref<'_, Name>, mut b: Ref<'_, Name>) -> bool {
    loop {
        let (pa, pb) = match (a.view(), b.view()) {
            (NameView::Str(x), NameView::Str(y)) => {
                if x.str().bytes() != y.str().bytes() { return false; }
                (x.pre(), y.pre())
            }
            (NameView::Num(x), NameView::Num(y)) => {
                if !x.i().eq(y.i()) { return false; }
                (x.pre(), y.pre())
            }
            _ => return false,
        };
        (a, b) = (pa, pb);
        if a.same(b) { return true; }
        if a.is_scalar() || b.is_scalar() || hash(a) != hash(b) { return false; }
    }
}

/// The order of two numeric components.
fn nat_cmp(x: Ref<'_, Nat>, y: Ref<'_, Nat>) -> std::cmp::Ordering {
    match (x.small(), y.small()) {
        (Some(a), Some(b)) => a.cmp(&b),
        _ => x.big().cmp(&y.big()),
    }
}

/// Lean's `Name.quickCmp`: hash first, then components from the last component to the prefix.
pub fn quick_cmp(mut a: Ref<'_, Name>, mut b: Ref<'_, Name>) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    if a.same(b) { return Equal; }
    let cmp = hash(a).cmp(&hash(b));
    if cmp != Equal { return cmp; }
    loop {
        if a.same(b) { return Equal; }
        let (cmp, pa, pb) = match (a.view(), b.view()) {
            (NameView::Anonymous, _) => return Less,
            (_, NameView::Anonymous) => return Greater,
            (NameView::Num(x), NameView::Num(y)) => (nat_cmp(x.i(), y.i()), x.pre(), y.pre()),
            (NameView::Num(_), NameView::Str(_)) => return Less,
            (NameView::Str(_), NameView::Num(_)) => return Greater,
            (NameView::Str(x), NameView::Str(y)) => (x.str().bytes().cmp(y.str().bytes()), x.pre(), y.pre()),
        };
        if cmp != Equal { return cmp; }
        (a, b) = (pa, pb);
    }
}

/// Lean's `Name.cmp`: equal constructor kinds compare their prefixes before their components.
/// A deeper unequal prefix replaces the component's ordering, so no traversal stack is needed.
pub fn cmp(mut a: Ref<'_, Name>, mut b: Ref<'_, Name>) -> std::cmp::Ordering {
    use std::cmp::Ordering::*;
    let mut order = Equal;
    loop {
        if a.same(b) { return order; }
        let (next, pa, pb) = match (a.view(), b.view()) {
            (NameView::Anonymous, _) => return Less,
            (_, NameView::Anonymous) => return Greater,
            (NameView::Str(x), NameView::Str(y)) => (x.str().bytes().cmp(y.str().bytes()), x.pre(), y.pre()),
            (NameView::Num(x), NameView::Num(y)) => (nat_cmp(x.i(), y.i()), x.pre(), y.pre()),
            (NameView::Num(_), NameView::Str(_)) => return Less,
            (NameView::Str(_), NameView::Num(_)) => return Greater,
        };
        if next != Equal { order = next; }
        (a, b) = (pa, pb);
    }
}

/// The components of a name, outermost last.
pub enum Comp<'a> {
    Str(&'a str),
    Num(u64),
}

/// A numeric component as `name_components` and `to_string` give it: its value, or `u64::MAX` when it is big.
fn num_component(i: Ref<'_, Nat>) -> u64 {
    i.small().map_or(u64::MAX, |k| k as u64)
}

/// The components of a name, outermost last.
pub fn name_components<'a>(mut n: Ref<'a, Name>) -> Vec<Comp<'a>> {
    let mut v = Vec::new();
    loop {
        match n.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => { v.push(Comp::Str(x.str().as_str())); n = x.pre(); }
            NameView::Num(x) => { v.push(Comp::Num(num_component(x.i()))); n = x.pre(); }
        }
    }
    v.reverse();
    v
}

/// The name as Lean prints it without escaping: components joined by dots.
pub fn to_string(n: Ref<'_, Name>) -> String {
    let mut size = 0;
    let mut node = n;
    loop {
        match node.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => { size += 1 + x.str().bytes().len(); node = x.pre(); }
            NameView::Num(x) => { size += 1 + num_component(x.i()).max(1).ilog10() as usize + 1; node = x.pre(); }
        }
    }
    if size <= 1 { return "[anonymous]".into(); }
    // Names link from the last component to the first. Fill one allocation in that order.
    let mut bytes = vec![0; size - 1];
    let mut end = bytes.len();
    node = n;
    loop {
        node = match node.view() {
            NameView::Anonymous => break,
            NameView::Str(x) => {
                let part = x.str().bytes();
                end -= part.len();
                bytes[end..end + part.len()].copy_from_slice(part);
                x.pre()
            }
            NameView::Num(x) => {
                let mut k = num_component(x.i());
                loop {
                    end -= 1;
                    bytes[end] = b'0' + (k % 10) as u8;
                    k /= 10;
                    if k == 0 { break; }
                }
                x.pre()
            }
        };
        if !node.is_scalar() { end -= 1; bytes[end] = b'.'; }
    }
    String::from_utf8(bytes).expect("components are UTF-8 strings or decimal numerals, separated by ASCII dots")
}

/// A name as a hash-map key, compared structurally.
#[derive(Clone, Copy)]
pub struct NameKey(Ref<'static, Name>);
impl Hash for NameKey {
    #[inline(always)]
    fn hash<H: Hasher>(&self, h: &mut H) {
        h.write_u64(hash(self.0))
    }
}
impl PartialEq for NameKey {
    #[inline(always)]
    fn eq(&self, o: &Self) -> bool {
        eq(self.0, o.0)
    }
}
impl Eq for NameKey {}
impl NameKey {
    /// The key of the name `n` (at its view's type or erased), its lifetime erased: whoever keeps the key (a map's
    /// owner) keeps `n` alive.
    #[inline(always)]
    pub fn of<T>(n: Ref<'_, T>) -> NameKey {
        // SAFETY: `Ref<'a, T>` is `#[repr(transparent)]` over `O`; whoever keeps the key keeps `n` alive as a `Name`.
        NameKey(unsafe { std::mem::transmute::<Ref<'_, T>, Ref<'static, Name>>(n) })
    }
    /// The name, borrowed as long as the key: whoever keeps the key keeps the name alive.
    #[inline(always)]
    pub fn name(&self) -> Ref<'_, Name> {
        self.0
    }
}


/// Lean's `String.hash` (`lean_string_hash`, MurmurHash64A with seed 11).
pub fn string_hash(s: &[u8]) -> u64 {
    murmur_hash_64a(s, 11)
}

pub fn murmur_hash_64a(key: &[u8], seed: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    let len = key.len();
    let mut h: u64 = seed ^ (len as u64).wrapping_mul(m);
    let nblocks = len / 8;
    for i in 0..nblocks {
        let mut k = u64::from_le_bytes(key[i * 8..i * 8 + 8].try_into().unwrap());
        k = k.wrapping_mul(m);
        k ^= k >> r;
        k = k.wrapping_mul(m);
        h ^= k;
        h = h.wrapping_mul(m);
    }
    let tail = &key[nblocks * 8..];
    let rem = len & 7;
    if rem >= 7 { h ^= (tail[6] as u64) << 48; }
    if rem >= 6 { h ^= (tail[5] as u64) << 40; }
    if rem >= 5 { h ^= (tail[4] as u64) << 32; }
    if rem >= 4 { h ^= (tail[3] as u64) << 24; }
    if rem >= 3 { h ^= (tail[2] as u64) << 16; }
    if rem >= 2 { h ^= (tail[1] as u64) << 8; }
    if rem >= 1 {
        h ^= tail[0] as u64;
        h = h.wrapping_mul(m);
    }
    h ^= h >> r;
    h = h.wrapping_mul(m);
    h ^= h >> r;
    h
}

/// Lean's `mixHash` (`lean_uint64_mix_hash`, `hash(u64, u64)` of `runtime/hash.h`).
pub fn mix_hash(mut h: u64, mut k: u64) -> u64 {
    let m: u64 = 0xc6a4a7935bd1e995;
    let r = 47;
    k = k.wrapping_mul(m);
    k ^= k >> r;
    k ^= m;
    h ^= k;
    h = h.wrapping_mul(m);
    h
}

/// `Name.str p s`, with Lean's hash: `mixHash p.hash s.hash`.
pub fn mk_str(p: Obj<Name>, s: &str) -> Obj<Name> {
    Obj::<Name>::str_impl(mix_hash(hash(p.borrow()), string_hash(s.as_bytes())), p, Obj::<Str>::string_of(s))
}

/// `Name.num p k`, with Lean's hash.
pub fn mk_num(p: Obj<Name>, k: u64) -> Obj<Name> {
    Obj::<Name>::num_impl(mix_hash(hash(p.borrow()), k), p, Obj::<Nat>::of_u64(k))
}

/// The anonymous name.
pub fn anonymous() -> Ref<'static, Name> {
    Ref::scalar(0).downcast().expect("the anonymous name")
}

/// `Name.str p s` in immutable-cache storage.
pub fn cached_name_str(p: Ref<'static, Name>, s: &str) -> Ref<'static, Name> {
    let h = mix_hash(hash(p), string_hash(s.as_bytes()));
    // SAFETY: a `Name.str` constructor in permanent immutable-cache storage.
    unsafe { cached_ctor_u64(1, p.erase(), cached_string(s), h).cast() }
}

/// `Name.num p k` in immutable-cache storage.
pub fn cached_name_num(p: Ref<'static, Name>, k: usize) -> Ref<'static, Name> {
    let h = mix_hash(hash(p), k as u64);
    let num = if k <= usize::MAX >> 1 { Ref::scalar(k) } else { Obj::<Nat>::of_u64(k as u64).persist().erase() };
    // SAFETY: a `Name.num` constructor in permanent immutable-cache storage.
    unsafe { cached_ctor_u64(2, p.erase(), num, h).cast() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn prefix_comparison_matches_recursive_lean_order() {
        fn reference(a: Ref<'_, Name>, b: Ref<'_, Name>) -> std::cmp::Ordering {
            use std::cmp::Ordering::*;
            match (a.view(), b.view()) {
                (NameView::Anonymous, NameView::Anonymous) => Equal,
                (NameView::Anonymous, _) => Less,
                (_, NameView::Anonymous) => Greater,
                (NameView::Str(_), NameView::Num(_)) => Greater,
                (NameView::Num(_), NameView::Str(_)) => Less,
                (NameView::Str(x), NameView::Str(y)) => reference(x.pre(), y.pre()).then_with(|| x.str().as_str().as_bytes().cmp(y.str().as_str().as_bytes())),
                (NameView::Num(x), NameView::Num(y)) => reference(x.pre(), y.pre()).then_with(|| x.i().big().cmp(&y.i().big())),
            }
        }
        let mut names = vec![Obj::<Name>::anonymous_impl()];
        for i in 0..128 {
            let parent = names[i / 4].clone();
            names.push(match i % 4 {
                0 => mk_str(parent, "α"),
                1 => mk_str(parent, "a"),
                2 => mk_num(parent, i as u64),
                _ => num_node(parent, Obj::<Nat>::of_big(num_bigint::BigInt::from(i) << 96)),
            });
        }
        for a in &names {
            for b in &names { assert_eq!(cmp(a.borrow(), b.borrow()), reference(a.borrow(), b.borrow())); }
        }
    }

    #[test]
    fn name_text_matches_component_formatting() {
        fn reference(n: Ref<'_, Name>) -> String {
            let parts: Vec<String> = name_components(n).iter().map(|part| match part {
                Comp::Str(s) => (*s).into(), Comp::Num(n) => n.to_string(),
            }).collect();
            let text = parts.join(".");
            if text.is_empty() { "[anonymous]".into() } else { text }
        }
        let mut n = Obj::<Name>::anonymous_impl();
        assert_eq!(to_string(n.borrow()), reference(n.borrow()));
        for k in 0..256 {
            n = match k % 5 {
                0 => mk_str(n, ""),
                1 => mk_str(n, "α.日本語"),
                2 => mk_num(n, 0),
                3 => mk_num(n, (usize::MAX >> 1) as u64),
                _ => mk_str(n, "component"),
            };
            assert_eq!(to_string(n.borrow()), reference(n.borrow()));
        }
        n = num_node(n, Obj::<Nat>::of_big(num_bigint::BigInt::from(1u64) << 96));
        assert_eq!(to_string(n.borrow()), reference(n.borrow()));
    }

    #[test]
    fn equality_checks_components_after_hash_collisions() {
        let a = mk_str(mk_num(Obj::<Name>::anonymous_impl(), 17), "a");
        let h = hash(a.borrow());
        let same = mk_str(mk_num(Obj::<Name>::anonymous_impl(), 17), "a");
        let different_parent = Obj::<Name>::str_impl(h, mk_num(Obj::<Name>::anonymous_impl(), 18), Obj::<Str>::string_of("a"));
        let different_component = Obj::<Name>::str_impl(h, mk_num(Obj::<Name>::anonymous_impl(), 17), Obj::<Str>::string_of("b"));
        let different_tag = Obj::<Name>::num_impl(h, mk_num(Obj::<Name>::anonymous_impl(), 17), Obj::<Nat>::of_u64(1));
        let names = [Obj::<Name>::anonymous_impl(), a, same, different_parent, different_component, different_tag];
        for (i, left) in names.iter().enumerate() {
            for (j, right) in names.iter().enumerate() {
                let expected = i == j || (i == 1 && j == 2) || (i == 2 && j == 1);
                assert_eq!(eq(left.borrow(), right.borrow()), expected, "{i}, {j}");
            }
        }
    }
}
