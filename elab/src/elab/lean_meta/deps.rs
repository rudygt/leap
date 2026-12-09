#![forbid(unsafe_code)]
//! Declaration-fingerprint-guarded native fast paths for broadly used ecosystem dependencies
//! (Batteries, Aesop). Every replacement is bound via [`Rt::over_if_matches`] against the exact
//! structural `blake3` fingerprint of the Lean IR declaration it replaces; if a dependency changes,
//! leap automatically falls back to running the dependency's own Lean IR.

use super::env::{self, Env};
use super::handles;
use super::phm;
use super::terms::queries::{name_tree_insert, name_tree_value, tree_leaf};
use super::MetaHost;
type H<C> = MetaHost<C>;
use crate::core::Core;
use crate::expr::{E, Expr};
use lean_rt::interp::Rt;
use lean_rt::name::{NameKey, NameMap, NameRef, mix_hash};
use lean_rt::obj::{Any, Identity, Obj, ObjKind, Ref};
use lean_rt::typed::Erased;
use lean_rt::views::{self as lean, EstOut, LocalContext, NameView, TreeImpl};
use rustc_hash::FxHashSet;
use smallvec::SmallVec;

pub const NAME_MAP_FIND_NAME: &str = "Lean.NameMapExtension.find?._redArg";
pub const NAME_MAP_LAM0_NAME: &str = "Lean.registerNameMapExtension._redArg._lam_0";
pub const NAME_MAP_LAM3_NAME: &str = "Lean.registerNameMapExtension._redArg._lam_3";
pub const AESOP_HAS_UNKNOWN_FVAR_NAME: &str =
    "_private.Lean.Expr.0.Lean.Expr.hasAnyFVar.visit._at_._private.Aesop.RuleTac.GoalDiff.0.Aesop.hasUnknownFVar.spec_0";
pub const UNREACHABLE_TACTIC_RUN_NAME: &str =
    "Batteries.Linter.UnreachableTactic.unreachableTacticLinter._lam_0";
pub const UNNECESSARY_SEQ_FOCUS_MARK_NAME: &str =
    "Batteries.Linter.UnnecessarySeqFocus.markUsedTacticsList";

/// Pinned structural IR hashes (`lean_rt::interp::decl_hash`) for the exact Batteries / Aesop versions supported.
const HASH_NAME_MAP_FIND: [u8; 32] = [217, 74, 248, 160, 178, 146, 146, 178, 159, 110, 201, 32, 216, 42, 42, 6, 164, 90, 6, 210, 64, 55, 188, 196, 38, 65, 156, 69, 115, 149, 40, 146];
const HASH_NAME_MAP_LAM0: [u8; 32] = [199, 214, 138, 136, 142, 169, 232, 130, 113, 120, 48, 202, 233, 162, 161, 205, 245, 157, 49, 16, 97, 225, 118, 144, 232, 82, 44, 137, 72, 62, 2, 221];
const HASH_NAME_MAP_LAM3: [u8; 32] = [201, 223, 25, 253, 156, 78, 166, 215, 33, 121, 170, 48, 15, 238, 206, 214, 218, 104, 145, 185, 45, 0, 251, 228, 164, 25, 71, 129, 170, 86, 183, 244];
const HASH_AESOP_HAS_UNKNOWN_FVAR: [u8; 32] = [182, 236, 191, 120, 220, 51, 87, 8, 231, 230, 82, 39, 126, 53, 93, 190, 185, 92, 82, 223, 69, 185, 180, 125, 65, 109, 158, 116, 114, 171, 27, 187];
const HASH_UNREACHABLE_TACTIC_RUN: [u8; 32] = [150, 121, 245, 186, 210, 147, 178, 251, 196, 91, 224, 18, 233, 76, 114, 195, 51, 177, 77, 246, 58, 184, 27, 88, 30, 220, 87, 86, 136, 147, 218, 207];
const HASH_UNNECESSARY_SEQ_FOCUS_MARK: [u8; 32] = [191, 104, 103, 139, 30, 144, 169, 15, 91, 139, 112, 202, 56, 145, 245, 87, 2, 1, 238, 215, 89, 132, 31, 6, 82, 167, 247, 139, 218, 238, 70, 13];

/// Cached verified function IDs and globals for Batteries / Aesop fast paths.
#[derive(Default)]
pub(super) struct DepFnIds {
    checked: bool,
    lam0: Option<u32>,
    lam3: Option<u32>,
    parser_ext: Option<Obj>,
    ignore_tactic_kinds_ref: Option<Obj>,
}

impl DepFnIds {
    pub(super) fn clear(&mut self) {
        self.checked = false;
        self.lam0 = None;
        self.lam3 = None;
        self.parser_ext = None;
        self.ignore_tactic_kinds_ref = None;
    }

    fn resolve<C: Core>(rt: &mut Rt<H<C>>) -> (Option<u32>, Option<u32>) {
        if rt.host.exts.dep_fn_ids.checked {
            return (rt.host.exts.dep_fn_ids.lam0, rt.host.exts.dep_fn_ids.lam3);
        }
        let find_verified = |rt: &Rt<H<C>>, name: &str, expected: [u8; 32]| -> Option<u32> {
            let f = rt.find_str(name)?;
            let h = rt.decl_hash_of(f)?;
            (h == expected).then_some(f)
        };
        let lam0 = find_verified(rt, NAME_MAP_LAM0_NAME, HASH_NAME_MAP_LAM0);
        let lam3 = find_verified(rt, NAME_MAP_LAM3_NAME, HASH_NAME_MAP_LAM3);
        rt.host.exts.dep_fn_ids.checked = true; rt.host.exts.dep_fn_ids.lam0 = lam0; rt.host.exts.dep_fn_ids.lam3 = lam3;
        (lam0, lam3)
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<H<C>>) {
    rt.over_typed_if_matches(NAME_MAP_FIND_NAME, HASH_NAME_MAP_FIND, name_map_ext_find::<C>());
    rt.over_typed_if_matches(NAME_MAP_LAM3_NAME, HASH_NAME_MAP_LAM3, name_map_ext_build_tree::<C>());
    rt.over_typed_if_matches(
        AESOP_HAS_UNKNOWN_FVAR_NAME,
        HASH_AESOP_HAS_UNKNOWN_FVAR,
        aesop_has_unknown_fvar::<C>(),
    );
    rt.over_typed_if_matches(
        UNREACHABLE_TACTIC_RUN_NAME,
        HASH_UNREACHABLE_TACTIC_RUN,
        batteries_unreachable_tactic_run::<C>(),
    );
    rt.over_typed_if_matches(
        UNNECESSARY_SEQ_FOCUS_MARK_NAME,
        HASH_UNNECESSARY_SEQ_FOCUS_MARK,
        batteries_unnecessary_seq_focus_mark::<C>(),
    );
}

/// Look up `key` in a `NameMapExtension` thunk without forcing the imported `NameMap` RB-tree thunk.
fn lookup_name_map_thunk<C: Core>(
    rt: &mut Rt<H<C>>,
    mut thunk: Ref<'_>,
    key: Ref<'_, lean::Name>,
    lam0: Option<u32>,
    lam3: Option<u32>,
) -> Option<Obj> {
    let mut hops = 0usize;
    loop {
        if let Some(val) = thunk.thunk_value_ref() {
            let tree = val.downcast::<TreeImpl<lean::Name, Any>>().ok()?;
            return Some(
                name_tree_value(tree, key)
                    .map_or_else(Obj::none, |v| Obj::some(v.to_owned()))
                    .erase(),
            );
        }
        let closure = thunk.thunk_closure_ref()?;
        let (fun_id, captures) = closure.closure_captures()?;
        if Some(fun_id) == lam0 && captures.len() == 2 {
            let pair = captures[0];
            let k = pair.field(0).downcast::<lean::Name>().ok()?;
            if lean_rt::name::eq(k, key) {
                return Some(Obj::some(pair.field(1).to_owned()).erase());
            }
            thunk = captures[1];
            hops += 1;
            if hops > 4096 {
                return None;
            }
            continue;
        }
        if Some(fun_id) == lam3 && captures.len() == 1 {
            let arr = captures[0];
            let arr_id = arr.id();
            if let Some(entry) = rt.host.exts.name_map_ext_cache.get(&arr_id) {
                return Some(
                    entry
                        .1
                        .get(&NameRef(key))
                        .map_or_else(Obj::none, |v| Obj::some(v.clone()))
                        .erase(),
                );
            }
            let outer_n = arr.array_size();
            let mut total = 0usize;
            for i in 0..outer_n {
                total += arr.array_get(i).array_size();
            }
            let mut map: NameMap<Obj> = NameMap::with_capacity_and_hasher(total, Default::default());
            for i in 0..outer_n {
                let inner = arr.array_get(i);
                let inner_n = inner.array_size();
                for j in 0..inner_n {
                    let pair = inner.array_get(j);
                    let k = pair.field(0).downcast::<lean::Name>().ok()?;
                    map.insert(NameKey::of(k), pair.field(1).to_owned());
                }
            }
            let res = map
                .get(&NameRef(key))
                .map_or_else(Obj::none, |v| Obj::some(v.clone()))
                .erase();
            rt.host.exts.name_map_ext_cache.insert(arr_id, (Identity::new(arr.to_owned()), map));
            return Some(res);
        }
        return None;
    }
}

lean_rt::prim! {
    /// Batteries `Lean.NameMapExtension.find?._redArg (ext, env, name)`.
    fn name_map_ext_find[C: Core](rt: H<C>, ext: Ref, env: Obj, name: Ref) -> Obj {
        let checked_env = Env::resolve(rt, env.borrow())?;
        let async_mode = ext.field(0).field(2);
        if !async_mode.is_scalar() || env::lean_states(checked_env.exts()) {
            return rt.fallback_fn((ext, env, name));
        }
        let Ok(key) = name.downcast::<lean::Name>() else {
            return rt.fallback_fn((ext, env, name));
        };
        let (lam0, lam3) = DepFnIds::resolve(rt);
        let thunk_obj = env::with_simple_state(rt, ext, checked_env, async_mode, |s| Ok(s.to_owned()))?;
        if let Some(res) = lookup_name_map_thunk(rt, thunk_obj.borrow(), key, lam0, lam3) {
            return Ok(res);
        }
        rt.fallback_fn((ext, env, name))
    }
}

lean_rt::prim! {
    /// Batteries `Lean.registerNameMapExtension._redArg._lam_3 (arr, unit)`: build Lean `NameMap` in Rust.
    fn name_map_ext_build_tree[C: Core](rt: H<C>, arr: Ref, unit: Obj) -> Obj {
        let mut tree: Obj<TreeImpl<lean::Name, Any>> = tree_leaf();
        let outer_n = arr.array_size();
        for i in 0..outer_n {
            let inner = arr.array_get(i);
            let inner_n = inner.array_size();
            for j in 0..inner_n {
                let pair = inner.array_get(j);
                let Ok(k) = pair.field(0).downcast::<lean::Name>() else {
                    return rt.fallback_fn((arr, unit));
                };
                tree = name_tree_insert(tree, k.to_owned(), pair.field(1).to_owned())?;
            }
        }
        Ok(tree.erase())
    }
}

#[inline(always)]
fn lctx_contains(root: Ref<'_, lean::PhmNode<lean::FVarId, lean::LocalDecl>>, fvar: Ref<'_, lean::Name>) -> bool {
    let h = mix_hash(0, lean_rt::name::hash(fvar));
    phm::phm_find(root, h, |k| Ok::<bool, ()>(lean_rt::name::eq(k, fvar)))
        .ok()
        .flatten()
        .is_some()
}

lean_rt::prim! {
    /// Aesop `Expr.hasAnyFVar.visit._at_.Aesop.hasUnknownFVar.spec_0 (lctx, e) -> Bool`.
    fn aesop_has_unknown_fvar[C: Core](rt: H<C>, lctx_raw: Ref, e_raw: Ref) -> bool {
        let Ok(lctx) = lctx_raw.downcast::<LocalContext>() else {
            return rt.fallback_fn((lctx_raw, e_raw));
        };
        let root = lctx.fvar_id_to_decl();

        enum Work<'a> {
            Engine(Expr),
            Lean(Ref<'a>),
        }

        let mut stack: SmallVec<[Work<'_>; 32]> = SmallVec::new();
        let mut seen_engine: FxHashSet<Expr> = FxHashSet::default();
        let mut seen_lean: FxHashSet<usize> = FxHashSet::default();

        if let Some(eng) = handles::expr_handle(&mut rt.host, e_raw)? {
            if !rt.host.elab_held().m.st_ref().has_fvar(eng) {
                return Ok(false);
            }
            stack.push(Work::Engine(eng));
        } else if !e_raw.is_external() {
            if e_raw.scalar_field::<u64>(e_raw.num_objs(), 0) & (1u64 << 40) == 0 {
                return Ok(false);
            }
            stack.push(Work::Lean(e_raw));
        } else {
            return rt.fallback_fn((lctx_raw, e_raw));
        }

        while let Some(item) = stack.pop() {
            match item {
                Work::Engine(e) => {
                    if !seen_engine.insert(e) {
                        continue;
                    }
                    let node = {
                        let st = rt.host.elab_held().m.st_ref();
                        if !st.has_fvar(e) {
                            continue;
                        }
                        st.get(e)
                    };
                    match node {
                        E::FVar(i) => {
                            let name = handles::fvar_name(&mut rt.host, i);
                            if !lctx_contains(root, name.borrow()) {
                                return Ok(true);
                            }
                        }
                        E::App(f, a) => {
                            stack.push(Work::Engine(a));
                            stack.push(Work::Engine(f));
                        }
                        E::Lam(_, _, t, b) | E::Pi(_, _, t, b) => {
                            stack.push(Work::Engine(b));
                            stack.push(Work::Engine(t));
                        }
                        E::Let(_, t, v, b, _) => {
                            stack.push(Work::Engine(b));
                            stack.push(Work::Engine(v));
                            stack.push(Work::Engine(t));
                        }
                        E::MData(_, x) | E::Proj(_, _, x) => {
                            stack.push(Work::Engine(x));
                        }
                        _ => {}
                    }
                }
                Work::Lean(o) => {
                    if o.is_external() {
                        if let Some(eng) = handles::expr_handle(&mut rt.host, o)? {
                            stack.push(Work::Engine(eng));
                            continue;
                        }
                        return rt.fallback_fn((lctx_raw, e_raw));
                    }
                    if !seen_lean.insert(o.addr()) {
                        continue;
                    }
                    if o.scalar_field::<u64>(o.num_objs(), 0) & (1u64 << 40) == 0 {
                        continue;
                    }
                    match o.tag() {
                        1 => {
                            let Ok(fid) = o.field(0).downcast::<lean::Name>() else {
                                return rt.fallback_fn((lctx_raw, e_raw));
                            };
                            if !lctx_contains(root, fid) {
                                return Ok(true);
                            }
                        }
                        5 => {
                            stack.push(Work::Lean(o.field(1)));
                            stack.push(Work::Lean(o.field(0)));
                        }
                        6 | 7 => {
                            stack.push(Work::Lean(o.field(2)));
                            stack.push(Work::Lean(o.field(1)));
                        }
                        8 => {
                            stack.push(Work::Lean(o.field(3)));
                            stack.push(Work::Lean(o.field(2)));
                            stack.push(Work::Lean(o.field(1)));
                        }
                        10 => {
                            stack.push(Work::Lean(o.field(1)));
                        }
                        11 => {
                            stack.push(Work::Lean(o.field(2)));
                        }
                        _ => {}
                    }
                }
            }
        }
        Ok(false)
    }
}

// ---------------------------------------------------------------------------
// Batteries.Linter.UnreachableTactic & Batteries.Linter.UnnecessarySeqFocus
// ---------------------------------------------------------------------------
// Uses direct safe `Ref` field accessors (zero `unsafe`, zero deep `Shape` validation) because
// `over_typed_if_matches` pins the exact structural IR hash of the Batteries functions.

#[inline]
fn lean_name_eq_raw(mut a: Ref<'_>, mut b: Ref<'_>) -> bool {
    loop {
        if a.same(b) {
            return true;
        }
        if a.is_scalar() || b.is_scalar() {
            return false;
        }
        let ta = a.tag();
        if ta != b.tag() {
            return false;
        }
        if a.scalar_field::<u64>(2, 0) != b.scalar_field::<u64>(2, 0) {
            return false;
        }
        match ta {
            1 => {
                if a.field(1).str().as_bytes() != b.field(1).str().as_bytes() {
                    return false;
                }
            }
            2 => {
                let na = a.field(1);
                let nb = b.field(1);
                if na.is_scalar() && nb.is_scalar() {
                    if na.unbox() != nb.unbox() {
                        return false;
                    }
                } else if !na.same(nb) {
                    return match (na.downcast::<lean_rt::view::Nat>(), nb.downcast::<lean_rt::view::Nat>()) {
                        (Ok(xa), Ok(xb)) => xa.eq(xb),
                        _ => false,
                    };
                }
            }
            _ => return false,
        }
        a = a.field(0);
        b = b.field(0);
    }
}


#[inline]
fn lean_name_hash_raw(n: Ref<'_>) -> Option<u64> {
    if n.is_scalar() {
        return Some(1723);
    }
    // `Lean.Name.str` (tag 1, 2 objs) and `Lean.Name.num` (tag 2, 2 objs) store the cached `u64` hash at scalar_field(2, 0).
    let t = n.tag();
    if t == 1 || t == 2 {
        Some(n.scalar_field::<u64>(2, 0))
    } else {
        None
    }
}

#[inline]
fn nat_to_usize_raw(n: Ref<'_>) -> Option<usize> {
    if n.is_scalar() {
        Some(n.unbox())
    } else {
        None
    }
}

#[inline]
fn source_info_pos_canonical_raw(info: Ref<'_>) -> Option<Option<usize>> {
    if info.is_scalar() {
        return None; // SourceInfo.none (scalar 2)
    }
    match info.tag() {
        0 => Some(nat_to_usize_raw(info.field(1))), // original(leading, pos, trailing, end_pos)
        1 if info.scalar_field::<u8>(2, 0) != 0 => Some(nat_to_usize_raw(info.field(0))), // synthetic(pos, end_pos, canonical)
        _ => None,
    }
}

#[inline]
fn source_info_end_pos_canonical_raw(info: Ref<'_>) -> Option<Option<usize>> {
    if info.is_scalar() {
        return None;
    }
    match info.tag() {
        0 => Some(nat_to_usize_raw(info.field(3))),
        1 if info.scalar_field::<u8>(2, 0) != 0 => Some(nat_to_usize_raw(info.field(1))),
        _ => None,
    }
}

/// Exact match for Lean's `Syntax.getHeadInfo?`.
fn stx_head_info_raw(stx: Ref<'_>) -> Option<Ref<'_>> {
    if stx.is_scalar() {
        return None; // Syntax.missing
    }
    match stx.tag() {
        2 | 3 => Some(stx.field(0)), // atom(info, val) | ident(info, ...)
        1 => {
            let info = stx.field(0);
            if info.is_scalar() {
                let args = stx.field(2);
                let n = args.array_size();
                for i in 0..n {
                    if let Some(found) = stx_head_info_raw(args.array_get(i)) {
                        return Some(found);
                    }
                }
                None
            } else {
                Some(info)
            }
        }
        _ => None,
    }
}

/// Exact match for Lean's `Syntax.getTailPos? (canonicalOnly := true)`.
fn stx_tail_pos_canonical_raw(stx: Ref<'_>) -> Result<Option<usize>, ()> {
    if stx.is_scalar() {
        return Ok(None);
    }
    match stx.tag() {
        2 | 3 => match source_info_end_pos_canonical_raw(stx.field(0)) {
            Some(Some(p)) => Ok(Some(p)),
            Some(None) => Err(()),
            None => Ok(None),
        },
        1 => {
            match source_info_end_pos_canonical_raw(stx.field(0)) {
                Some(Some(p)) => return Ok(Some(p)),
                Some(None) => return Err(()),
                None => {}
            }
            let args = stx.field(2);
            for idx in (0..args.array_size()).rev() {
                if let Some(p) = stx_tail_pos_canonical_raw(args.array_get(idx))? {
                    return Ok(Some(p));
                }
            }
            Ok(None)
        }
        _ => Ok(None),
    }
}

/// Exact match for Lean's `Syntax.getRange? (canonicalOnly := true)`.
#[inline]
fn stx_range_canonical_raw(stx: Ref<'_>) -> Result<Option<(usize, usize)>, ()> {
    let Some(head_info) = stx_head_info_raw(stx) else {
        return Ok(None);
    };
    let start = match source_info_pos_canonical_raw(head_info) {
        Some(Some(p)) => p,
        Some(None) => return Err(()),
        None => return Ok(None),
    };
    let Some(stop) = stx_tail_pos_canonical_raw(stx)? else {
        return Ok(None);
    };
    Ok(Some((start, stop)))
}

#[inline]
fn phm_find_name_raw<'a>(mut node: Ref<'a>, key: Ref<'_>, mut hash: u64) -> Option<Ref<'a>> {
    loop {
        match node.tag() {
            0 => {
                let es = node.field(0);
                let entry = es.array_get((hash & 31) as usize);
                if entry.is_scalar() {
                    return None; // Entry.null (scalar 2)
                }
                match entry.tag() {
                    0 => {
                        if lean_name_eq_raw(entry.field(0), key) {
                            return Some(entry.field(1));
                        }
                        return None;
                    }
                    1 => {
                        node = entry.field(0);
                        hash >>= 5;
                    }
                    _ => return None,
                }
            }
            1 => {
                let ks = node.field(0);
                let vs = node.field(1);
                let n = ks.array_size();
                for i in 0..n {
                    if lean_name_eq_raw(ks.array_get(i), key) {
                        return Some(vs.array_get(i));
                    }
                }
                return None;
            }
            _ => return None,
        }
    }
}

#[inline]
fn name_hashset_contains_raw(map: Ref<'_>, key: Ref<'_>, h: u64) -> bool {
    let buckets = map.field(1);
    let len = buckets.array_size();
    if len == 0 {
        return false;
    }
    let fold = h ^ (h >> 32);
    let idx = ((fold ^ (fold >> 16)) as usize) & (len - 1);
    let mut node = buckets.array_get(idx);
    while !node.is_scalar() {
        // AssocList.cons(key, val, tail)
        if lean_name_eq_raw(node.field(0), key) {
            return true;
        }
        node = node.field(2);
    }
    false
}

#[inline]
fn is_ignore_tactic_kind_raw(ignore_kinds: Ref<'_>, k: Ref<'_>, h: u64) -> bool {
    if !k.is_scalar() && k.tag() == 1 && k.field(1).str().as_bytes() == b"quot" {
        return true;
    }
    name_hashset_contains_raw(ignore_kinds, k, h)
}

fn collect_tactic_ranges_raw(
    stx: Ref<'_>,
    ignore_kinds: Ref<'_>,
    tactics: Ref<'_>,
    convs: Ref<'_>,
    pending: &mut FxHashSet<(usize, usize)>,
) -> Result<(), ()> {
    let mut stack: SmallVec<[Ref<'_>; 32]> = SmallVec::new();
    stack.push(stx);
    while let Some(cur) = stack.pop() {
        if !cur.is_scalar() && cur.tag() == 1 {
            let k = cur.field(1);
            let h = lean_name_hash_raw(k).ok_or(())?;
            if !is_ignore_tactic_kind_raw(ignore_kinds, k, h) {
                let args = cur.field(2);
                for i in (0..args.array_size()).rev() {
                    stack.push(args.array_get(i));
                }
            }
            if phm_find_name_raw(tactics, k, h).is_some() || phm_find_name_raw(convs, k, h).is_some() {
                if let Some(r) = stx_range_canonical_raw(cur)? {
                    pending.insert(r);
                }
            }
        }
    }
    Ok(())
}

#[inline]
fn push_parray_raw<'a>(
    pa: Ref<'a>,
    node_stack: &mut SmallVec<[Ref<'a>; 16]>,
    tree_stack: &mut SmallVec<[Ref<'a>; 64]>,
) {
    let tail = pa.field(1);
    for i in (0..tail.array_size()).rev() {
        tree_stack.push(tail.array_get(i));
    }
    node_stack.push(pa.field(0));
    while let Some(node) = node_stack.pop() {
        match node.tag() {
            1 => {
                let vs = node.field(0);
                for i in (0..vs.array_size()).rev() {
                    tree_stack.push(vs.array_get(i));
                }
            }
            0 => {
                let cs = node.field(0);
                for i in 0..cs.array_size() {
                    node_stack.push(cs.array_get(i));
                }
            }
            _ => {}
        }
    }
}

fn erase_used_tactics_in_trees_raw(
    trees: Ref<'_>,
    pending: &mut FxHashSet<(usize, usize)>,
) -> Result<(), ()> {
    let mut node_stack: SmallVec<[Ref<'_>; 16]> = SmallVec::new();
    let mut tree_stack: SmallVec<[Ref<'_>; 64]> = SmallVec::new();
    push_parray_raw(trees, &mut node_stack, &mut tree_stack);
    while let Some(tree) = tree_stack.pop() {
        match tree.tag() {
            1 => {
                // InfoTree.node(info, children)
                let info = tree.field(0);
                if !info.is_scalar() && info.tag() == 0 {
                    // Info.ofTacticInfo(ti) -> ti.toElabInfo.stx
                    let stx = info.field(0).field(0).field(1);
                    if let Some(r) = stx_range_canonical_raw(stx)? {
                        pending.remove(&r);
                        if pending.is_empty() {
                            return Ok(());
                        }
                    }
                }
                push_parray_raw(tree.field(1), &mut node_stack, &mut tree_stack);
            }
            0 => {
                // InfoTree.context(ctx, t)
                tree_stack.push(tree.field(1));
            }
            _ => {}
        }
    }
    Ok(())
}

fn resolve_parser_ext<C: Core>(rt: &mut Rt<H<C>>) -> Option<Obj> {
    if let Some(ref ext) = rt.host.exts.dep_fn_ids.parser_ext {
        return Some(ext.clone());
    }
    let f = rt.find_str("Lean.Parser.parserExtension")?;
    let ext = rt.call_values(f, Vec::new()).ok()?;
    rt.host.exts.dep_fn_ids.parser_ext = Some(ext.clone());
    Some(ext)
}

fn resolve_ignore_tactic_kinds_ref<C: Core>(rt: &mut Rt<H<C>>) -> Option<Obj> {
    if let Some(ref r) = rt.host.exts.dep_fn_ids.ignore_tactic_kinds_ref {
        return Some(r.clone());
    }
    let f = rt.find_str("Batteries.Linter.UnreachableTactic.ignoreTacticKindsRef")?;
    let r = rt.call_values(f, Vec::new()).ok()?;
    if !matches!(r.borrow().object_kind(), ObjKind::Ref) {
        return None;
    }
    rt.host.exts.dep_fn_ids.ignore_tactic_kinds_ref = Some(r.clone());
    Some(r)
}

#[inline]
fn is_simple_name_raw(mut cur: Ref<'_>, parts: &[&[u8]]) -> bool {
    for &part in parts.iter().rev() {
        if cur.is_scalar() || cur.tag() != 1 || cur.field(1).str().as_bytes() != part {
            return false;
        }
        cur = cur.field(0);
    }
    cur.is_scalar()
}

#[inline]
fn is_seq_focus_tactic_kind_raw(k: Ref<'_>) -> bool {
    if k.is_scalar() || k.tag() != 1 {
        return false;
    }
    let b = k.field(1).str().as_bytes();
    if b == b"tactic_<;>_" {
        is_simple_name_raw(k.field(0), &[b"Lean", b"Parser", b"Tactic"])
    } else if b == b"conv_<;>_" {
        is_simple_name_raw(k.field(0), &[b"Lean", b"Parser", b"Tactic", b"Conv"])
    } else {
        false
    }
}

fn trees_contain_seq_focus_raw(trees: Ref<'_>) -> bool {
    let mut node_stack: SmallVec<[Ref<'_>; 16]> = SmallVec::new();
    let mut tree_stack: SmallVec<[Ref<'_>; 64]> = SmallVec::new();
    push_parray_raw(trees, &mut node_stack, &mut tree_stack);
    while let Some(tree) = tree_stack.pop() {
        match tree.tag() {
            1 => {
                let info = tree.field(0);
                if !info.is_scalar() && info.tag() == 0 {
                    let stx = info.field(0).field(0).field(1);
                    if !stx.is_scalar() && stx.tag() == 1 && is_seq_focus_tactic_kind_raw(stx.field(1)) {
                        return true;
                    }
                }
                push_parray_raw(tree.field(1), &mut node_stack, &mut tree_stack);
            }
            0 => {
                tree_stack.push(tree.field(1));
            }
            _ => {}
        }
    }
    false
}

lean_rt::prim! {
    /// Batteries `Batteries.Linter.UnreachableTactic.unreachableTacticLinter._lam_0`:
    /// fast native walk over `stx` and `infoState.trees` using a Rust `FxHashSet`; falls back to Lean
    /// if any tactic range remains unreachable (handling options, `unreachable` exclusions, sorting, and `logLint`).
    fn batteries_unreachable_tactic_run[C: Core](
        rt: H<C>,
        x1: Ref,
        stx_raw: Obj,
        cmd_ctx: Ref,
        cmd_st_ref_raw: Ref,
        w: Erased
    ) -> Obj {
        if !matches!(cmd_st_ref_raw.object_kind(), ObjKind::Ref) {
            return rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w));
        }
        let cmd_st = cmd_st_ref_raw.read_ref_cell(false);
        let ist = cmd_st.borrow().field(8); // CommandState.infoState
        if ist.scalar_field::<u8>(3, 0) == 0 {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)).erase());
        }
        let env_obj = cmd_st.borrow().field(0).to_owned();
        let trees_obj = ist.field(2).to_owned();
        drop(cmd_st);
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if env::lean_states(checked_env.exts()) {
            return rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w));
        }
        let Some(parser_ext_obj) = resolve_parser_ext(rt) else {
            return rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w));
        };
        let stack_obj = env::persistent_state_in(rt, parser_ext_obj.borrow().field(1), checked_env, Ref::scalar(0))?;
        let state_stack = stack_obj.borrow().field(0);
        if state_stack.is_scalar() {
            return rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w));
        }
        let cats = state_stack.field(0).field(0).field(2); // top.state.categories
        let tactic_name = Obj::<lean::Name>::of_str("tactic");
        let conv_name = Obj::<lean::Name>::of_str("conv");
        let Some(tactics_cat) = phm_find_name_raw(cats, tactic_name.borrow().erase(), lean_rt::name::hash(tactic_name.borrow())) else {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)).erase());
        };
        let Some(convs_cat) = phm_find_name_raw(cats, conv_name.borrow().erase(), lean_rt::name::hash(conv_name.borrow())) else {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)).erase());
        };
        let Some(ignore_ref) = resolve_ignore_tactic_kinds_ref(rt) else {
            return rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w));
        };
        let ignore_kinds = ignore_ref.borrow().read_ref_cell(false);
        let mut pending: FxHashSet<(usize, usize)> = FxHashSet::default();
        if collect_tactic_ranges_raw(
            stx_raw.borrow(),
            ignore_kinds.borrow(),
            tactics_cat.field(1),
            convs_cat.field(1),
            &mut pending,
        )
        .is_err()
        {
            return rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w));
        }
        if pending.is_empty() {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)).erase());
        }
        if erase_used_tactics_in_trees_raw(trees_obj.borrow(), &mut pending).is_err() {
            return rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w));
        }
        if pending.is_empty() {
            return Ok(Obj::<EstOut<Any, Any, Any>>::ok(Obj::scalar(0)).erase());
        }
        rt.fallback_fn((x1, stx_raw, cmd_ctx, cmd_st_ref_raw, w))
    }
}

lean_rt::prim! {
    /// Batteries `Batteries.Linter.UnnecessarySeqFocus.markUsedTacticsList`:
    /// fast native scan of `trees`; if no `<;>` tactic/conv node exists anywhere in `trees`, returns `Unit`
    /// immediately without touching `env` or `map_ref`. Otherwise falls back to Lean for exact analysis.
    fn batteries_unnecessary_seq_focus_mark[C: Core](
        rt: H<C>,
        env_raw: Obj,
        trees_raw: Ref,
        map_ref: Ref,
        w: Erased
    ) -> Obj {
        if !trees_contain_seq_focus_raw(trees_raw) {
            return Ok(Obj::scalar(0));
        }
        rt.fallback_fn((env_raw, trees_raw, map_ref, w))
    }
}
