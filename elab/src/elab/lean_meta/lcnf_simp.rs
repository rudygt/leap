//! Whole-pass native implementation of `Lean.Compiler.LCNF.Decl.simp`.
//!
//! Computes the exact same fixpoint simplification as Lean's `Simp.lean` / `Simp/Main.lean`,
//! keeping `Simp.State`, `DiscrM.Context`, and a write-back `LCtx` overlay in flat Rust maps so
//! temporary declarations created and eliminated inside `simp` never touch Lean's `HashMap`s.
#![forbid(unsafe_code)]

use super::env::{self, Env};
use super::handles::tags::{FORALL, LAM};
use super::lcnf::{
    code_size_le, decl_is_cases_on_param, instantiate_pure_code_levels,
    instantiate_pure_fun_decl_levels, instantiate_pure_let_value_levels,
    instantiate_pure_params_levels, is_lc_erased_expr, is_name_simple, name_ends_with_override,
    pure_let_decl_eq,
};
use super::lcnf_types::{expr_head_const_lean, infer_proj_type_native, proj_field_is_class_fast};
use super::phm;
use super::syntax;
use super::terms::{self, fvar_hash_index, fvar_hashmap_find, has_fvar};
use super::lend::Lend as _;
use super::{MetaHost, Rt};
use crate::core::Core;
use hashbrown::HashTable;
use rustc_hash::{FxHashMap, FxHashSet};
use lean_rt::interp::R;
use lean_rt::obj::{Any, Obj, ObjId, Ref};
use lean_rt::typed::Erased;
use lean_rt::view::{Array, List, Nat, Prod, StRef};
use lean_rt::views::{
    AssocList, AssocListMut, AssocListView, CompilerMState, ConstructorVal, CoreContext, CoreState,
    EstOut, EstOutView, Expr, ExprView, FVarId, HashMapRaw, LcnfAlt, LcnfAltView, LcnfArg,
    LcnfArgView, LcnfCases, LcnfCode, LcnfCodeDecl, LcnfCodeDeclView, LcnfCodeView,
    LcnfCompilerContext, LcnfDecl, LcnfDeclValue, LcnfDeclValueView, LcnfFunDecl,
    LcnfInlineAttributeKindView, LcnfLCtx, LcnfLetDecl, LcnfLetValue, LcnfLetValueView,
    LcnfLitValue, LcnfLitValueView, LcnfParam, Level, Name, NameView, SMap,
};
use smallvec::SmallVec;

// ---------------------------------------------------------------------------
// Zero-RC-bump FVarId maps and sets
// ---------------------------------------------------------------------------



impl<V> Default for FVarMap<V> { fn default() -> Self { Self::new() } }

pub(super) struct FVarMap<V> {
    table: HashTable<(u64, Obj<FVarId>, V)>,
}

impl<V> FVarMap<V> {
    pub(super) fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    pub(super) fn is_empty(&self) -> bool {
        self.table.is_empty()
    }

    #[inline]
    pub(super) fn clear(&mut self) {
        self.table.clear();
    }

    #[inline]
    pub(super) fn get(&self, k: Ref<'_, FVarId>) -> Option<&V> {
        let h = lean_rt::name::hash(k);
        self.table
            .find(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .map(|e| &e.2)
    }

    #[inline]
    fn get_mut(&mut self, k: Ref<'_, FVarId>) -> Option<&mut V> {
        let h = lean_rt::name::hash(k);
        self.table
            .find_mut(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .map(|e| &mut e.2)
    }

    #[inline]
    pub(super) fn insert(&mut self, k: Obj<FVarId>, v: V) -> Option<V> {
        let h = lean_rt::name::hash(k.borrow());
        if let Some(entry) = self.table.find_mut(h, |e| {
            e.0 == h && (e.1.borrow().same(k.borrow()) || lean_rt::name::eq(e.1.borrow(), k.borrow()))
        }) {
            return Some(std::mem::replace(&mut entry.2, v));
        }
        self.table.insert_unique(h, (h, k, v), |e| e.0);
        None
    }

    #[inline]
    pub(super) fn remove(&mut self, k: Ref<'_, FVarId>) -> Option<V> {
        let h = lean_rt::name::hash(k);
        match self.table.find_entry(h, |e| {
            e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k))
        }) {
            Ok(occ) => Some(occ.remove().0.2),
            Err(_) => None,
        }
    }

    pub(super) fn drain(&mut self) -> impl Iterator<Item = (Obj<FVarId>, V)> + '_ {
        self.table.drain().map(|(_, k, v)| (k, v))
    }
}

struct FVarSet {
    table: HashTable<(u64, Obj<FVarId>)>,
}

impl FVarSet {
    fn new() -> Self {
        Self { table: HashTable::new() }
    }

    #[inline]
    fn clear(&mut self) {
        self.table.clear();
    }

    #[inline]
    fn contains(&self, k: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(k);
        self.table
            .find(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .is_some()
    }

    #[inline]
    fn insert(&mut self, k: Ref<'_, FVarId>) -> bool {
        let h = lean_rt::name::hash(k);
        if self
            .table
            .find(h, |e| e.0 == h && (e.1.borrow().same(k) || lean_rt::name::eq(e.1.borrow(), k)))
            .is_some()
        {
            return false;
        }
        self.table.insert_unique(h, (h, k.to_owned()), |e| e.0);
        true
    }
}

// ---------------------------------------------------------------------------
// Write-back overlay for CompilerM.State.lctx, nextIdx, and Core.State.ngen
// ---------------------------------------------------------------------------

enum OverlayEntry<T> {
    Fresh(Obj<T>),
    Updated(Obj<T>),
    Erased,
}

fn assoc_upsert_fvar<V>(
    list: Obj<AssocList<FVarId, V>>,
    key: Obj<FVarId>,
    val: Obj<V>,
) -> (Obj<AssocList<FVarId, V>>, bool) {
    let mut cur = list.borrow();
    let mut found = false;
    while let AssocListView::Cons(c) = cur.view() {
        if c.key().same(key.borrow()) || lean_rt::name::eq(c.key(), key.borrow()) {
            found = true;
            break;
        }
        cur = c.tail();
    }
    if !found {
        return (Obj::<AssocList<FVarId, V>>::cons(key, val, list), true);
    }
    fn replace<V>(
        list: Obj<AssocList<FVarId, V>>,
        key: Ref<'_, FVarId>,
        val: Obj<V>,
    ) -> Obj<AssocList<FVarId, V>> {
        match list.into_mut() {
            AssocListMut::Nil => Obj::<AssocList<FVarId, V>>::nil(),
            AssocListMut::Cons(mut c) => {
                let matched = match c.get().view() {
                    AssocListView::Cons(v) => v.key().same(key) || lean_rt::name::eq(v.key(), key),
                    AssocListView::Nil => false,
                };
                if matched {
                    c.set_value(val);
                } else {
                    c.update_tail(|t| replace(t, key, val));
                }
                c.into_obj()
            }
        }
    }
    (replace(list, key.borrow(), val), false)
}

fn assoc_erase_fvar<V>(
    list: Obj<AssocList<FVarId, V>>,
    key: Ref<'_, FVarId>,
) -> (Obj<AssocList<FVarId, V>>, bool) {
    let mut cur = list.borrow();
    let mut found = false;
    while let AssocListView::Cons(c) = cur.view() {
        if c.key().same(key) || lean_rt::name::eq(c.key(), key) {
            found = true;
            break;
        }
        cur = c.tail();
    }
    if !found {
        return (list, false);
    }
    fn remove<V>(list: Obj<AssocList<FVarId, V>>, key: Ref<'_, FVarId>) -> Obj<AssocList<FVarId, V>> {
        let matched = match list.borrow().view() {
            AssocListView::Cons(v) => v.key().same(key) || lean_rt::name::eq(v.key(), key),
            AssocListView::Nil => return list,
        };
        if matched {
            match list.borrow().view() {
                AssocListView::Cons(v) => v.tail().to_owned(),
                AssocListView::Nil => list,
            }
        } else {
            match list.into_mut() {
                AssocListMut::Cons(mut c) => {
                    c.update_tail(|t| remove(t, key));
                    c.into_obj()
                }
                AssocListMut::Nil => Obj::<AssocList<FVarId, V>>::nil(),
            }
        }
    }
    (remove(list, key), true)
}

fn apply_overlay_to_fvar_map<V>(
    map: Obj<HashMapRaw<FVarId, V>>,
    overlay: &mut FVarMap<OverlayEntry<V>>,
) -> Obj<HashMapRaw<FVarId, V>> {
    if overlay.is_empty() {
        return map;
    }
    let old_size = map.borrow().size().to_machine::<usize>().unwrap();
    let old_cap = map.borrow().buckets().len();
    let mut erases: Vec<(usize, Obj<FVarId>)> = Vec::new();
    let mut upserts: Vec<(usize, Obj<FVarId>, Obj<V>)> = Vec::new();
    for (k, entry) in overlay.drain() {
        let ih = fvar_hash_index(k.borrow());
        match entry {
            OverlayEntry::Erased => erases.push((ih, k)),
            OverlayEntry::Fresh(v) | OverlayEntry::Updated(v) => upserts.push((ih, k, v)),
        }
    }
    let mut size = old_size;
    let needed = (size + upserts.len()) * 4 / 3;
    if old_cap > 0 && old_cap.is_power_of_two() && needed <= old_cap {
        let mask = old_cap - 1;
        let mut m = map.into_mut();
        m.update_buckets(|mut buckets| {
            for (ih, k) in erases {
                let mut removed = false;
                buckets.update(ih & mask, |bkt| {
                    let (nb, r) = assoc_erase_fvar(bkt, k.borrow());
                    removed = r;
                    nb
                });
                if removed {
                    size -= 1;
                }
            }
            for (ih, k, v) in upserts {
                let mut inserted = false;
                buckets.update(ih & mask, |bkt| {
                    let (nb, ins) = assoc_upsert_fvar(bkt, k, v);
                    inserted = ins;
                    nb
                });
                if inserted {
                    size += 1;
                }
            }
            buckets
        });
        m.set_size(Obj::small(size));
        return m.into_obj();
    }
    let mut cap = old_cap.max(8);
    while needed > cap {
        cap *= 2;
    }
    let mask = cap - 1;
    let mut buckets: Vec<Obj<AssocList<FVarId, V>>> =
        (0..cap).map(|_| Obj::<AssocList<FVarId, V>>::nil()).collect();
    if old_size > 0 {
        for bkt in map.borrow().buckets().iter() {
            let mut list = bkt;
            while let AssocListView::Cons(c) = list.view() {
                let k = c.key();
                let idx = fvar_hash_index(k) & mask;
                let tail = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
                buckets[idx] = Obj::<AssocList<FVarId, V>>::cons(k.to_owned(), c.value().to_owned(), tail);
                list = c.tail();
            }
        }
    }
    drop(map);
    for (ih, k) in erases {
        let idx = ih & mask;
        let cur = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
        let (nb, removed) = assoc_erase_fvar(cur, k.borrow());
        buckets[idx] = nb;
        if removed {
            size -= 1;
        }
    }
    for (ih, k, v) in upserts {
        let idx = ih & mask;
        let cur = std::mem::replace(&mut buckets[idx], Obj::<AssocList<FVarId, V>>::nil());
        let (nb, inserted) = assoc_upsert_fvar(cur, k, v);
        buckets[idx] = nb;
        if inserted {
            size += 1;
        }
    }
    Obj::<HashMapRaw<FVarId, V>>::new(Obj::small(size), Obj::array_of(buckets.into_iter()))
}

pub(super) struct SimpOverlay {
    base_lctx: Obj<LcnfLCtx>,
    ngen_prefix: Obj<Name>,
    ngen_idx: u64,
    ngen_dirty: bool,
    next_idx: u64,
    next_idx_dirty: bool,
    params: FVarMap<OverlayEntry<LcnfParam>>,
    lets: FVarMap<OverlayEntry<LcnfLetDecl>>,
    funs: FVarMap<OverlayEntry<LcnfFunDecl>>,
    pub(super) name_x: Obj<Name>,
    pub(super) name_f: Obj<Name>,
    pub(super) name_y: Obj<Name>,
    pub(super) name_jp: Obj<Name>,
    erased_expr: Option<Obj<Expr>>,
    any_expr: Option<Obj<Expr>>,
    nat_expr: Option<Obj<Expr>>,
}

impl SimpOverlay {
    pub(super) fn from_state<C: Core>(
        rt: &Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> Option<Self> {
        let (base_lctx, next_idx) = c_st.with_value(rt, |st| {
            Some((st.lctx().to_owned(), st.next_idx().to_machine::<u64>()?))
        })?;
        let (ngen_prefix, ngen_idx) = core_st.with_value(rt, |st| {
            Some((st.ngen().name_prefix().to_owned(), st.ngen().idx().to_machine::<u64>()?))
        })?;
        Some(Self {
            base_lctx,
            ngen_prefix,
            ngen_idx,
            ngen_dirty: false,
            next_idx,
            next_idx_dirty: false,
            params: FVarMap::new(),
            lets: FVarMap::new(),
            funs: FVarMap::new(),
            name_x: Obj::<Name>::of_str("_x"),
            name_f: Obj::<Name>::of_str("_f"),
            name_y: Obj::<Name>::of_str("_y"),
            name_jp: Obj::<Name>::of_str("_jp"),
            erased_expr: None,
            any_expr: None,
            nat_expr: None,
        })
    }

    pub(super) fn reload<C: Core>(
        &mut self,
        rt: &Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> bool {
        let Some((base_lctx, next_idx)) = c_st.with_value(rt, |st| {
            Some((st.lctx().to_owned(), st.next_idx().to_machine::<u64>()?))
        }) else {
            return false;
        };
        let Some((ngen_prefix, ngen_idx)) = core_st.with_value(rt, |st| {
            Some((st.ngen().name_prefix().to_owned(), st.ngen().idx().to_machine::<u64>()?))
        }) else {
            return false;
        };
        self.base_lctx = base_lctx;
        self.next_idx = next_idx;
        self.next_idx_dirty = false;
        self.ngen_prefix = ngen_prefix;
        self.ngen_idx = ngen_idx;
        self.ngen_dirty = false;
        self.params.clear();
        self.lets.clear();
        self.funs.clear();
        true
    }

    pub(super) fn flush<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c_st: Ref<'_, StRef<CompilerMState>>,
        core_st: Ref<'_, StRef<CoreState>>,
    ) -> R<()> {
        let lctx_dirty = !self.params.is_empty() || !self.lets.is_empty() || !self.funs.is_empty();
        if lctx_dirty || self.next_idx_dirty {
            let new_next = self.next_idx;
            let update_next = self.next_idx_dirty;
            let new_lctx = c_st.modify(rt, |st| {
                let mut sm = st.into_mut();
                if update_next {
                    sm.set_next_idx(Obj::of_u64(new_next));
                }
                if lctx_dirty {
                    sm.update_lctx(|lctx| {
                        let mut lm = lctx.into_mut();
                        if !self.params.is_empty() {
                            lm.update_params_pure(|m| apply_overlay_to_fvar_map(m, &mut self.params));
                        }
                        if !self.lets.is_empty() {
                            lm.update_let_decls_pure(|m| apply_overlay_to_fvar_map(m, &mut self.lets));
                        }
                        if !self.funs.is_empty() {
                            lm.update_fun_decls_pure(|m| apply_overlay_to_fvar_map(m, &mut self.funs));
                        }
                        lm.into_obj()
                    });
                }
                let out = sm.into_obj();
                let snapshot = out.borrow().lctx().to_owned();
                (out, snapshot)
            })?;
            self.base_lctx = new_lctx;
            self.next_idx_dirty = false;
        }
        if self.ngen_dirty {
            let new_idx = self.ngen_idx;
            core_st.modify(rt, |st| {
                let mut sm = st.into_mut();
                sm.update_ngen(|ng| {
                    let mut ngm = ng.into_mut();
                    ngm.set_idx(Obj::of_u64(new_idx));
                    ngm.into_obj()
                });
                (sm.into_obj(), ())
            })?;
            self.ngen_dirty = false;
        }
        Ok(())
    }

    #[inline]
    pub(super) fn mk_fresh_fvar_id(&mut self) -> Obj<FVarId> {
        let id = Obj::<Name>::num(self.ngen_prefix.clone(), Obj::of_u64(self.ngen_idx));
        self.ngen_idx += 1;
        self.ngen_dirty = true;
        id
    }

    #[inline]
    pub(super) fn mk_fresh_binder_name(&mut self, prefix: Obj<Name>) -> Obj<Name> {
        let name = Obj::<Name>::num(prefix, Obj::of_u64(self.next_idx));
        self.next_idx += 1;
        self.next_idx_dirty = true;
        name
    }

    #[inline]
    pub(super) fn erased_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.erased_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, Obj::<Name>::of_str("lcErased"), Obj::list_of(std::iter::empty()))?;
        self.erased_expr = Some(e.clone());
        Ok(e)
    }

    #[inline]
    pub(super) fn any_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.any_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, Obj::<Name>::of_str("lcAny"), Obj::list_of(std::iter::empty()))?;
        self.any_expr = Some(e.clone());
        Ok(e)
    }

    #[inline]
    pub(super) fn nat_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<Expr>> {
        if let Some(ref e) = self.nat_expr {
            return Ok(e.clone());
        }
        let e = terms::mk_const(rt, Obj::<Name>::of_str("Nat"), Obj::list_of(std::iter::empty()))?;
        self.nat_expr = Some(e.clone());
        Ok(e)
    }

    #[inline]
    pub(super) fn find_param(&self, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfParam>> {
        if let Some(e) = self.params.get(fv) {
            return match e {
                OverlayEntry::Fresh(p) | OverlayEntry::Updated(p) => Some(p.borrow()),
                OverlayEntry::Erased => None,
            };
        }
        fvar_hashmap_find(self.base_lctx.borrow().params_pure(), fv)
    }

    #[inline]
    pub(super) fn find_let(&self, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfLetDecl>> {
        if let Some(e) = self.lets.get(fv) {
            return match e {
                OverlayEntry::Fresh(d) | OverlayEntry::Updated(d) => Some(d.borrow()),
                OverlayEntry::Erased => None,
            };
        }
        fvar_hashmap_find(self.base_lctx.borrow().let_decls_pure(), fv)
    }

    #[inline]
    pub(super) fn find_fun(&self, fv: Ref<'_, FVarId>) -> Option<Ref<'_, LcnfFunDecl>> {
        if let Some(e) = self.funs.get(fv) {
            return match e {
                OverlayEntry::Fresh(d) | OverlayEntry::Updated(d) => Some(d.borrow()),
                OverlayEntry::Erased => None,
            };
        }
        fvar_hashmap_find(self.base_lctx.borrow().fun_decls_pure(), fv)
    }

    fn find_fun_decl_prime<'s>(&'s self, mut fv: Ref<'s, FVarId>) -> Option<Obj<LcnfFunDecl>> {
        loop {
            if let Some(fd) = self.find_fun(fv) {
                return Some(fd.to_owned());
            }
            if let Some(ld) = self.find_let(fv) {
                if let LcnfLetValueView::Fvar(f) = ld.value().view()
                    && f.args().len() == 0
                {
                    fv = f.fvar_id();
                    continue;
                }
            }
            return None;
        }
    }

    #[inline]
    pub(super) fn get_type(&self, fv: Ref<'_, FVarId>) -> Option<Obj<Expr>> {
        if let Some(d) = self.find_let(fv) {
            return Some(d.type_().to_owned());
        }
        if let Some(p) = self.find_param(fv) {
            return Some(p.type_().to_owned());
        }
        if let Some(f) = self.find_fun(fv) {
            return Some(f.type_().to_owned());
        }
        None
    }

    #[inline]
    pub(super) fn get_binder_name(&self, fv: Ref<'_, FVarId>) -> Option<Obj<Name>> {
        if let Some(d) = self.find_let(fv) {
            return Some(d.binder_name().to_owned());
        }
        if let Some(p) = self.find_param(fv) {
            return Some(p.binder_name().to_owned());
        }
        if let Some(f) = self.find_fun(fv) {
            return Some(f.binder_name().to_owned());
        }
        None
    }

    #[inline]
    pub(super) fn add_param_fresh(&mut self, p: Obj<LcnfParam>) {
        let fv = p.borrow().fvar_id().to_owned();
        self.params.insert(fv, OverlayEntry::Fresh(p));
    }

    #[inline]
    pub(super) fn add_param_update(&mut self, p: Obj<LcnfParam>) {
        let fv = p.borrow().fvar_id().to_owned();
        if let Some(entry) = self.params.get_mut(fv.borrow()) {
            match entry {
                OverlayEntry::Fresh(old) => *old = p,
                _ => *entry = OverlayEntry::Updated(p),
            }
            return;
        }
        self.params.insert(fv, OverlayEntry::Updated(p));
    }

    #[inline]
    pub(super) fn add_let_fresh(&mut self, d: Obj<LcnfLetDecl>) {
        let fv = d.borrow().fvar_id().to_owned();
        self.lets.insert(fv, OverlayEntry::Fresh(d));
    }

    #[inline]
    pub(super) fn add_let_update(&mut self, d: Obj<LcnfLetDecl>) {
        let fv = d.borrow().fvar_id().to_owned();
        if let Some(entry) = self.lets.get_mut(fv.borrow()) {
            match entry {
                OverlayEntry::Fresh(old) => *old = d,
                _ => *entry = OverlayEntry::Updated(d),
            }
            return;
        }
        self.lets.insert(fv, OverlayEntry::Updated(d));
    }

    #[inline]
    pub(super) fn add_fun_fresh(&mut self, d: Obj<LcnfFunDecl>) {
        let fv = d.borrow().fvar_id().to_owned();
        self.funs.insert(fv, OverlayEntry::Fresh(d));
    }

    #[inline]
    pub(super) fn add_fun_update(&mut self, d: Obj<LcnfFunDecl>) {
        let fv = d.borrow().fvar_id().to_owned();
        if let Some(entry) = self.funs.get_mut(fv.borrow()) {
            match entry {
                OverlayEntry::Fresh(old) => *old = d,
                _ => *entry = OverlayEntry::Updated(d),
            }
            return;
        }
        self.funs.insert(fv, OverlayEntry::Updated(d));
    }

    #[inline]
    pub(super) fn erase_param_id(&mut self, fv: Ref<'_, FVarId>) {
        if let Some(OverlayEntry::Fresh(_)) = self.params.get(fv) {
            self.params.remove(fv);
            return;
        }
        self.params.insert(fv.to_owned(), OverlayEntry::Erased);
    }

    #[inline]
    pub(super) fn erase_let_id(&mut self, fv: Ref<'_, FVarId>) {
        if let Some(OverlayEntry::Fresh(_)) = self.lets.get(fv) {
            self.lets.remove(fv);
            return;
        }
        self.lets.insert(fv.to_owned(), OverlayEntry::Erased);
    }

    #[inline]
    fn erase_fun_id(&mut self, fv: Ref<'_, FVarId>) {
        if let Some(OverlayEntry::Fresh(_)) = self.funs.get(fv) {
            self.funs.remove(fv);
            return;
        }
        self.funs.insert(fv.to_owned(), OverlayEntry::Erased);
    }

    fn erase_params(&mut self, ps: Ref<'_, Array<LcnfParam>>) {
        for p in ps.iter() {
            self.erase_param_id(p.fvar_id());
        }
    }

    pub(super) fn erase_fun_decl(&mut self, d: Ref<'_, LcnfFunDecl>, recursive: bool) {
        self.erase_fun_id(d.fvar_id());
        if recursive {
            self.erase_params(d.params());
            self.erase_code(d.value());
        }
    }

    pub(super) fn erase_code(&mut self, root: Ref<'_, LcnfCode>) {
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = root;
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    self.erase_let_id(c.decl().fvar_id());
                    cur = c.k();
                    continue;
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    self.erase_params(fd.params());
                    self.erase_fun_id(fd.fvar_id());
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Jp(c) => {
                    let fd = c.decl();
                    self.erase_params(fd.params());
                    self.erase_fun_id(fd.fvar_id());
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in (0..alts.len()).rev() {
                        match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => {
                                self.erase_params(a.params());
                                stack.push(a.code());
                            }
                            LcnfAltView::Default(a) => stack.push(a.code()),
                            LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                        }
                    }
                }
                _ => {}
            }
            let Some(next) = stack.pop() else { break };
            cur = next;
        }
    }

    fn mk_let_decl_erased<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<LcnfLetDecl>> {
        let fv = self.mk_fresh_fvar_id();
        let bn = self.mk_fresh_binder_name(self.name_x.clone());
        let ty = self.erased_expr(rt)?;
        let decl = Obj::<LcnfLetDecl>::new(fv, bn, ty, Obj::<LcnfLetValue>::erased());
        self.add_let_fresh(decl.clone());
        Ok(decl)
    }

    fn mk_return_erased<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>) -> R<Obj<LcnfCode>> {
        let decl = self.mk_let_decl_erased(rt)?;
        let fv = decl.borrow().fvar_id().to_owned();
        Ok(Obj::<LcnfCode>::let_(decl, Obj::<LcnfCode>::return_(fv)))
    }

    pub(super) fn mk_aux_param(&mut self, ty: Obj<Expr>, borrow: bool) -> Obj<LcnfParam> {
        let fv = self.mk_fresh_fvar_id();
        let bn = self.mk_fresh_binder_name(self.name_y.clone());
        let p = Obj::<LcnfParam>::new(fv, bn, ty, borrow);
        self.add_param_fresh(p.clone());
        p
    }

    pub(super) fn mk_param(&mut self, bn: Obj<Name>, ty: Obj<Expr>, borrow: bool) -> Obj<LcnfParam> {
        let fv = self.mk_fresh_fvar_id();
        let bn = if matches!(bn.borrow().view(), NameView::Anonymous) {
            self.mk_fresh_binder_name(self.name_y.clone())
        } else {
            bn
        };
        let p = Obj::<LcnfParam>::new(fv, bn, ty, borrow);
        self.add_param_fresh(p.clone());
        p
    }

    pub(super) fn mk_fresh_x_name(&mut self) -> Obj<Name> {
        self.mk_fresh_binder_name(self.name_x.clone())
    }

    pub(super) fn code_infer_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut code: Ref<'_, LcnfCode>,
    ) -> R<Option<Obj<Expr>>> {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => code = c.k(),
                LcnfCodeView::Fun(c) => code = c.k(),
                LcnfCodeView::Jp(c) => code = c.k(),
                LcnfCodeView::Return(r) => return Ok(self.get_type(r.fvar_id())),
                LcnfCodeView::Jmp(j) => {
                    let Some(mut f_ty) = self.get_type(j.fvar_id()) else {
                        return Ok(None);
                    };
                    let args: SmallVec<[Obj<LcnfArg>; 8]> = j.args().iter().map(|a| a.to_owned()).collect();
                    let mut start = 0usize;
                    for i in 0..args.len() {
                        f_ty = terms::head_beta(rt, f_ty)?;
                        if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                            f_ty = f.body(rt)?.to_owned();
                        } else {
                            if start < i {
                                let mut exprs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(i - start);
                                for a in &args[start..i] {
                                    exprs.push(match a.borrow().view() {
                                        LcnfArgView::Erased => self.erased_expr(rt)?,
                                        LcnfArgView::Type(t) => t.expr().to_owned(),
                                        LcnfArgView::Fvar(f) => terms::constructors::mk_fvar(f.fvar_id().to_owned()),
                                    });
                                }
                                let refs: SmallVec<[Ref<'_, Expr>; 8]> = exprs.iter().map(|x| x.borrow()).collect();
                                f_ty = terms::instantiate(rt, f_ty.borrow(), 0, &refs, true)?;
                            }
                            f_ty = terms::head_beta(rt, f_ty)?;
                            if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                                start = i;
                                f_ty = f.body(rt)?.to_owned();
                            } else {
                                return Ok(Some(self.any_expr(rt)?));
                            }
                        }
                    }
                    if start < args.len() {
                        let mut exprs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(args.len() - start);
                        for a in &args[start..] {
                            exprs.push(match a.borrow().view() {
                                LcnfArgView::Erased => self.erased_expr(rt)?,
                                LcnfArgView::Type(t) => t.expr().to_owned(),
                                LcnfArgView::Fvar(f) => terms::constructors::mk_fvar(f.fvar_id().to_owned()),
                            });
                        }
                        let refs: SmallVec<[Ref<'_, Expr>; 8]> = exprs.iter().map(|x| x.borrow()).collect();
                        f_ty = terms::instantiate(rt, f_ty.borrow(), 0, &refs, true)?;
                    }
                    return Ok(Some(terms::head_beta(rt, f_ty)?));
                }
                LcnfCodeView::Unreach(u) => return Ok(Some(u.type_().to_owned())),
                LcnfCodeView::Cases(c) => return Ok(Some(c.cases().result_type().to_owned())),
                _ => return Ok(None),
            }
        }
    }

    pub(super) fn mk_let_decl(&mut self, bn: Obj<Name>, ty: Obj<Expr>, val: Obj<LcnfLetValue>) -> Obj<LcnfLetDecl> {
        let fv = self.mk_fresh_fvar_id();
        let bn = if matches!(bn.borrow().view(), NameView::Anonymous) {
            self.mk_fresh_binder_name(self.name_x.clone())
        } else {
            bn
        };
        let d = Obj::<LcnfLetDecl>::new(fv, bn, ty, val);
        self.add_let_fresh(d.clone());
        d
    }

    pub(super) fn mk_fun_decl(
        &mut self,
        bn: Obj<Name>,
        ty: Obj<Expr>,
        params: Obj<Array<LcnfParam>>,
        val: Obj<LcnfCode>,
    ) -> Obj<LcnfFunDecl> {
        let fv = self.mk_fresh_fvar_id();
        let bn = if matches!(bn.borrow().view(), NameView::Anonymous) {
            self.mk_fresh_binder_name(self.name_f.clone())
        } else {
            bn
        };
        let d = Obj::<LcnfFunDecl>::new(fv, bn, params, ty, val);
        self.add_fun_fresh(d.clone());
        d
    }
}

// ---------------------------------------------------------------------------
// Small pure helpers matching Lean's LCNF definitions
// ---------------------------------------------------------------------------

/// Returns `Some(accepts_const)` for Lean's built-in `ConstantFold` folders (which only fire
/// when at least one `FVar` argument is bound to a literal — or a constructor for `Bool.decEq`,
/// `List.toArray`, `Task.get`), or `None` for any user-registered folder.
fn builtin_folder_accepts_const(n: Ref<'_, Name>) -> Option<bool> {
    let NameView::Str(s) = n.view() else { return None };
    let NameView::Str(pre) = s.pre().view() else { return None };
    if !pre.pre().is_scalar() {
        return None;
    }
    match pre.str().bytes() {
        b"Nat" | b"UInt8" | b"UInt16" | b"UInt32" | b"UInt64" | b"USize" | b"String" | b"Char" => Some(false),
        b"Bool" | b"List" | b"Task" => Some(true),
        _ => None,
    }
}

fn is_marked_borrowed_lean<C: Core>(rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<bool> {
    if let ExprView::Mdata(m) = e.view(rt)? {
        let mut cur = m.data(rt)?;
        while let Some((pair, tail)) = cur.uncons() {
            if let NameView::Str(k) = pair.fst().view()
                && k.pre().is_scalar()
                && k.str().bytes() == b"borrowed"
            {
                return Ok(matches!(pair.snd().view(), lean_rt::views::DataValueView::OfBool(b) if b.v()));
            }
            cur = tail;
        }
    }
    Ok(false)
}

fn name_is_internal(mut n: Ref<'_, Name>) -> bool {
    loop {
        match n.view() {
            NameView::Anonymous => return false,
            NameView::Num(x) => n = x.pre(),
            NameView::Str(x) => {
                if x.str().bytes().first() == Some(&b'_') {
                    return true;
                }
                n = x.pre();
            }
        }
    }
}

fn name_hashmap_contains(map: Ref<'_, HashMapRaw<Name, Any>>, name: Ref<'_, Name>) -> bool {
    let buckets = map.buckets();
    let len = buckets.len();
    if len == 0 {
        return false;
    }
    let hash = name.hash();
    let fold = hash ^ (hash >> 32);
    let idx = ((fold ^ (fold >> 16)) as usize) & (len - 1);
    let mut list = buckets.get(idx).expect("a bucket of the hash");
    while let AssocListView::Cons(c) = list.view() {
        if c.key().same(name) || lean_rt::name::eq(c.key(), name) {
            return true;
        }
        list = c.tail();
    }
    false
}

pub(super) fn smap_contains_name(smap: Ref<'_, SMap<Name, Any>>, name: Ref<'_, Name>) -> bool {
    if name_hashmap_contains(smap.field1(), name) {
        return true;
    }
    if !smap.field0() {
        return phm::name_value(smap.field2(), name).is_some();
    }
    false
}

fn one_exit_point_quick(mut code: Ref<'_, LcnfCode>) -> bool {
    loop {
        match code.view() {
            LcnfCodeView::Let(c) => code = c.k(),
            LcnfCodeView::Fun(c) => code = c.k(),
            LcnfCodeView::Cases(c) => {
                let alts = c.cases().alts();
                if alts.len() != 1 {
                    return false;
                }
                code = match alts.get(0).unwrap().view() {
                    LcnfAltView::Alt(a) => a.code(),
                    LcnfAltView::Default(a) => a.code(),
                    LcnfAltView::CtorAlt(a) => a.code(),
                };
            }
            LcnfCodeView::Return(_) => return true,
            _ => return false,
        }
    }
}

fn code_is_return_of(code: Ref<'_, LcnfCode>, fv: Ref<'_, FVarId>) -> bool {
    match code.view() {
        LcnfCodeView::Return(r) => r.fvar_id().same(fv) || lean_rt::name::eq(r.fvar_id(), fv),
        _ => false,
    }
}

fn get_arrow_arity<C: Core>(rt: &mut Rt<MetaHost<C>>, mut e: Ref<'_, Expr>) -> R<usize> {
    let mut n = 0usize;
    loop {
        match e.view(rt)? {
            ExprView::ForallE(f) => {
                n += 1;
                e = f.body(rt)?;
            }
            _ => return Ok(n),
        }
    }
}

fn is_jp_cases_candidate(code: Ref<'_, LcnfCode>, small_threshold: u64) -> bool {
    let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
    let mut cur = code;
    loop {
        match cur.view() {
            LcnfCodeView::Let(c) => {
                cur = c.k();
                continue;
            }
            LcnfCodeView::Fun(c) => {
                stack.push(c.k());
                cur = c.decl().value();
                continue;
            }
            LcnfCodeView::Jp(c) => {
                let fd = c.decl();
                let params = fd.params();
                if params.len() > 0 {
                    let mut pcur = fd.value();
                    let mut prefix = 0u64;
                    while prefix <= small_threshold {
                        match pcur.view() {
                            LcnfCodeView::Let(x) => {
                                prefix += 1;
                                pcur = x.k();
                            }
                            LcnfCodeView::Cases(cs) => {
                                let discr = cs.cases().discr();
                                if params
                                    .iter()
                                    .any(|p| p.fvar_id().same(discr) || lean_rt::name::eq(p.fvar_id(), discr))
                                {
                                    return true;
                                }
                                break;
                            }
                            _ => break,
                        }
                    }
                }
                stack.push(c.k());
                cur = fd.value();
                continue;
            }
            LcnfCodeView::Cases(c) => {
                let alts = c.cases().alts();
                for i in 0..alts.len() {
                    let k = match alts.get(i).unwrap().view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                    };
                    stack.push(k);
                }
            }
            _ => {}
        }
        let Some(next) = stack.pop() else { return false };
        cur = next;
    }
}

fn let_value_to_expr<C: Core>(rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> R<Option<Obj<Expr>>> {
    let LcnfLetValueView::Const(c) = v.view() else {
        return Ok(None);
    };
    let mut e = terms::mk_const(rt, c.decl_name().to_owned(), c.us().to_owned())?;
    let mut erased_cache: Option<Obj<Expr>> = None;
    for a in c.args().iter() {
        let ae = match a.view() {
            LcnfArgView::Erased => {
                if erased_cache.is_none() {
                    erased_cache = Some(terms::mk_const(
                        rt,
                        Obj::<Name>::of_str("lcErased"),
                        Obj::list_of(std::iter::empty()),
                    )?);
                }
                erased_cache.as_ref().unwrap().clone()
            }
            LcnfArgView::Fvar(f) => terms::mk_fvar(f.fvar_id().to_owned()),
            LcnfArgView::Type(t) => t.expr().to_owned(),
        };
        e = terms::mk_app(rt, e, ae)?;
    }
    Ok(Some(e))
}

fn arg_to_let_value(arg: Ref<'_, LcnfArg>) -> Obj<LcnfLetValue> {
    match arg.view() {
        LcnfArgView::Fvar(f) => Obj::<LcnfLetValue>::fvar(f.fvar_id().to_owned(), Obj::array_of(std::iter::empty())),
        LcnfArgView::Erased | LcnfArgView::Type(_) => Obj::<LcnfLetValue>::erased(),
    }
}

fn expr_get_app_fn_and_args<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    mut e: Ref<'_, Expr>,
) -> R<(Obj<Expr>, SmallVec<[Obj<Expr>; 8]>)> {
    let mut args: SmallVec<[Obj<Expr>; 8]> = SmallVec::new();
    while let ExprView::App(a) = e.view(rt)? {
        args.push(a.arg(rt)?.to_owned());
        e = a.fn_(rt)?;
    }
    args.reverse();
    Ok((e.to_owned(), args))
}

// ---------------------------------------------------------------------------
// Alpha equivalence (`Lean.Compiler.LCNF.Code.alphaEqv`) for `addDefaultAlt`
// ---------------------------------------------------------------------------

struct AlphaEqvCtx {
    map: FVarMap<Obj<FVarId>>,
}

impl AlphaEqvCtx {
    fn new() -> Self {
        Self { map: FVarMap::new() }
    }

    #[inline]
    fn eqv_fvar(&self, a: Ref<'_, FVarId>, b: Ref<'_, FVarId>) -> bool {
        let mapped = self.map.get(b).map_or(b, |v| v.borrow());
        a.same(mapped) || lean_rt::name::eq(a, mapped)
    }

    fn eqv_type<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, e1: Ref<'_, Expr>, e2: Ref<'_, Expr>) -> R<bool> {
        if self.map.is_empty() && e1.same(e2) {
            return Ok(true);
        }
        let v1 = e1.view(rt)?;
        let v2 = e2.view(rt)?;
        match (v1, v2) {
            (ExprView::App(a1), ExprView::App(a2)) => {
                let x1 = a1.arg(rt)?;
                let x2 = a2.arg(rt)?;
                if !self.eqv_type(rt, x1, x2)? {
                    return Ok(false);
                }
                let f1 = a1.fn_(rt)?;
                let f2 = a2.fn_(rt)?;
                self.eqv_type(rt, f1, f2)
            }
            (ExprView::Fvar(f1), ExprView::Fvar(f2)) => {
                let id1 = f1.fvar_id(rt)?;
                let id2 = f2.fvar_id(rt)?;
                Ok(self.eqv_fvar(id1, id2))
            }
            (ExprView::ForallE(f1), ExprView::ForallE(f2)) => {
                let d1 = f1.binder_type(rt)?;
                let d2 = f2.binder_type(rt)?;
                if !self.eqv_type(rt, d1, d2)? {
                    return Ok(false);
                }
                let b1 = f1.body(rt)?;
                let b2 = f2.body(rt)?;
                self.eqv_type(rt, b1, b2)
            }
            _ => terms::expr_eq(rt, e1, e2, true),
        }
    }

    fn eqv_arg<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, a1: Ref<'_, LcnfArg>, a2: Ref<'_, LcnfArg>) -> R<bool> {
        match (a1.view(), a2.view()) {
            (LcnfArgView::Erased, LcnfArgView::Erased) => Ok(true),
            (LcnfArgView::Fvar(f1), LcnfArgView::Fvar(f2)) => Ok(self.eqv_fvar(f1.fvar_id(), f2.fvar_id())),
            (LcnfArgView::Type(t1), LcnfArgView::Type(t2)) => self.eqv_type(rt, t1.expr(), t2.expr()),
            _ => Ok(false),
        }
    }

    fn eqv_args<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        as1: Ref<'_, Array<LcnfArg>>,
        as2: Ref<'_, Array<LcnfArg>>,
    ) -> R<bool> {
        if as1.len() != as2.len() {
            return Ok(false);
        }
        for i in 0..as1.len() {
            if !self.eqv_arg(rt, as1.get(i).unwrap(), as2.get(i).unwrap())? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn eqv_let_value<C: Core>(
        &self,
        rt: &mut Rt<MetaHost<C>>,
        v1: Ref<'_, LcnfLetValue>,
        v2: Ref<'_, LcnfLetValue>,
    ) -> R<bool> {
        match (v1.view(), v2.view()) {
            (LcnfLetValueView::Erased, LcnfLetValueView::Erased) => Ok(true),
            (LcnfLetValueView::Lit(l1), LcnfLetValueView::Lit(l2)) => {
                Ok(match (l1.value().view(), l2.value().view()) {
                    (LcnfLitValueView::Nat(a), LcnfLitValueView::Nat(b)) => a.val().eq(b.val()),
                    (LcnfLitValueView::Str(a), LcnfLitValueView::Str(b)) => a.val().bytes() == b.val().bytes(),
                    (LcnfLitValueView::Uint8(a), LcnfLitValueView::Uint8(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Uint16(a), LcnfLitValueView::Uint16(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Uint32(a), LcnfLitValueView::Uint32(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Uint64(a), LcnfLitValueView::Uint64(b)) => a.val() == b.val(),
                    (LcnfLitValueView::Usize(a), LcnfLitValueView::Usize(b)) => a.val() == b.val(),
                    _ => false,
                })
            }
            (LcnfLetValueView::Proj(p1), LcnfLetValueView::Proj(p2)) => {
                Ok((p1.type_name().same(p2.type_name()) || lean_rt::name::eq(p1.type_name(), p2.type_name()))
                    && p1.idx().eq(p2.idx())
                    && self.eqv_fvar(p1.struct_(), p2.struct_()))
            }
            (LcnfLetValueView::Const(c1), LcnfLetValueView::Const(c2)) => {
                Ok((c1.decl_name().same(c2.decl_name()) || lean_rt::name::eq(c1.decl_name(), c2.decl_name()))
                    && terms::levels_eq(rt, c1.us(), c2.us())?
                    && self.eqv_args(rt, c1.args(), c2.args())?)
            }
            (LcnfLetValueView::Fvar(f1), LcnfLetValueView::Fvar(f2)) => {
                Ok(self.eqv_fvar(f1.fvar_id(), f2.fvar_id()) && self.eqv_args(rt, f1.args(), f2.args())?)
            }
            _ => Ok(false),
        }
    }

    fn with_params<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        ps1: Ref<'_, Array<LcnfParam>>,
        ps2: Ref<'_, Array<LcnfParam>>,
        f: impl FnOnce(&mut Self, &mut Rt<MetaHost<C>>) -> R<bool>,
    ) -> R<bool> {
        if ps1.len() != ps2.len() {
            return Ok(false);
        }
        let mut saved: SmallVec<[(Obj<FVarId>, Option<Obj<FVarId>>); 8]> = SmallVec::with_capacity(ps1.len());
        for i in 0..ps1.len() {
            let p1 = ps1.get(i).unwrap();
            let p2 = ps2.get(i).unwrap();
            if !self.eqv_type(rt, p1.type_(), p2.type_())? {
                for (k, prev) in saved.into_iter().rev() {
                    if let Some(v) = prev {
                        self.map.insert(k, v);
                    } else {
                        self.map.remove(k.borrow());
                    }
                }
                return Ok(false);
            }
            let k = p2.fvar_id().to_owned();
            let prev = self.map.insert(k.clone(), p1.fvar_id().to_owned());
            saved.push((k, prev));
        }
        let ok = f(self, rt)?;
        for (k, prev) in saved.into_iter().rev() {
            if let Some(v) = prev {
                self.map.insert(k, v);
            } else {
                self.map.remove(k.borrow());
            }
        }
        Ok(ok)
    }

    fn eqv_alts<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alts1: Ref<'_, Array<LcnfAlt>>,
        alts2: Ref<'_, Array<LcnfAlt>>,
    ) -> R<bool> {
        if alts1.len() != alts2.len() {
            return Ok(false);
        }
        let mut a1: SmallVec<[Ref<'_, LcnfAlt>; 8]> = alts1.iter().collect();
        let mut a2: SmallVec<[Ref<'_, LcnfAlt>; 8]> = alts2.iter().collect();
        let cmp = |x: &Ref<'_, LcnfAlt>, y: &Ref<'_, LcnfAlt>| -> std::cmp::Ordering {
            match (x.view(), y.view()) {
                (LcnfAltView::Alt(_), LcnfAltView::Default(_)) => std::cmp::Ordering::Less,
                (LcnfAltView::Default(_), LcnfAltView::Alt(_)) => std::cmp::Ordering::Greater,
                (LcnfAltView::Alt(u), LcnfAltView::Alt(v)) => name_cmp(u.ctor_name(), v.ctor_name()),
                _ => std::cmp::Ordering::Equal,
            }
        };
        a1.sort_by(cmp);
        a2.sort_by(cmp);
        for (x, y) in a1.into_iter().zip(a2.into_iter()) {
            match (x.view(), y.view()) {
                (LcnfAltView::Default(u), LcnfAltView::Default(v)) => {
                    if !self.eqv_code(rt, u.code(), v.code())? {
                        return Ok(false);
                    }
                }
                (LcnfAltView::Alt(u), LcnfAltView::Alt(v)) => {
                    if !(u.ctor_name().same(v.ctor_name()) || lean_rt::name::eq(u.ctor_name(), v.ctor_name())) {
                        return Ok(false);
                    }
                    if !self.with_params(rt, u.params(), v.params(), |s, rt| s.eqv_code(rt, u.code(), v.code()))? {
                        return Ok(false);
                    }
                }
                _ => return Ok(false),
            }
        }
        Ok(true)
    }

    fn eqv_code<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        c1: Ref<'_, LcnfCode>,
        c2: Ref<'_, LcnfCode>,
    ) -> R<bool> {
        match (c1.view(), c2.view()) {
            (LcnfCodeView::Let(a), LcnfCodeView::Let(b)) => {
                let d1 = a.decl();
                let d2 = b.decl();
                if !self.eqv_type(rt, d1.type_(), d2.type_())?
                    || !self.eqv_let_value(rt, d1.value(), d2.value())?
                {
                    return Ok(false);
                }
                let k = d2.fvar_id().to_owned();
                let prev = self.map.insert(k.clone(), d1.fvar_id().to_owned());
                let ok = self.eqv_code(rt, a.k(), b.k())?;
                if let Some(v) = prev {
                    self.map.insert(k, v);
                } else {
                    self.map.remove(k.borrow());
                }
                Ok(ok)
            }
            (LcnfCodeView::Fun(a), LcnfCodeView::Fun(b)) => {
                let d1 = a.decl();
                let d2 = b.decl();
                if !self.eqv_type(rt, d1.type_(), d2.type_())? {
                    return Ok(false);
                }
                if !self.with_params(rt, d1.params(), d2.params(), |s, rt| s.eqv_code(rt, d1.value(), d2.value()))? {
                    return Ok(false);
                }
                let k = d2.fvar_id().to_owned();
                let prev = self.map.insert(k.clone(), d1.fvar_id().to_owned());
                let ok = self.eqv_code(rt, a.k(), b.k())?;
                if let Some(v) = prev {
                    self.map.insert(k, v);
                } else {
                    self.map.remove(k.borrow());
                }
                Ok(ok)
            }
            (LcnfCodeView::Jp(a), LcnfCodeView::Jp(b)) => {
                let d1 = a.decl();
                let d2 = b.decl();
                if !self.eqv_type(rt, d1.type_(), d2.type_())? {
                    return Ok(false);
                }
                if !self.with_params(rt, d1.params(), d2.params(), |s, rt| s.eqv_code(rt, d1.value(), d2.value()))? {
                    return Ok(false);
                }
                let k = d2.fvar_id().to_owned();
                let prev = self.map.insert(k.clone(), d1.fvar_id().to_owned());
                let ok = self.eqv_code(rt, a.k(), b.k())?;
                if let Some(v) = prev {
                    self.map.insert(k, v);
                } else {
                    self.map.remove(k.borrow());
                }
                Ok(ok)
            }
            (LcnfCodeView::Cases(a), LcnfCodeView::Cases(b)) => {
                let cs1 = a.cases();
                let cs2 = b.cases();
                if !(cs1.type_name().same(cs2.type_name()) || lean_rt::name::eq(cs1.type_name(), cs2.type_name()))
                    || !self.eqv_fvar(cs1.discr(), cs2.discr())
                    || !self.eqv_type(rt, cs1.result_type(), cs2.result_type())?
                {
                    return Ok(false);
                }
                self.eqv_alts(rt, cs1.alts(), cs2.alts())
            }
            (LcnfCodeView::Jmp(a), LcnfCodeView::Jmp(b)) => {
                Ok(self.eqv_fvar(a.fvar_id(), b.fvar_id()) && self.eqv_args(rt, a.args(), b.args())?)
            }
            (LcnfCodeView::Return(a), LcnfCodeView::Return(b)) => Ok(self.eqv_fvar(a.fvar_id(), b.fvar_id())),
            (LcnfCodeView::Unreach(a), LcnfCodeView::Unreach(b)) => self.eqv_type(rt, a.type_(), b.type_()),
            _ => Ok(false),
        }
    }
}

fn name_cmp(a: Ref<'_, Name>, b: Ref<'_, Name>) -> std::cmp::Ordering {
    if a.same(b) {
        return std::cmp::Ordering::Equal;
    }
    match (a.view(), b.view()) {
        (NameView::Anonymous, NameView::Anonymous) => std::cmp::Ordering::Equal,
        (NameView::Anonymous, _) => std::cmp::Ordering::Less,
        (_, NameView::Anonymous) => std::cmp::Ordering::Greater,
        (NameView::Num(x), NameView::Num(y)) => {
            name_cmp(x.pre(), y.pre()).then_with(|| nat_cmp(x.i(), y.i()))
        }
        (NameView::Num(_), NameView::Str(_)) => std::cmp::Ordering::Less,
        (NameView::Str(_), NameView::Num(_)) => std::cmp::Ordering::Greater,
        (NameView::Str(x), NameView::Str(y)) => {
            name_cmp(x.pre(), y.pre()).then_with(|| x.str().bytes().cmp(y.str().bytes()))
        }
    }
}

fn nat_cmp(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> std::cmp::Ordering {
    if a.eq(b) {
        std::cmp::Ordering::Equal
    } else if a.lt(b) {
        std::cmp::Ordering::Less
    } else {
        std::cmp::Ordering::Greater
    }
}

fn code_alpha_eqv<C: Core>(rt: &mut Rt<MetaHost<C>>, c1: Ref<'_, LcnfCode>, c2: Ref<'_, LcnfCode>) -> R<bool> {
    if c1.same(c2) {
        return Ok(true);
    }
    let mut ctx = AlphaEqvCtx::new();
    ctx.eqv_code(rt, c1, c2)
}

// ---------------------------------------------------------------------------
// Core Simp engine
// ---------------------------------------------------------------------------

#[derive(Clone, Copy, PartialEq, Eq)]
enum FunDeclInfo {
    Once,
    Many,
    MustInline,
}

#[derive(Clone)]
enum RustCtorInfo {
    Ctor {
        val: Obj<ConstructorVal>,
        num_params: usize,
        args: Obj<Array<LcnfArg>>,
    },
    NatVal(Obj<Nat>),
}

impl RustCtorInfo {
    fn ctor_name(&self) -> Obj<Name> {
        match self {
            RustCtorInfo::Ctor { val, .. } => val.borrow().to_constant_val().name().to_owned(),
            RustCtorInfo::NatVal(n) => {
                if n.borrow().to_machine::<u64>() == Some(0) {
                    Obj::<Name>::str(Obj::<Name>::of_str("Nat"), Obj::string_of("zero"))
                } else {
                    Obj::<Name>::str(Obj::<Name>::of_str("Nat"), Obj::string_of("succ"))
                }
            }
        }
    }
}

struct InlineCandidate {
    params: Obj<Array<LcnfParam>>,
    value: Obj<LcnfCode>,
    f_type: Obj<Expr>,
    args: Obj<Array<LcnfArg>>,
    recursive: bool,
}



enum SimpErr {
    Trap(lean_rt::interp::Trap),
    LeanErr(Obj<Any>),
    BailToLean,
}

impl From<lean_rt::interp::Trap> for SimpErr {
    fn from(t: lean_rt::interp::Trap) -> Self {
        SimpErr::Trap(t)
    }
}

type SimpR<T> = Result<T, SimpErr>;

fn unwrap_est<T>(res: Obj<EstOut<Any, Any, T>>) -> SimpR<Obj<T>> {
    match res.borrow().view() {
        EstOutView::Ok(ok) => Ok(ok.field0().to_owned()),
        EstOutView::Error(e) => Err(SimpErr::LeanErr(e.field0().to_owned())),
    }
}

struct SimpRunner<'a> {
    c_ctx: Ref<'a, LcnfCompilerContext>,
    c_st: Ref<'a, StRef<CompilerMState>>,
    core_ctx: Ref<'a, CoreContext>,
    core_st: Ref<'a, StRef<CoreState>>,
    env: Obj<Any>,
    folders: Obj<SMap<Name, Any>>,
    phase: u8,
    small_threshold: u64,
    max_rec_inline_if_reduce: u64,
    max_rec_depth: u64,
    rec_depth: u64,
    eta_poly: bool,
    inline_partial: bool,
    inline_defs: bool,
    implemented_by: bool,
    overlay: SimpOverlay,
    subst: FVarMap<Obj<LcnfArg>>,
    used: FVarSet,
    binder_renaming: FVarMap<Obj<Name>>,
    fun_decl_info: FVarMap<FunDeclInfo>,
    discr_ctor: FVarMap<RustCtorInfo>,
    ctor_discr: Vec<(Obj<Expr>, Obj<FVarId>)>,
    inline_stack_occs: FVarMap<u64>,
    intr_sub: FVarMap<Obj<LcnfArg>>,
    expr_memo: FxHashMap<ObjId, Obj<Expr>>,
    visited_exprs: FxHashSet<ObjId>,
    simplified: bool,
    has_jp: bool,
}

impl<'a> SimpRunner<'a> {
    fn reset_iteration(&mut self) {
        self.subst.clear();
        self.used.clear();
        self.binder_renaming.clear();
        self.fun_decl_info.clear();
        self.discr_ctor.clear();
        self.ctor_discr.clear();
        self.inline_stack_occs.clear();
        self.simplified = false;
        self.has_jp = false;
    }

    #[inline]
    fn mark_simplified(&mut self) {
        self.simplified = true;
    }

    fn flush_and_reload<C: Core, T>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        f: impl FnOnce(
            &mut Rt<MetaHost<C>>,
            Ref<'a, LcnfCompilerContext>,
            Ref<'a, StRef<CompilerMState>>,
            Ref<'a, CoreContext>,
            Ref<'a, StRef<CoreState>>,
        ) -> SimpR<T>,
    ) -> SimpR<T> {
        self.overlay.flush(rt, self.c_st, self.core_st)?;
        let out = f(rt, self.c_ctx, self.c_st, self.core_ctx, self.core_st)?;
        if !self.overlay.reload(rt, self.c_st, self.core_st) {
            return Err(SimpErr::BailToLean);
        }
        Ok(out)
    }

    // ---- FunDeclInfoMap.update ----

    fn add_fun_occ(&mut self, fv: Ref<'_, FVarId>) {
        match self.fun_decl_info.get_mut(fv) {
            Some(info @ FunDeclInfo::Once) => *info = FunDeclInfo::Many,
            Some(_) => {}
            None => {
                self.fun_decl_info.insert(fv.to_owned(), FunDeclInfo::Once);
            }
        }
    }

    fn add_fun_ho_occ(&mut self, fv: Ref<'_, FVarId>) {
        match self.fun_decl_info.get_mut(fv) {
            Some(info @ FunDeclInfo::Once) => *info = FunDeclInfo::Many,
            Some(_) => {}
            None => {
                self.fun_decl_info.insert(fv.to_owned(), FunDeclInfo::Many);
            }
        }
    }

    fn add_arg_occ(&mut self, arg: Ref<'_, LcnfArg>) {
        if let LcnfArgView::Fvar(f) = arg.view() {
            if let Some(fd) = self.overlay.find_fun_decl_prime(f.fvar_id()) {
                self.add_fun_ho_occ(fd.borrow().fvar_id());
            }
        }
    }

    fn update_fun_decl_info(&mut self, root: Ref<'_, LcnfCode>, must_inline: bool) {
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = root;
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    match c.decl().value().view() {
                        LcnfLetValueView::Const(x) => {
                            for a in x.args().iter() {
                                self.add_arg_occ(a);
                            }
                        }
                        LcnfLetValueView::Fvar(x) => {
                            if let Some(fd) = self.overlay.find_fun_decl_prime(x.fvar_id()) {
                                self.add_fun_occ(fd.borrow().fvar_id());
                                for a in x.args().iter() {
                                    self.add_arg_occ(a);
                                }
                            }
                        }
                        _ => {}
                    }
                    cur = c.k();
                    continue;
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    if must_inline {
                        self.fun_decl_info.insert(fd.fvar_id().to_owned(), FunDeclInfo::MustInline);
                    }
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Jp(c) => {
                    let fd = c.decl();
                    if must_inline {
                        self.fun_decl_info.insert(fd.fvar_id().to_owned(), FunDeclInfo::MustInline);
                    }
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Cases(c) => {
                    let alts = c.cases().alts();
                    for i in (0..alts.len()).rev() {
                        let k = match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => a.code(),
                            LcnfAltView::Default(a) => a.code(),
                            LcnfAltView::CtorAlt(a) => a.code(),
                        };
                        stack.push(k);
                    }
                }
                LcnfCodeView::Jmp(j) => {
                    self.add_fun_occ(j.fvar_id());
                    for a in j.args().iter() {
                        self.add_arg_occ(a);
                    }
                }
                LcnfCodeView::Return(r) => {
                    if let Some(fd) = self.overlay.find_fun_decl_prime(r.fvar_id()) {
                        self.add_fun_ho_occ(fd.borrow().fvar_id());
                    }
                }
                _ => {}
            }
            let Some(next) = stack.pop() else { break };
            cur = next;
        }
    }

    #[inline]
    fn is_once_or_must_inline(&self, fv: Ref<'_, FVarId>) -> bool {
        matches!(
            self.fun_decl_info.get(fv),
            Some(FunDeclInfo::Once | FunDeclInfo::MustInline)
        )
    }

    #[inline]
    fn should_inline_local(&self, fd: Ref<'_, LcnfFunDecl>) -> bool {
        self.is_once_or_must_inline(fd.fvar_id()) || code_size_le(fd.value(), self.small_threshold)
    }

    // ---- UsedLocalDecls ----

    fn mark_used_type<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<()> {
        if !has_fvar(rt, e)? {
            return Ok(());
        }
        self.visited_exprs.clear();
        let mut stack: SmallVec<[Ref<'_, Expr>; 16]> = SmallVec::new();
        let mut cur = e;
        loop {
            if has_fvar(rt, cur)? && self.visited_exprs.insert(cur.id()) {
                match cur.view(rt)? {
                    ExprView::Fvar(f) => {
                        self.used.insert(f.fvar_id(rt)?);
                    }
                    ExprView::App(a) => {
                        stack.push(a.arg(rt)?);
                        cur = a.fn_(rt)?;
                        continue;
                    }
                    ExprView::ForallE(f) => {
                        stack.push(f.body(rt)?);
                        cur = f.binder_type(rt)?;
                        continue;
                    }
                    ExprView::Lam(l) => {
                        stack.push(l.body(rt)?);
                        cur = l.binder_type(rt)?;
                        continue;
                    }
                    ExprView::Mdata(m) => {
                        cur = m.expr(rt)?;
                        continue;
                    }
                    _ => {}
                }
            }
            let Some(next) = stack.pop() else { return Ok(()) };
            cur = next;
        }
    }

    fn mark_used_arg<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<()> {
        match arg.view() {
            LcnfArgView::Fvar(f) => {
                self.used.insert(f.fvar_id());
                Ok(())
            }
            LcnfArgView::Type(t) => self.mark_used_type(rt, t.expr()),
            LcnfArgView::Erased => Ok(()),
        }
    }

    fn mark_used_let_value<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> R<()> {
        match v.view() {
            LcnfLetValueView::Fvar(f) => {
                self.used.insert(f.fvar_id());
                for a in f.args().iter() {
                    self.mark_used_arg(rt, a)?;
                }
            }
            LcnfLetValueView::Const(c) => {
                for a in c.args().iter() {
                    self.mark_used_arg(rt, a)?;
                }
            }
            LcnfLetValueView::Proj(p) => {
                self.used.insert(p.struct_());
            }
            LcnfLetValueView::Lit(_) | LcnfLetValueView::Erased => {}
            _ => {}
        }
        Ok(())
    }

    fn mark_used_let_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfLetDecl>) -> R<()> {
        self.mark_used_type(rt, d.type_())?;
        self.mark_used_let_value(rt, d.value())
    }

    fn mark_used_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfFunDecl>) -> R<()> {
        self.mark_used_type(rt, d.type_())?;
        for p in d.params().iter() {
            self.mark_used_type(rt, p.type_())?;
        }
        self.mark_used_code(rt, d.value())
    }

    fn mark_used_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, LcnfCode>) -> R<()> {
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = root;
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    self.mark_used_let_decl(rt, c.decl())?;
                    cur = c.k();
                    continue;
                }
                LcnfCodeView::Fun(c) => {
                    let fd = c.decl();
                    self.mark_used_type(rt, fd.type_())?;
                    for p in fd.params().iter() {
                        self.mark_used_type(rt, p.type_())?;
                    }
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Jp(c) => {
                    let fd = c.decl();
                    self.mark_used_type(rt, fd.type_())?;
                    for p in fd.params().iter() {
                        self.mark_used_type(rt, p.type_())?;
                    }
                    stack.push(c.k());
                    cur = fd.value();
                    continue;
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    self.mark_used_type(rt, cs.result_type())?;
                    self.used.insert(cs.discr());
                    let alts = cs.alts();
                    for i in (0..alts.len()).rev() {
                        match alts.get(i).unwrap().view() {
                            LcnfAltView::Alt(a) => {
                                for p in a.params().iter() {
                                    self.mark_used_type(rt, p.type_())?;
                                }
                                stack.push(a.code());
                            }
                            LcnfAltView::Default(a) => stack.push(a.code()),
                            LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                        }
                    }
                }
                LcnfCodeView::Jmp(j) => {
                    self.used.insert(j.fvar_id());
                    for a in j.args().iter() {
                        self.mark_used_arg(rt, a)?;
                    }
                }
                LcnfCodeView::Return(r) => {
                    self.used.insert(r.fvar_id());
                }
                LcnfCodeView::Unreach(u) => {
                    self.mark_used_type(rt, u.type_())?;
                }
                _ => {}
            }
            let Some(next) = stack.pop() else { return Ok(()) };
            cur = next;
        }
    }

    fn collect_fvars_type<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        out: &mut FVarSet,
        e: Ref<'_, Expr>,
    ) -> R<()> {
        if !has_fvar(rt, e)? {
            return Ok(());
        }
        self.visited_exprs.clear();
        let mut stack: SmallVec<[Ref<'_, Expr>; 16]> = SmallVec::new();
        let mut cur = e;
        loop {
            if has_fvar(rt, cur)? && self.visited_exprs.insert(cur.id()) {
                match cur.view(rt)? {
                    ExprView::Fvar(f) => {
                        out.insert(f.fvar_id(rt)?);
                    }
                    ExprView::App(a) => {
                        stack.push(a.arg(rt)?);
                        cur = a.fn_(rt)?;
                        continue;
                    }
                    ExprView::ForallE(f) => {
                        stack.push(f.body(rt)?);
                        cur = f.binder_type(rt)?;
                        continue;
                    }
                    ExprView::Lam(l) => {
                        stack.push(l.body(rt)?);
                        cur = l.binder_type(rt)?;
                        continue;
                    }
                    ExprView::Mdata(m) => {
                        cur = m.expr(rt)?;
                        continue;
                    }
                    _ => {}
                }
            }
            let Some(next) = stack.pop() else { return Ok(()) };
            cur = next;
        }
    }

    fn collect_fvars_arg<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        out: &mut FVarSet,
        arg: Ref<'_, LcnfArg>,
    ) -> R<()> {
        match arg.view() {
            LcnfArgView::Fvar(f) => {
                out.insert(f.fvar_id());
                Ok(())
            }
            LcnfArgView::Type(t) => self.collect_fvars_type(rt, out, t.expr()),
            LcnfArgView::Erased => Ok(()),
        }
    }

    fn collect_fvars_let_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        out: &mut FVarSet,
        d: Ref<'_, LcnfLetDecl>,
    ) -> R<()> {
        self.collect_fvars_type(rt, out, d.type_())?;
        match d.value().view() {
            LcnfLetValueView::Fvar(f) => {
                out.insert(f.fvar_id());
                for a in f.args().iter() {
                    self.collect_fvars_arg(rt, out, a)?;
                }
            }
            LcnfLetValueView::Const(c) => {
                for a in c.args().iter() {
                    self.collect_fvars_arg(rt, out, a)?;
                }
            }
            LcnfLetValueView::Proj(p) => {
                out.insert(p.struct_());
            }
            _ => {}
        }
        Ok(())
    }

    fn collect_fvars_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        out: &mut FVarSet,
        fd: Ref<'_, LcnfFunDecl>,
    ) -> R<()> {
        self.collect_fvars_type(rt, out, fd.type_())?;
        for p in fd.params().iter() {
            self.collect_fvars_type(rt, out, p.type_())?;
        }
        let mut stack: SmallVec<[Ref<'_, LcnfCode>; 16]> = SmallVec::new();
        let mut cur = fd.value();
        loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    self.collect_fvars_let_decl(rt, out, c.decl())?;
                    cur = c.k();
                    continue;
                }
                LcnfCodeView::Fun(c) => {
                    let sub_fd = c.decl();
                    self.collect_fvars_type(rt, out, sub_fd.type_())?;
                    for p in sub_fd.params().iter() {
                        self.collect_fvars_type(rt, out, p.type_())?;
                    }
                    stack.push(c.k());
                    cur = sub_fd.value();
                    continue;
                }
                LcnfCodeView::Jp(c) => {
                    let sub_fd = c.decl();
                    self.collect_fvars_type(rt, out, sub_fd.type_())?;
                    for p in sub_fd.params().iter() {
                        self.collect_fvars_type(rt, out, p.type_())?;
                    }
                    stack.push(c.k());
                    cur = sub_fd.value();
                    continue;
                }
                LcnfCodeView::Return(r) => {
                    out.insert(r.fvar_id());
                }
                LcnfCodeView::Unreach(u) => {
                    self.collect_fvars_type(rt, out, u.type_())?;
                }
                LcnfCodeView::Jmp(j) => {
                    out.insert(j.fvar_id());
                    for a in j.args().iter() {
                        self.collect_fvars_arg(rt, out, a)?;
                    }
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    self.collect_fvars_type(rt, out, cs.result_type())?;
                    out.insert(cs.discr());
                    for alt in cs.alts().iter() {
                        match alt.view() {
                            LcnfAltView::Alt(a) => {
                                for p in a.params().iter() {
                                    self.collect_fvars_type(rt, out, p.type_())?;
                                }
                                stack.push(a.code());
                            }
                            LcnfAltView::Default(a) => stack.push(a.code()),
                            LcnfAltView::CtorAlt(a) => stack.push(a.code()),
                        }
                    }
                }
                _ => {}
            }
            let Some(next) = stack.pop() else { return Ok(()) };
            cur = next;
        }
    }

    fn attach_code_decls<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decls: &[Obj<LcnfCodeDecl>],
        mut code: Obj<LcnfCode>,
    ) -> R<Obj<LcnfCode>> {
        for decl in decls.iter().rev() {
            match decl.borrow().view() {
                LcnfCodeDeclView::Let(d) => {
                    let ld = d.decl();
                    if self.used.contains(ld.fvar_id()) {
                        self.mark_used_let_decl(rt, ld)?;
                        code = Obj::<LcnfCode>::let_(ld.to_owned(), code);
                    } else {
                        self.overlay.erase_let_id(ld.fvar_id());
                    }
                }
                LcnfCodeDeclView::Fun(d) => {
                    let fd = d.decl();
                    if self.used.contains(fd.fvar_id()) {
                        self.mark_used_fun_decl(rt, fd)?;
                        code = Obj::<LcnfCode>::fun(fd.to_owned(), code);
                    } else {
                        self.overlay.erase_fun_decl(fd, true);
                    }
                }
                LcnfCodeDeclView::Jp(d) => {
                    let fd = d.decl();
                    if self.used.contains(fd.fvar_id()) {
                        self.mark_used_fun_decl(rt, fd)?;
                        self.has_jp = true;
                        code = Obj::<LcnfCode>::jp(fd.to_owned(), code);
                    } else {
                        self.overlay.erase_fun_decl(fd, true);
                    }
                }
                _ => {}
            }
        }
        Ok(code)
    }

    // ---- Subst & Normalization (translator = false) ----

    fn add_fvar_subst(&mut self, fv: Ref<'_, FVarId>, fv_new: Ref<'_, FVarId>) {
        self.subst.insert(fv.to_owned(), Obj::<LcnfArg>::fvar(fv_new.to_owned()));
        if let Some(bn) = self.overlay.get_binder_name(fv)
            && !name_is_internal(bn.borrow())
        {
            if let Some(bn2) = self.overlay.get_binder_name(fv_new)
                && name_is_internal(bn2.borrow())
            {
                self.binder_renaming.insert(fv_new.to_owned(), bn);
            }
        }
    }

    fn norm_fvar<'b>(&'b self, mut fv: Ref<'b, FVarId>) -> Option<Ref<'b, FVarId>> {
        if self.subst.is_empty() {
            return Some(fv);
        }
        loop {
            match self.subst.get(fv) {
                None => return Some(fv),
                Some(arg) => match arg.borrow().view() {
                    LcnfArgView::Fvar(f) => {
                        let next = f.fvar_id();
                        if next.same(fv) {
                            return Some(fv);
                        }
                        fv = next;
                    }
                    LcnfArgView::Erased | LcnfArgView::Type(_) => return None,
                },
            }
        }
    }

    fn norm_expr_go_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        if let ExprView::App(a) = e.view(rt)? {
            let f = a.fn_(rt)?;
            let arg = a.arg(rt)?;
            let nf = self.norm_expr_go_app(rt, memo, f)?;
            let na = self.norm_expr_go(rt, memo, arg)?;
            if nf.borrow().same(f) && na.borrow().same(arg) {
                return Ok(e.to_owned());
            }
            return terms::mk_app(rt, nf, na);
        }
        self.norm_expr_go(rt, memo, e)
    }

    fn norm_expr_go<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let key = e.id();
        if let Some(cached) = memo.get(&key) {
            return Ok(cached.clone());
        }
        let res = match e.view(rt)? {
            ExprView::Fvar(x) => {
                let fv = x.fvar_id(rt)?;
                match self.subst.get(fv).cloned() {
                    None => Ok(e.to_owned()),
                    Some(arg) => match arg.borrow().view() {
                        LcnfArgView::Fvar(f2) => {
                            let fv2 = f2.fvar_id();
                            if fv2.same(fv) {
                                return Ok(e.to_owned());
                            }
                            let e2 = terms::mk_fvar(fv2.to_owned());
                            return self.norm_expr_go(rt, memo, e2.borrow());
                        }
                        LcnfArgView::Type(t) => return self.norm_expr_go(rt, memo, t.expr()),
                        LcnfArgView::Erased => return self.overlay.erased_expr(rt),
                    },
                }
            }
            ExprView::App(a) => {
                let f = a.fn_(rt)?;
                let arg = a.arg(rt)?;
                let nf = self.norm_expr_go_app(rt, memo, f)?;
                let na = self.norm_expr_go(rt, memo, arg)?;
                let updated = if nf.borrow().same(f) && na.borrow().same(arg) {
                    e.to_owned()
                } else {
                    terms::mk_app(rt, nf, na)?
                };
                terms::head_beta(rt, updated)
            }
            ExprView::Mdata(m) => {
                let inner = m.expr(rt)?;
                let ni = self.norm_expr_go(rt, memo, inner)?;
                if ni.borrow().same(inner) {
                    Ok(e.to_owned())
                } else {
                    { let data = m.data(rt)?.to_owned(); terms::mk_mdata(rt, data, ni) }
                }
            }
            ExprView::Proj(p) => {
                let s = p.struct_(rt)?;
                let ns = self.norm_expr_go(rt, memo, s)?;
                if ns.borrow().same(s) {
                    Ok(e.to_owned())
                } else {
                    { let tn = p.type_name(rt)?.to_owned(); let idx = p.idx(rt)?.to_owned(); terms::mk_proj(rt, tn, idx, ns) }
                }
            }
            ExprView::ForallE(f) => {
                let d = f.binder_type(rt)?;
                let b = f.body(rt)?;
                let nd = self.norm_expr_go(rt, memo, d)?;
                let nb = self.norm_expr_go(rt, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = f.binder_name(rt)?.to_owned(); let bi = f.binder_info(rt)?; terms::mk_binding(rt, FORALL, bn, nd, nb, bi) }
                }
            }
            ExprView::Lam(l) => {
                let d = l.binder_type(rt)?;
                let b = l.body(rt)?;
                let nd = self.norm_expr_go(rt, memo, d)?;
                let nb = self.norm_expr_go(rt, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = l.binder_name(rt)?.to_owned(); let bi = l.binder_info(rt)?; terms::mk_binding(rt, LAM, bn, nd, nb, bi) }
                }
            }
            _ => Ok(e.to_owned()),
        }?;
        memo.insert(key, res.clone());
        Ok(res)
    }

    #[inline]
    fn norm_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Obj<Expr>> {
        if self.subst.is_empty() || !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let mut memo = std::mem::take(&mut self.expr_memo);
        memo.clear();
        let res = self.norm_expr_go(rt, &mut memo, e);
        self.expr_memo = memo;
        res
    }

    fn norm_arg<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<Obj<LcnfArg>> {
        if self.subst.is_empty() {
            return Ok(arg.to_owned());
        }
        match arg.view() {
            LcnfArgView::Erased => Ok(arg.to_owned()),
            LcnfArgView::Fvar(_) => {
                let mut cur = arg.to_owned();
                loop {
                    let next = match cur.borrow().view() {
                        LcnfArgView::Fvar(ff) => self.subst.get(ff.fvar_id()).cloned(),
                        _ => return Ok(cur),
                    };
                    match next {
                        None => return Ok(cur),
                        Some(n) => {
                            if n.borrow().same(cur.borrow()) {
                                return Ok(cur);
                            }
                            cur = n;
                        }
                    }
                }
            }
            LcnfArgView::Type(t) => {
                let ne = self.norm_expr(rt, t.expr())?;
                if ne.borrow().same(t.expr()) {
                    Ok(arg.to_owned())
                } else {
                    Ok(Obj::<LcnfArg>::type_(ne))
                }
            }
        }
    }

    fn norm_args<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, args: Ref<'_, Array<LcnfArg>>) -> R<Obj<Array<LcnfArg>>> {
        if self.subst.is_empty() || args.len() == 0 {
            return Ok(args.to_owned());
        }
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        let mut changed = false;
        for a in args.iter() {
            let na = self.norm_arg(rt, a)?;
            if !na.borrow().same(a) {
                changed = true;
            }
            out.push(na);
        }
        if !changed {
            Ok(args.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn norm_let_value<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> R<Obj<LcnfLetValue>> {
        if self.subst.is_empty() {
            return Ok(v.to_owned());
        }
        match v.view() {
            LcnfLetValueView::Erased | LcnfLetValueView::Lit(_) => Ok(v.to_owned()),
            LcnfLetValueView::Proj(p) => match self.norm_fvar(p.struct_()) {
                Some(fv2) if fv2.same(p.struct_()) => Ok(v.to_owned()),
                Some(fv2) => Ok(Obj::<LcnfLetValue>::proj(
                    p.type_name().to_owned(),
                    p.idx().to_owned(),
                    fv2.to_owned(),
                )),
                None => Ok(Obj::<LcnfLetValue>::erased()),
            },
            LcnfLetValueView::Const(c) => {
                let nargs = self.norm_args(rt, c.args())?;
                if nargs.borrow().same(c.args()) {
                    Ok(v.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::const_(c.decl_name().to_owned(), c.us().to_owned(), nargs))
                }
            }
            LcnfLetValueView::Fvar(f) => match self.norm_fvar(f.fvar_id()) {
                None => Ok(Obj::<LcnfLetValue>::erased()),
                Some(fv2) => {
                    let fv2_owned = fv2.to_owned();
                    let nargs = self.norm_args(rt, f.args())?;
                    if fv2_owned.borrow().same(f.fvar_id()) && nargs.borrow().same(f.args()) {
                        Ok(v.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::fvar(fv2_owned, nargs))
                    }
                }
            },
            _ => Ok(v.to_owned()),
        }
    }

    fn update_param(&mut self, p: Ref<'_, LcnfParam>, new_ty: Obj<Expr>) -> Obj<LcnfParam> {
        if new_ty.borrow().same(p.type_()) {
            return p.to_owned();
        }
        let np = Obj::<LcnfParam>::new(
            p.fvar_id().to_owned(),
            p.binder_name().to_owned(),
            new_ty,
            p.borrow(),
        );
        self.overlay.add_param_update(np.clone());
        np
    }

    fn norm_params<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ps: Ref<'_, Array<LcnfParam>>) -> R<Obj<Array<LcnfParam>>> {
        if self.subst.is_empty() || ps.len() == 0 {
            return Ok(ps.to_owned());
        }
        let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(ps.len());
        let mut changed = false;
        for p in ps.iter() {
            let nty = self.norm_expr(rt, p.type_())?;
            let np = self.update_param(p, nty);
            if !np.borrow().same(p) {
                changed = true;
            }
            out.push(np);
        }
        if !changed {
            Ok(ps.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn update_let_decl(
        &mut self,
        d: Ref<'_, LcnfLetDecl>,
        new_ty: Obj<Expr>,
        new_val: Obj<LcnfLetValue>,
    ) -> Obj<LcnfLetDecl> {
        if new_ty.borrow().same(d.type_()) && new_val.borrow().same(d.value()) {
            return d.to_owned();
        }
        let nd = Obj::<LcnfLetDecl>::new(d.fvar_id().to_owned(), d.binder_name().to_owned(), new_ty, new_val);
        self.overlay.add_let_update(nd.clone());
        nd
    }

    fn norm_let_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfLetDecl>) -> R<Obj<LcnfLetDecl>> {
        if self.subst.is_empty() {
            return Ok(d.to_owned());
        }
        let nty = self.norm_expr(rt, d.type_())?;
        let nval = self.norm_let_value(rt, d.value())?;
        Ok(self.update_let_decl(d, nty, nval))
    }

    fn update_fun_decl(
        &mut self,
        d: Ref<'_, LcnfFunDecl>,
        new_ty: Obj<Expr>,
        new_params: Obj<Array<LcnfParam>>,
        new_val: Obj<LcnfCode>,
    ) -> Obj<LcnfFunDecl> {
        if new_ty.borrow().same(d.type_())
            && new_params.borrow().same(d.params())
            && new_val.borrow().same(d.value())
        {
            return d.to_owned();
        }
        let nd = Obj::<LcnfFunDecl>::new(
            d.fvar_id().to_owned(),
            d.binder_name().to_owned(),
            new_params,
            new_ty,
            new_val,
        );
        self.overlay.add_fun_update(nd.clone());
        nd
    }

    fn norm_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfFunDecl>) -> R<Obj<LcnfFunDecl>> {
        if self.subst.is_empty() {
            return Ok(d.to_owned());
        }
        let nty = self.norm_expr(rt, d.type_())?;
        let nps = self.norm_params(rt, d.params())?;
        let nval = self.norm_code(rt, d.value())?;
        Ok(self.update_fun_decl(d, nty, nps, nval))
    }

    fn norm_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, LcnfCode>) -> R<Obj<LcnfCode>> {
        if self.subst.is_empty() {
            return Ok(root.to_owned());
        }
        enum Frame<'b> {
            Let(Ref<'b, LcnfCode>, Obj<LcnfLetDecl>),
            Fun(Ref<'b, LcnfCode>, Obj<LcnfFunDecl>),
            Jp(Ref<'b, LcnfCode>, Obj<LcnfFunDecl>),
        }
        let mut stack: SmallVec<[Frame<'_>; 16]> = SmallVec::new();
        let mut cur = root;
        let mut tail = loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let nd = self.norm_let_decl(rt, c.decl())?;
                    stack.push(Frame::Let(cur, nd));
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    let nd = self.norm_fun_decl(rt, c.decl())?;
                    stack.push(Frame::Fun(cur, nd));
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let nd = self.norm_fun_decl(rt, c.decl())?;
                    stack.push(Frame::Jp(cur, nd));
                    cur = c.k();
                }
                LcnfCodeView::Return(r) => match self.norm_fvar(r.fvar_id()) {
                    Some(fv2) if fv2.same(r.fvar_id()) => break cur.to_owned(),
                    Some(fv2) => break Obj::<LcnfCode>::return_(fv2.to_owned()),
                    None => break self.overlay.mk_return_erased(rt)?,
                },
                LcnfCodeView::Jmp(j) => match self.norm_fvar(j.fvar_id()) {
                    None => break self.overlay.mk_return_erased(rt)?,
                    Some(fv2) => {
                        let fv2_owned = fv2.to_owned();
                        let nargs = self.norm_args(rt, j.args())?;
                        if fv2_owned.borrow().same(j.fvar_id()) && nargs.borrow().same(j.args()) {
                            break cur.to_owned();
                        }
                        break Obj::<LcnfCode>::jmp(fv2_owned, nargs);
                    }
                },
                LcnfCodeView::Unreach(u) => {
                    let nty = self.norm_expr(rt, u.type_())?;
                    if nty.borrow().same(u.type_()) {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::unreach(nty);
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let nty = self.norm_expr(rt, cs.result_type())?;
                    let discr2 = match self.norm_fvar(cs.discr()) {
                        None => break self.overlay.mk_return_erased(rt)?,
                        Some(d) => d.to_owned(),
                    };
                    let alts = cs.alts();
                    let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                    let mut alts_changed = false;
                    for alt in alts.iter() {
                        match alt.view() {
                            LcnfAltView::Default(a) => {
                                let nk = self.norm_code(rt, a.code())?;
                                if nk.borrow().same(a.code()) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::default(nk));
                                }
                            }
                            LcnfAltView::Alt(a) => {
                                let nps = self.norm_params(rt, a.params())?;
                                let nk = self.norm_code(rt, a.code())?;
                                if nps.borrow().same(a.params()) && nk.borrow().same(a.code()) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), nps, nk));
                                }
                            }
                            LcnfAltView::CtorAlt(a) => {
                                let nk = self.norm_code(rt, a.code())?;
                                if nk.borrow().same(a.code()) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                                }
                            }
                        }
                    }
                    if !alts_changed
                        && nty.borrow().same(cs.result_type())
                        && discr2.borrow().same(cs.discr())
                    {
                        break cur.to_owned();
                    }
                    let nalts_arr = if alts_changed {
                        Obj::array_of(nalts.into_iter())
                    } else {
                        alts.to_owned()
                    };
                    break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        nty,
                        discr2,
                        nalts_arr,
                    ));
                }
                _ => break cur.to_owned(),
            }
        };
        for frame in stack.into_iter().rev() {
            tail = match frame {
                Frame::Let(orig, nd) => {
                    let LcnfCodeView::Let(c) = orig.view() else { unreachable!() };
                    if nd.borrow().same(c.decl()) && tail.borrow().same(c.k()) {
                        orig.to_owned()
                    } else {
                        Obj::<LcnfCode>::let_(nd, tail)
                    }
                }
                Frame::Fun(orig, nd) => {
                    let LcnfCodeView::Fun(c) = orig.view() else { unreachable!() };
                    if nd.borrow().same(c.decl()) && tail.borrow().same(c.k()) {
                        orig.to_owned()
                    } else {
                        Obj::<LcnfCode>::fun(nd, tail)
                    }
                }
                Frame::Jp(orig, nd) => {
                    let LcnfCodeView::Jp(c) = orig.view() else { unreachable!() };
                    if nd.borrow().same(c.decl()) && tail.borrow().same(c.k()) {
                        orig.to_owned()
                    } else {
                        Obj::<LcnfCode>::jp(nd, tail)
                    }
                }
            };
        }
        Ok(tail)
    }

    // ---- In-overlay Internalize / betaReduce (translator = true) ----

    fn intr_expr_go_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        if let ExprView::App(a) = e.view(rt)? {
            let f = a.fn_(rt)?;
            let arg = a.arg(rt)?;
            let nf = self.intr_expr_go_app(rt, sub, memo, f)?;
            let na = self.intr_expr_go_rec(rt, sub, memo, arg)?;
            if nf.borrow().same(f) && na.borrow().same(arg) {
                return Ok(e.to_owned());
            }
            return terms::mk_app(rt, nf, na);
        }
        self.intr_expr_go_rec(rt, sub, memo, e)
    }

    fn intr_expr_go_rec<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let key = e.id();
        if let Some(cached) = memo.get(&key) {
            return Ok(cached.clone());
        }
        let res = match e.view(rt)? {
            ExprView::Fvar(x) => {
                let fv = x.fvar_id(rt)?;
                return match sub.get(fv) {
                    Some(arg) => match arg.borrow().view() {
                        LcnfArgView::Fvar(f2) => {
                            let fv2 = f2.fvar_id();
                            if self.overlay.find_param(fv2).is_some() {
                                if fv2.same(fv) {
                                    Ok(e.to_owned())
                                } else {
                                    Ok(terms::mk_fvar(fv2.to_owned()))
                                }
                            } else {
                                self.overlay.any_expr(rt)
                            }
                        }
                        LcnfArgView::Type(t) => Ok(t.expr().to_owned()),
                        LcnfArgView::Erased => self.overlay.erased_expr(rt),
                    },
                    None => Ok(e.to_owned()),
                };
            }
            ExprView::App(a) => {
                let f = a.fn_(rt)?;
                let arg = a.arg(rt)?;
                let nf = self.intr_expr_go_app(rt, sub, memo, f)?;
                let na = self.intr_expr_go_rec(rt, sub, memo, arg)?;
                let updated = if nf.borrow().same(f) && na.borrow().same(arg) {
                    e.to_owned()
                } else {
                    terms::mk_app(rt, nf, na)?
                };
                terms::head_beta(rt, updated)
            }
            ExprView::Mdata(m) => {
                let inner = m.expr(rt)?;
                let ni = self.intr_expr_go_rec(rt, sub, memo, inner)?;
                if ni.borrow().same(inner) {
                    Ok(e.to_owned())
                } else {
                    { let data = m.data(rt)?.to_owned(); terms::mk_mdata(rt, data, ni) }
                }
            }
            ExprView::Proj(p) => {
                let s = p.struct_(rt)?;
                let ns = self.intr_expr_go_rec(rt, sub, memo, s)?;
                if ns.borrow().same(s) {
                    Ok(e.to_owned())
                } else {
                    { let tn = p.type_name(rt)?.to_owned(); let idx = p.idx(rt)?.to_owned(); terms::mk_proj(rt, tn, idx, ns) }
                }
            }
            ExprView::ForallE(f) => {
                let d = f.binder_type(rt)?;
                let b = f.body(rt)?;
                let nd = self.intr_expr_go_rec(rt, sub, memo, d)?;
                let nb = self.intr_expr_go_rec(rt, sub, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = f.binder_name(rt)?.to_owned(); let bi = f.binder_info(rt)?; terms::mk_binding(rt, FORALL, bn, nd, nb, bi) }
                }
            }
            ExprView::Lam(l) => {
                let d = l.binder_type(rt)?;
                let b = l.body(rt)?;
                let nd = self.intr_expr_go_rec(rt, sub, memo, d)?;
                let nb = self.intr_expr_go_rec(rt, sub, memo, b)?;
                if nd.borrow().same(d) && nb.borrow().same(b) {
                    Ok(e.to_owned())
                } else {
                    { let bn = l.binder_name(rt)?.to_owned(); let bi = l.binder_info(rt)?; terms::mk_binding(rt, LAM, bn, nd, nb, bi) }
                }
            }
            _ => Ok(e.to_owned()),
        }?;
        memo.insert(key, res.clone());
        Ok(res)
    }

    fn intr_expr_go<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<Obj<LcnfArg>>,
        e: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        if sub.is_empty() || !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let mut memo = std::mem::take(&mut self.expr_memo);
        memo.clear();
        let res = self.intr_expr_go_rec(rt, sub, &mut memo, e);
        self.expr_memo = memo;
        res
    }

    #[inline]
    fn intr_fvar<'b>(sub: &'b FVarMap<Obj<LcnfArg>>, fv: Ref<'b, FVarId>) -> Option<Ref<'b, FVarId>> {
        match sub.get(fv) {
            None => Some(fv),
            Some(arg) => match arg.borrow().view() {
                LcnfArgView::Fvar(f2) => Some(f2.fvar_id()),
                LcnfArgView::Erased | LcnfArgView::Type(_) => None,
            },
        }
    }

    fn intr_arg<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        arg: Ref<'_, LcnfArg>,
    ) -> R<Obj<LcnfArg>> {
        match arg.view() {
            LcnfArgView::Fvar(f) => match sub.get(f.fvar_id()) {
                Some(a) => Ok(a.clone()),
                None => Ok(arg.to_owned()),
            },
            LcnfArgView::Type(t) => {
                let ne = self.intr_expr_go_rec(rt, sub, memo, t.expr())?;
                if ne.borrow().same(t.expr()) {
                    Ok(arg.to_owned())
                } else {
                    Ok(Obj::<LcnfArg>::type_(ne))
                }
            }
            LcnfArgView::Erased => Ok(arg.to_owned()),
        }
    }

    fn intr_args<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> R<Obj<Array<LcnfArg>>> {
        let len = args.len();
        for i in 0..len {
            let a = args.get(i).unwrap();
            let na = self.intr_arg(rt, sub, memo, a)?;
            if !na.borrow().same(a) {
                let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(len);
                for j in 0..i {
                    out.push(args.get(j).unwrap().to_owned());
                }
                out.push(na);
                for j in (i + 1)..len {
                    out.push(self.intr_arg(rt, sub, memo, args.get(j).unwrap())?);
                }
                return Ok(Obj::array_of(out.into_iter()));
            }
        }
        Ok(args.to_owned())
    }

    fn intr_let_value<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        v: Ref<'_, LcnfLetValue>,
    ) -> R<Obj<LcnfLetValue>> {
        match v.view() {
            LcnfLetValueView::Proj(p) => match Self::intr_fvar(sub, p.struct_()) {
                None => Ok(Obj::<LcnfLetValue>::erased()),
                Some(fv2) if fv2.same(p.struct_()) => Ok(v.to_owned()),
                Some(fv2) => Ok(Obj::<LcnfLetValue>::proj(
                    p.type_name().to_owned(),
                    p.idx().to_owned(),
                    fv2.to_owned(),
                )),
            },
            LcnfLetValueView::Const(c) => {
                let nargs = self.intr_args(rt, sub, memo, c.args())?;
                if nargs.borrow().same(c.args()) {
                    Ok(v.to_owned())
                } else {
                    Ok(Obj::<LcnfLetValue>::const_(c.decl_name().to_owned(), c.us().to_owned(), nargs))
                }
            }
            LcnfLetValueView::Fvar(f) => match Self::intr_fvar(sub, f.fvar_id()) {
                None => Ok(Obj::<LcnfLetValue>::erased()),
                Some(fv2) => {
                    let fv2_owned = fv2.to_owned();
                    let nargs = self.intr_args(rt, sub, memo, f.args())?;
                    if fv2_owned.borrow().same(f.fvar_id()) && nargs.borrow().same(f.args()) {
                        Ok(v.to_owned())
                    } else {
                        Ok(Obj::<LcnfLetValue>::fvar(fv2_owned, nargs))
                    }
                }
            },
            _ => Ok(v.to_owned()),
        }
    }

    fn intr_param<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        p: Ref<'_, LcnfParam>,
    ) -> R<Obj<LcnfParam>> {
        let ty = self.intr_expr_go_rec(rt, sub, memo, p.type_())?;
        let new_fv = self.overlay.mk_fresh_fvar_id();
        sub.insert(p.fvar_id().to_owned(), Obj::<LcnfArg>::fvar(new_fv.clone()));
        let np = Obj::<LcnfParam>::new(new_fv, p.binder_name().to_owned(), ty, p.borrow());
        self.overlay.add_param_fresh(np.clone());
        Ok(np)
    }

    fn intr_let_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        d: Ref<'_, LcnfLetDecl>,
    ) -> R<Obj<LcnfLetDecl>> {
        let ty = self.intr_expr_go_rec(rt, sub, memo, d.type_())?;
        let val = self.intr_let_value(rt, sub, memo, d.value())?;
        let new_fv = self.overlay.mk_fresh_fvar_id();
        sub.insert(d.fvar_id().to_owned(), Obj::<LcnfArg>::fvar(new_fv.clone()));
        let nd = Obj::<LcnfLetDecl>::new(new_fv, d.binder_name().to_owned(), ty, val);
        self.overlay.add_let_fresh(nd.clone());
        Ok(nd)
    }

    fn intr_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        d: Ref<'_, LcnfFunDecl>,
    ) -> R<Obj<LcnfFunDecl>> {
        let ty = self.intr_expr_go_rec(rt, sub, memo, d.type_())?;
        let mut nps: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(d.params().len());
        for p in d.params().iter() {
            nps.push(self.intr_param(rt, sub, memo, p)?);
        }
        let val = self.intr_code_with_memo(rt, sub, memo, d.value())?;
        let new_fv = self.overlay.mk_fresh_fvar_id();
        sub.insert(d.fvar_id().to_owned(), Obj::<LcnfArg>::fvar(new_fv.clone()));
        let nd = Obj::<LcnfFunDecl>::new(
            new_fv,
            d.binder_name().to_owned(),
            Obj::array_of(nps.into_iter()),
            ty,
            val,
        );
        self.overlay.add_fun_fresh(nd.clone());
        Ok(nd)
    }

    fn intr_code_with_memo<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<Obj<LcnfArg>>,
        memo: &mut FxHashMap<ObjId, Obj<Expr>>,
        root: Ref<'_, LcnfCode>,
    ) -> R<Obj<LcnfCode>> {
        enum Prefix {
            Let(Obj<LcnfLetDecl>),
            Fun(Obj<LcnfFunDecl>),
            Jp(Obj<LcnfFunDecl>),
        }
        let mut prefix: Vec<Prefix> = Vec::new();
        let mut cur = root;
        let mut tail = loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let nd = self.intr_let_decl(rt, sub, memo, c.decl())?;
                    prefix.push(Prefix::Let(nd));
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    let nd = self.intr_fun_decl(rt, sub, memo, c.decl())?;
                    prefix.push(Prefix::Fun(nd));
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let nd = self.intr_fun_decl(rt, sub, memo, c.decl())?;
                    prefix.push(Prefix::Jp(nd));
                    cur = c.k();
                }
                LcnfCodeView::Return(r) => match Self::intr_fvar(sub, r.fvar_id()) {
                    Some(fv2) => break Obj::<LcnfCode>::return_(fv2.to_owned()),
                    None => break self.overlay.mk_return_erased(rt)?,
                },
                LcnfCodeView::Jmp(j) => match Self::intr_fvar(sub, j.fvar_id()) {
                    Some(fv2) => {
                        let fv2_owned = fv2.to_owned();
                        let nargs = self.intr_args(rt, sub, memo, j.args())?;
                        break Obj::<LcnfCode>::jmp(fv2_owned, nargs);
                    }
                    None => break self.overlay.mk_return_erased(rt)?,
                },
                LcnfCodeView::Unreach(u) => {
                    let nty = self.intr_expr_go_rec(rt, sub, memo, u.type_())?;
                    break Obj::<LcnfCode>::unreach(nty);
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let nty = self.intr_expr_go_rec(rt, sub, memo, cs.result_type())?;
                    let discr2 = match Self::intr_fvar(sub, cs.discr()) {
                        None => break self.overlay.mk_return_erased(rt)?,
                        Some(d) => d.to_owned(),
                    };
                    let alts = cs.alts();
                    let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                    for alt in alts.iter() {
                        match alt.view() {
                            LcnfAltView::Default(a) => {
                                let nk = self.intr_code_with_memo(rt, sub, memo, a.code())?;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                            LcnfAltView::Alt(a) => {
                                let mut nps: SmallVec<[Obj<LcnfParam>; 8]> =
                                    SmallVec::with_capacity(a.params().len());
                                for p in a.params().iter() {
                                    nps.push(self.intr_param(rt, sub, memo, p)?);
                                }
                                let nk = self.intr_code_with_memo(rt, sub, memo, a.code())?;
                                nalts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    Obj::array_of(nps.into_iter()),
                                    nk,
                                ));
                            }
                            LcnfAltView::CtorAlt(a) => {
                                let nk = self.intr_code_with_memo(rt, sub, memo, a.code())?;
                                nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                            }
                        }
                    }
                    break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        nty,
                        discr2,
                        Obj::array_of(nalts.into_iter()),
                    ));
                }
                _ => break cur.to_owned(),
            }
        };
        for item in prefix.into_iter().rev() {
            tail = match item {
                Prefix::Let(d) => Obj::<LcnfCode>::let_(d, tail),
                Prefix::Fun(d) => Obj::<LcnfCode>::fun(d, tail),
                Prefix::Jp(d) => Obj::<LcnfCode>::jp(d, tail),
            };
        }
        Ok(tail)
    }

    fn intr_code<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        sub: &mut FVarMap<Obj<LcnfArg>>,
        root: Ref<'_, LcnfCode>,
    ) -> R<Obj<LcnfCode>> {
        let mut memo = std::mem::take(&mut self.expr_memo);
        memo.clear();
        let res = self.intr_code_with_memo(rt, sub, &mut memo, root);
        self.expr_memo = memo;
        res
    }

    fn beta_reduce<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Ref<'_, Array<LcnfParam>>,
        code: Ref<'_, LcnfCode>,
        args: &[Obj<LcnfArg>],
        must_inline: bool,
    ) -> R<Obj<LcnfCode>> {
        let mut sub = std::mem::take(&mut self.intr_sub);
        sub.clear();
        for (p, a) in params.iter().zip(args.iter()) {
            sub.insert(p.fvar_id().to_owned(), a.clone());
        }
        let res = self.intr_code(rt, &mut sub, code);
        self.intr_sub = sub;
        let code = res?;
        self.update_fun_decl_info(code.borrow(), must_inline);
        Ok(code)
    }

    // ---- DiscrM helpers: findCtor?, withDiscrCtor, simpCtorDiscr? ----

    fn find_ctor<C: Core>(&self, rt: &mut Rt<MetaHost<C>>, fv: Ref<'_, FVarId>) -> SimpR<Option<RustCtorInfo>> {
        if let Some(ld) = self.overlay.find_let(fv) {
            match ld.value().view() {
                LcnfLetValueView::Lit(l) => {
                    if let LcnfLitValueView::Nat(n) = l.value().view() {
                        return Ok(Some(RustCtorInfo::NatVal(n.val().to_owned())));
                    }
                }
                LcnfLetValueView::Const(c) => {
                    let decl_name = c.decl_name().to_owned();
                    let args = c.args().to_owned();
                    let Some(ctor_opt) = env::ctor_val_obj_in_env(rt, self.env.borrow(), decl_name.borrow())? else {
                        return Err(SimpErr::BailToLean);
                    };
                    let Some(val) = ctor_opt else {
                        return Ok(None);
                    };
                    let Some(num_params) = val.borrow().num_params().to_machine::<usize>() else {
                        return Err(SimpErr::BailToLean);
                    };
                    return Ok(Some(RustCtorInfo::Ctor { val, num_params, args }));
                }
                _ => {}
            }
        }
        Ok(self.discr_ctor.get(fv).cloned())
    }

    fn push_discr_ctor<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        discr: Ref<'_, FVarId>,
        ctor_name: Ref<'_, Name>,
        fields: Ref<'_, Array<LcnfParam>>,
    ) -> SimpR<(Option<RustCtorInfo>, usize)> {
        let Some(Some(ctor_val)) = env::ctor_val_obj_in_env(rt, self.env.borrow(), ctor_name)? else {
            return Err(SimpErr::BailToLean);
        };
        let Some(num_params) = ctor_val.borrow().num_params().to_machine::<usize>() else {
            return Err(SimpErr::BailToLean);
        };
        let induct = ctor_val.borrow().induct().to_owned();
        let saved_ctor_discr_len = self.ctor_discr.len();
        let mut ind_info: Option<(Obj<List<Level>>, SmallVec<[Obj<LcnfArg>; 4]>)> = None;
        if let Some(discr_ty) = self.overlay.get_type(discr) {
            let ty_hb = terms::head_beta(rt, discr_ty)?;
            let (fn_e, app_args) = expr_get_app_fn_and_args(rt, ty_hb.borrow())?;
            if let ExprView::Const(c) = fn_e.borrow().view(rt)? {
                let dn = c.decl_name(rt)?;
                if dn.same(induct.borrow()) || lean_rt::name::eq(dn, induct.borrow()) {
                    if let Some(Some(ind_np)) = env::induct_num_params_in_env(rt, self.env.borrow(), dn)? {
                        if app_args.len() >= ind_np {
                            let mut params_out: SmallVec<[Obj<LcnfArg>; 4]> = SmallVec::with_capacity(ind_np);
                            for a in &app_args[..ind_np] {
                                let arg = match a.borrow().view(rt)? {
                                    ExprView::Fvar(f) => Obj::<LcnfArg>::fvar(f.fvar_id(rt)?.to_owned()),
                                    _ => {
                                        if is_lc_erased_expr(rt, a.borrow())? {
                                            Obj::<LcnfArg>::erased()
                                        } else {
                                            Obj::<LcnfArg>::type_(a.clone())
                                        }
                                    }
                                };
                                params_out.push(arg);
                            }
                            ind_info = Some((c.us(rt)?.to_owned(), params_out));
                        }
                    }
                }
            }
        }
        let info = if let Some((us, params)) = ind_info {
            let mut ctor_args: Vec<Obj<LcnfArg>> = Vec::with_capacity(params.len() + fields.len());
            ctor_args.extend(params);
            for p in fields.iter() {
                ctor_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
            }
            let args_arr = Obj::array_of(ctor_args.into_iter());
            let ctor_lv = Obj::<LcnfLetValue>::const_(ctor_name.to_owned(), us, args_arr.clone());
            if let Some(ctor_e) = let_value_to_expr(rt, ctor_lv.borrow())? {
                self.ctor_discr.push((ctor_e, discr.to_owned()));
            }
            RustCtorInfo::Ctor { val: ctor_val, num_params, args: args_arr }
        } else {
            let mut ctor_args: Vec<Obj<LcnfArg>> = Vec::with_capacity(num_params + fields.len());
            for _ in 0..num_params {
                ctor_args.push(Obj::<LcnfArg>::erased());
            }
            for p in fields.iter() {
                ctor_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
            }
            RustCtorInfo::Ctor {
                val: ctor_val,
                num_params,
                args: Obj::array_of(ctor_args.into_iter()),
            }
        };
        let prev = self.discr_ctor.insert(discr.to_owned(), info);
        Ok((prev, saved_ctor_discr_len))
    }

    fn pop_discr_ctor(&mut self, discr: Ref<'_, FVarId>, saved: (Option<RustCtorInfo>, usize)) {
        match saved.0 {
            Some(old) => {
                self.discr_ctor.insert(discr.to_owned(), old);
            }
            None => {
                self.discr_ctor.remove(discr);
            }
        }
        self.ctor_discr.truncate(saved.1);
    }

    // ---- SimpValue: simpProj?, simpAppApp?, simpCtorDiscr?, applyImplementedBy? ----

    fn simp_value<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, LcnfLetValue>) -> SimpR<Option<Obj<LcnfLetValue>>> {
        match e.view() {
            LcnfLetValueView::Proj(p) => {
                let Some(idx) = p.idx().to_machine::<usize>() else {
                    return Err(SimpErr::BailToLean);
                };
                if let Some(RustCtorInfo::Ctor { num_params, args, .. }) = self.find_ctor(rt, p.struct_())? {
                    let ai = num_params + idx;
                    if let Some(arg) = args.borrow().get(ai) {
                        return Ok(Some(arg_to_let_value(arg)));
                    }
                    return Err(SimpErr::BailToLean);
                }
                Ok(None)
            }
            LcnfLetValueView::Fvar(f) => {
                if let Some(ld) = self.overlay.find_let(f.fvar_id()) {
                    match ld.value().view() {
                        LcnfLetValueView::Fvar(f2) => {
                            if f.args().len() > 0 {
                                let mut combined: SmallVec<[Obj<LcnfArg>; 8]> =
                                    SmallVec::with_capacity(f2.args().len() + f.args().len());
                                for a in f2.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                for a in f.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                return Ok(Some(Obj::<LcnfLetValue>::fvar(
                                    f2.fvar_id().to_owned(),
                                    Obj::array_of(combined.into_iter()),
                                )));
                            }
                        }
                        LcnfLetValueView::Const(c2) => {
                            if f.args().len() > 0 {
                                let mut combined: SmallVec<[Obj<LcnfArg>; 8]> =
                                    SmallVec::with_capacity(c2.args().len() + f.args().len());
                                for a in c2.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                for a in f.args().iter() {
                                    combined.push(a.to_owned());
                                }
                                return Ok(Some(Obj::<LcnfLetValue>::const_(
                                    c2.decl_name().to_owned(),
                                    c2.us().to_owned(),
                                    Obj::array_of(combined.into_iter()),
                                )));
                            }
                        }
                        LcnfLetValueView::Erased => {
                            return Ok(Some(Obj::<LcnfLetValue>::erased()));
                        }
                        _ => {}
                    }
                }
                Ok(None)
            }
            LcnfLetValueView::Const(c) => {
                if !self.ctor_discr.is_empty() {
                    let Some(is_ctor) = env::is_ctor_in_env(rt, self.env.borrow(), c.decl_name())? else {
                        return Err(SimpErr::BailToLean);
                    };
                    if is_ctor {
                        if let Some(ce) = let_value_to_expr(rt, e)? {
                            let mut matched_discr: Option<Obj<FVarId>> = None;
                            for (k, discr) in self.ctor_discr.iter().rev() {
                                if terms::expr_eq(rt, k.borrow(), ce.borrow(), true)? {
                                    matched_discr = Some(discr.clone());
                                    break;
                                }
                            }
                            if let Some(discr) = matched_discr {
                                if let Some(d_ty) = self.overlay.get_type(discr.borrow()) {
                                    let ce_ty = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                                        unwrap_est(lean_rt::calls::lcnf_infer_type(rt, ce.clone(), cc, cs, coc, cos, Erased)?)
                                    })?;
                                    if lean_rt::calls::lcnf_eqv_types(rt, d_ty, ce_ty)? {
                                        return Ok(Some(Obj::<LcnfLetValue>::fvar(discr, Obj::array_of(std::iter::empty()))));
                                    }
                                }
                            }
                        }
                    }
                }
                if self.implemented_by {
                    let imp = lean_rt::calls::lcnf_get_implemented_by(
                        rt,
                        self.env.clone(),
                        c.decl_name().to_owned(),
                    )?;
                    if let Some(new_name) = imp.borrow().get() {
                        return Ok(Some(Obj::<LcnfLetValue>::const_(
                            new_name.to_owned(),
                            c.us().to_owned(),
                            c.args().to_owned(),
                        )));
                    }
                }
                Ok(None)
            }
            _ => Ok(None),
        }
    }

    // ---- etaPolyApp? ----

    fn eta_poly_app<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfLetDecl>) -> SimpR<Option<Obj<LcnfFunDecl>>> {
        if !self.eta_poly {
            return Ok(None);
        }
        let LcnfLetValueView::Const(c) = decl.value().view() else {
            return Ok(None);
        };
        let decl_name = c.decl_name();
        let args = c.args();
        let target_opt = if self.phase == 0 {
            env::compiler::lookup_base_decl_in_env(rt, self.env.borrow(), decl_name)?
        } else {
            env::compiler::lookup_mono_decl_in_env(rt, self.env.borrow(), decl_name)?
        };
        let Some(target_opt) = target_opt else {
            return Err(SimpErr::BailToLean);
        };
        let Some(target_decl) = target_opt.borrow().get() else {
            return Ok(None);
        };
        if target_decl.to_signature().params().len() <= args.len() {
            return Ok(None);
        }
        let Some(const_ty_opt) = env::const_type_in_env(rt, self.env.borrow(), decl_name)? else {
            return Err(SimpErr::BailToLean);
        };
        let Some(const_ty) = const_ty_opt else {
            return Ok(None);
        };
        let is_ir = lean_rt::calls::is_instance_reducible_core(rt, self.env.clone(), decl_name.to_owned())?;
        if is_ir {
            return Ok(None);
        }
        let has_li_obj = unwrap_est(lean_rt::calls::lcnf_has_local_inst(
            rt,
            const_ty,
            self.core_ctx,
            self.core_st,
            Erased,
        )?)?;
        if !has_li_obj.borrow().same(Ref::scalar(1)) {
            return Ok(None);
        }
        let params = self.mk_new_params_lean(rt, decl.type_().to_owned())?;
        let mut full_args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len() + params.borrow().len());
        for a in args.iter() {
            full_args.push(a.to_owned());
        }
        for p in params.borrow().iter() {
            full_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
        }
        let aux_val = Obj::<LcnfLetValue>::const_(
            decl_name.to_owned(),
            c.us().to_owned(),
            Obj::array_of(full_args.into_iter()),
        );
        let aux_ty = self.infer_let_value_type(rt, aux_val.borrow())?;
        let aux_bn = self.overlay.mk_fresh_binder_name(self.overlay.name_x.clone());
        let aux_decl = self.overlay.mk_let_decl(aux_bn, aux_ty, aux_val);
        let aux_fv = aux_decl.borrow().fvar_id().to_owned();
        let body = Obj::<LcnfCode>::let_(aux_decl, Obj::<LcnfCode>::return_(aux_fv));
        let fun_decl = self.mk_aux_fun_decl(rt, params, body, self.overlay.name_f.clone())?;
        self.add_fvar_subst(decl.fvar_id(), fun_decl.borrow().fvar_id());
        self.overlay.erase_let_id(decl.fvar_id());
        self.mark_simplified();
        Ok(Some(fun_decl))
    }

    // ---- inlineCandidate? ----

    fn inline_candidate<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        orig_e: Ref<'_, LcnfLetValue>,
    ) -> SimpR<Option<InlineCandidate>> {
        let mut owned_e: Option<Obj<LcnfLetValue>> = None;
        let mut must_inline = false;
        if let LcnfLetValueView::Const(c) = orig_e.view()
            && is_name_simple(c.decl_name(), b"inline")
            && c.args().len() == 2
            && let LcnfArgView::Fvar(arg_fv) = c.args().get(1).unwrap().view()
        {
            must_inline = true;
            if let Some(fd) = self.overlay.find_fun_decl_prime(arg_fv.fvar_id()) {
                owned_e = Some(Obj::<LcnfLetValue>::fvar(
                    fd.borrow().fvar_id().to_owned(),
                    Obj::array_of(std::iter::empty()),
                ));
            } else if let Some(ld) = self.overlay.find_let(arg_fv.fvar_id()) {
                let lv = ld.value().to_owned();
                if let LcnfLetValueView::Const(cc) = lv.borrow().view() {
                    let Some(is_ctor) = env::is_ctor_in_env(rt, self.env.borrow(), cc.decl_name())? else {
                        return Err(SimpErr::BailToLean);
                    };
                    if is_ctor {
                        return Err(SimpErr::BailToLean);
                    }
                    let local_opt = if self.phase == 0 {
                        env::compiler::lookup_base_decl_in_env(rt, self.env.borrow(), cc.decl_name())?
                    } else {
                        env::compiler::lookup_mono_decl_in_env(rt, self.env.borrow(), cc.decl_name())?
                    };
                    if local_opt.and_then(|o| o.borrow().get().map(|_| ())).is_none() {
                        return Err(SimpErr::BailToLean);
                    }
                }
                owned_e = Some(lv);
            } else {
                return Err(SimpErr::BailToLean);
            }
        }
        let e = owned_e.as_ref().map_or(orig_e, |o| o.borrow());
        match e.view() {
            LcnfLetValueView::Const(c) => {
                if !self.inline_defs {
                    return Ok(None);
                }
                let decl_name = c.decl_name();
                let args = c.args();
                let cached = if let Some(entry) = env::simp_decl_cache_get(rt, decl_name) {
                    entry
                } else {
                    let decl_opt = if self.phase == 0 {
                        env::compiler::lookup_base_decl_in_env(rt, self.env.borrow(), decl_name)?
                    } else {
                        env::compiler::lookup_mono_decl_in_env(rt, self.env.borrow(), decl_name)?
                    };
                    let Some(decl_opt) = decl_opt else {
                        return Err(SimpErr::BailToLean);
                    };
                    let entry = match decl_opt.borrow().get() {
                        Some(decl) => match decl.value().view() {
                            LcnfDeclValueView::Code(code_wrap) => {
                                let code = code_wrap.code();
                                let inline_attr = decl.inline_attr().get().map(|k| k.view());
                                let is_if_reduce = matches!(inline_attr, Some(LcnfInlineAttributeKindView::InlineIfReduce));
                                if !is_if_reduce && decl.recursive() {
                                    env::SimpDeclCacheEntry::None
                                } else {
                                    let attr_or_small = match inline_attr {
                                        Some(LcnfInlineAttributeKindView::AlwaysInline)
                                        | Some(LcnfInlineAttributeKindView::Inline)
                                        | Some(LcnfInlineAttributeKindView::InlineIfReduce) => true,
                                        Some(LcnfInlineAttributeKindView::Noinline) => false,
                                        _ => code_size_le(code, self.small_threshold),
                                    };
                                    let should_inline_normal = if !attr_or_small {
                                        false
                                    } else if self.phase == 0 {
                                        let sig_name = decl.to_signature().name();
                                        if name_ends_with_override(sig_name) {
                                            false
                                        } else {
                                            let Some(is_inst) = env::is_instance_in_env(rt, self.env.borrow(), sig_name)? else {
                                                return Err(SimpErr::BailToLean);
                                            };
                                            !is_inst
                                        }
                                    } else {
                                        true
                                    };
                                    env::SimpDeclCacheEntry::Code {
                                        decl: decl.to_owned(),
                                        is_if_reduce,
                                        should_inline_normal,
                                    }
                                }
                            }
                            LcnfDeclValueView::Extern(_) => env::SimpDeclCacheEntry::None,
                        },
                        None => env::SimpDeclCacheEntry::None,
                    };
                    env::simp_decl_cache_insert(rt, decl_name.to_owned(), entry.clone());
                    entry
                };
                let env::SimpDeclCacheEntry::Code { decl, is_if_reduce, should_inline_normal } = cached else {
                    return Ok(None);
                };
                if !must_inline && !should_inline_normal {
                    return Ok(None);
                }
                let decl_ref = decl.borrow();
                let LcnfDeclValueView::Code(code_wrap) = decl_ref.value().view() else {
                    return Ok(None);
                };
                let code = code_wrap.code();
                let sig = decl_ref.to_signature();
                let params = sig.params();
                if !must_inline && !self.inline_partial && args.len() < params.len() {
                    return Ok(None);
                }
                if is_if_reduce {
                    let Some(param_idx) = decl_is_cases_on_param(params, code) else {
                        return Ok(None);
                    };
                    if param_idx >= args.len() {
                        return Ok(None);
                    }
                    let LcnfArgView::Fvar(arg_fv) = args.get(param_idx).unwrap().view() else {
                        return Ok(None);
                    };
                    let Some(ld) = self.overlay.find_let(arg_fv.fvar_id()) else {
                        return Ok(None);
                    };
                    let LcnfLetValueView::Const(cc) = ld.value().view() else {
                        return Ok(None);
                    };
                    let Some(is_ctor) = env::is_ctor_in_env(rt, self.env.borrow(), cc.decl_name())? else {
                        return Err(SimpErr::BailToLean);
                    };
                    if !is_ctor {
                        return Ok(None);
                    }
                }
                let (inst_params, inst_code, inst_type) =
                    if c.us().uncons().is_some() && sig.level_params().uncons().is_some() {
                        let ps = sig.level_params();
                        let us = c.us();
                        let ip = instantiate_pure_params_levels(rt, params, ps, us)?;
                        let ic = instantiate_pure_code_levels(rt, code, ps, us)?;
                        let it = terms::levels::instantiate_list::<C, false>(rt, sig.type_(), ps, us)?;
                        (ip, ic, it)
                    } else {
                        (params.to_owned(), code.to_owned(), sig.type_().to_owned())
                    };
                Ok(Some(InlineCandidate {
                    params: inst_params,
                    value: inst_code,
                    f_type: inst_type,
                    args: args.to_owned(),
                    recursive: decl_ref.recursive(),
                }))
            }
            LcnfLetValueView::Fvar(f) => {
                let Some(fd) = self.overlay.find_fun_decl_prime(f.fvar_id()) else {
                    return Ok(None);
                };
                if !must_inline && f.args().len() == 0 {
                    return Ok(None);
                }
                if !must_inline && !self.should_inline_local(fd.borrow()) {
                    return Ok(None);
                }
                let Some(f_type) = self.overlay.get_type(f.fvar_id()) else {
                    return Err(SimpErr::BailToLean);
                };
                Ok(Some(InlineCandidate {
                    params: fd.borrow().params().to_owned(),
                    value: fd.borrow().value().to_owned(),
                    f_type,
                    args: f.args().to_owned(),
                    recursive: false,
                }))
            }
            _ => Ok(None),
        }
    }

    // ---- Auxiliary creators that may need type inference ----

    fn arg_to_expr_lean<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, arg: Ref<'_, LcnfArg>) -> R<Obj<Expr>> {
        match arg.view() {
            LcnfArgView::Fvar(f) => Ok(terms::constructors::mk_fvar(f.fvar_id().to_owned())),
            LcnfArgView::Type(t) => Ok(t.expr().to_owned()),
            LcnfArgView::Erased => self.overlay.erased_expr(rt),
        }
    }

    fn instantiate_rev_range_args_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Ref<'_, Expr>,
        start: usize,
        end: usize,
        args: &[Obj<LcnfArg>],
    ) -> R<Obj<Expr>> {
        if start >= end {
            return Ok(e.to_owned());
        }
        let mut exprs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(end - start);
        for a in &args[start..end] {
            exprs.push(self.arg_to_expr_lean(rt, a.borrow())?);
        }
        let refs: SmallVec<[Ref<'_, Expr>; 8]> = exprs.iter().map(|x| x.borrow()).collect();
        terms::instantiate(rt, e, 0, &refs, true)
    }

    /// Native port of `Lean.Compiler.LCNF.InferType.Pure.inferAppTypeCore` (zero overlay flush).
    fn infer_app_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut f_ty: Obj<Expr>,
        args: &[Obj<LcnfArg>],
    ) -> R<Obj<Expr>> {
        let mut j = 0usize;
        for i in 0..args.len() {
            f_ty = terms::head_beta(rt, f_ty)?;
            if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                f_ty = f.body(rt)?.to_owned();
            } else {
                f_ty = self.instantiate_rev_range_args_lean(rt, f_ty.borrow(), j, i, args)?;
                f_ty = terms::head_beta(rt, f_ty)?;
                if let ExprView::ForallE(f) = f_ty.borrow().view(rt)? {
                    j = i;
                    f_ty = f.body(rt)?.to_owned();
                } else {
                    return self.overlay.any_expr(rt);
                }
            }
        }
        f_ty = self.instantiate_rev_range_args_lean(rt, f_ty.borrow(), j, args.len(), args)?;
        terms::head_beta(rt, f_ty)
    }

    /// Native port of `Lean.Compiler.LCNF.Code.inferType` for pure LCNF (zero overlay flush).
    fn code_infer_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut code: Ref<'_, LcnfCode>,
    ) -> SimpR<Obj<Expr>> {
        loop {
            match code.view() {
                LcnfCodeView::Let(c) => code = c.k(),
                LcnfCodeView::Fun(c) => code = c.k(),
                LcnfCodeView::Jp(c) => code = c.k(),
                LcnfCodeView::Return(r) => {
                    let Some(ty) = self.overlay.get_type(r.fvar_id()) else {
                        return Err(SimpErr::BailToLean);
                    };
                    return Ok(ty);
                }
                LcnfCodeView::Jmp(j) => {
                    let Some(f_ty) = self.overlay.get_type(j.fvar_id()) else {
                        return Err(SimpErr::BailToLean);
                    };
                    let args: SmallVec<[Obj<LcnfArg>; 8]> = j.args().iter().map(|a| a.to_owned()).collect();
                    return Ok(self.infer_app_type_lean(rt, f_ty, &args)?);
                }
                LcnfCodeView::Unreach(u) => return Ok(u.type_().to_owned()),
                LcnfCodeView::Cases(c) => return Ok(c.cases().result_type().to_owned()),
                _ => return Err(SimpErr::BailToLean),
            }
        }
    }

    /// Native port of `Lean.Compiler.LCNF.InferType.Pure.mkForallParams` (zero overlay flush).
    fn mk_forall_params_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Ref<'_, Array<LcnfParam>>,
        body_ty: Ref<'_, Expr>,
    ) -> R<Obj<Expr>> {
        let n = params.len();
        if n == 0 {
            return Ok(body_ty.to_owned());
        }
        let mut xs: SmallVec<[Obj<Expr>; 8]> = SmallVec::with_capacity(n);
        for p in params.iter() {
            xs.push(terms::constructors::mk_fvar(p.fvar_id().to_owned()));
        }
        let xrefs: SmallVec<[Ref<'_, Expr>; 8]> = xs.iter().map(|x| x.borrow()).collect();
        let mut b = terms::abstract_(rt, body_ty, &xrefs)?;
        for i in (0..n).rev() {
            let p = params.get(i).unwrap();
            let bn = p.binder_name().to_owned();
            let ty = if i == 0 {
                p.type_().to_owned()
            } else {
                terms::abstract_(rt, p.type_(), &xrefs[..i])?
            };
            b = terms::constructors::mk_binding(rt, FORALL, bn, ty, b, 0)?;
        }
        Ok(b)
    }

    /// Native port of `Lean.Compiler.LCNF.joinTypes?` / `joinTypes`.
    fn join_types_opt_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        a: Obj<Expr>,
        b: Obj<Expr>,
    ) -> R<Option<Obj<Expr>>> {
        if is_lc_erased_expr(rt, a.borrow())? || is_lc_erased_expr(rt, b.borrow())? {
            return Ok(Some(self.overlay.erased_expr(rt)?));
        }
        if a.borrow().same(b.borrow()) || terms::expr_eq(rt, a.borrow(), b.borrow(), true)? {
            return Ok(Some(a));
        }
        let a2 = terms::head_beta(rt, a.clone())?;
        let b2 = terms::head_beta(rt, b.clone())?;
        let a_changed = !a.borrow().same(a2.borrow()) && !terms::expr_eq(rt, a.borrow(), a2.borrow(), true)?;
        let b_changed = !b.borrow().same(b2.borrow()) && !terms::expr_eq(rt, b.borrow(), b2.borrow(), true)?;
        if a_changed || b_changed {
            return self.join_types_opt_lean(rt, a2, b2);
        }
        if let ExprView::Mdata(m) = a.borrow().view(rt)? {
            let inner = m.expr(rt)?.to_owned();
            return self.join_types_opt_lean(rt, inner, b);
        }
        if let ExprView::Mdata(m) = b.borrow().view(rt)? {
            let inner = m.expr(rt)?.to_owned();
            return self.join_types_opt_lean(rt, a, inner);
        }
        match (a.borrow().view(rt)?, b.borrow().view(rt)?) {
            (ExprView::App(aa), ExprView::App(bb)) => {
                let (af, ax) = (aa.fn_(rt)?.to_owned(), aa.arg(rt)?.to_owned());
                let (bf, bx) = (bb.fn_(rt)?.to_owned(), bb.arg(rt)?.to_owned());
                if let Some(jf) = self.join_types_opt_lean(rt, af, bf)?
                    && let Some(jx) = self.join_types_opt_lean(rt, ax, bx)?
                {
                    Ok(Some(terms::constructors::mk_app(rt, jf, jx)?))
                } else {
                    Ok(Some(self.overlay.any_expr(rt)?))
                }
            }
            (ExprView::ForallE(aa), ExprView::ForallE(bb)) => {
                let (n, ad, ab) = (aa.binder_name(rt)?.to_owned(), aa.binder_type(rt)?.to_owned(), aa.body(rt)?.to_owned());
                let (bd, bb_body) = (bb.binder_type(rt)?.to_owned(), bb.body(rt)?.to_owned());
                if let Some(jd) = self.join_types_opt_lean(rt, ad, bd)? {
                    let jb = self.join_types_lean(rt, ab, bb_body)?;
                    Ok(Some(terms::constructors::mk_binding(rt, FORALL, n, jd, jb, 0)?))
                } else {
                    Ok(Some(self.overlay.any_expr(rt)?))
                }
            }
            (ExprView::Lam(aa), ExprView::Lam(bb)) => {
                let (n, ad, ab) = (aa.binder_name(rt)?.to_owned(), aa.binder_type(rt)?.to_owned(), aa.body(rt)?.to_owned());
                let (bd, bb_body) = (bb.binder_type(rt)?.to_owned(), bb.body(rt)?.to_owned());
                if let Some(jd) = self.join_types_opt_lean(rt, ad, bd)? {
                    let jb = self.join_types_lean(rt, ab, bb_body)?;
                    Ok(Some(terms::constructors::mk_binding(rt, LAM, n, jd, jb, 0)?))
                } else {
                    Ok(Some(self.overlay.any_expr(rt)?))
                }
            }
            _ => Ok(None),
        }
    }

    fn join_types_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        a: Obj<Expr>,
        b: Obj<Expr>,
    ) -> R<Obj<Expr>> {
        match self.join_types_opt_lean(rt, a, b)? {
            Some(j) => Ok(j),
            None => self.overlay.any_expr(rt),
        }
    }

    /// Native port of `Lean.Compiler.LCNF.mkCasesResultType` (zero overlay flush).
    fn mk_cases_result_type_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alts: Ref<'_, Array<LcnfAlt>>,
    ) -> SimpR<Obj<Expr>> {
        if alts.len() == 0 {
            return Err(SimpErr::BailToLean);
        }
        fn alt_code<'b>(alt: Ref<'b, LcnfAlt>) -> Ref<'b, LcnfCode> {
            match alt.view() {
                LcnfAltView::Alt(a) => a.code(),
                LcnfAltView::Default(a) => a.code(),
                LcnfAltView::CtorAlt(a) => a.code(),
            }
        }
        let mut res = self.code_infer_type_lean(rt, alt_code(alts.get(0).unwrap()))?;
        for i in 1..alts.len() {
            let next_ty = self.code_infer_type_lean(rt, alt_code(alts.get(i).unwrap()))?;
            res = self.join_types_lean(rt, res, next_ty)?;
        }
        Ok(res)
    }

    /// Native port of `Lean.Compiler.LCNF.mkNewParams` (zero overlay flush).
    fn mk_new_params_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut ty: Obj<Expr>,
    ) -> R<Obj<Array<LcnfParam>>> {
        let mut xs: SmallVec<[Obj<Expr>; 8]> = SmallVec::new();
        let mut ps: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::new();
        loop {
            if let ExprView::ForallE(f) = ty.borrow().view(rt)? {
                let d_raw = f.binder_type(rt)?.to_owned();
                let b_next = f.body(rt)?.to_owned();
                let d = if xs.is_empty() {
                    d_raw
                } else {
                    let xrefs: SmallVec<[Ref<'_, Expr>; 8]> = xs.iter().map(|x| x.borrow()).collect();
                    terms::instantiate(rt, d_raw.borrow(), 0, &xrefs, true)?
                };
                let borrow = is_marked_borrowed_lean(rt, d.borrow())?;
                let p = self.overlay.mk_aux_param(d, borrow);
                xs.push(terms::constructors::mk_fvar(p.borrow().fvar_id().to_owned()));
                ps.push(p);
                ty = b_next;
            } else {
                let inst = if xs.is_empty() {
                    ty
                } else {
                    let xrefs: SmallVec<[Ref<'_, Expr>; 8]> = xs.iter().map(|x| x.borrow()).collect();
                    terms::instantiate(rt, ty.borrow(), 0, &xrefs, true)?
                };
                let hb = terms::head_beta(rt, inst.clone())?;
                if !inst.borrow().same(hb.borrow()) && !terms::expr_eq(rt, inst.borrow(), hb.borrow(), true)? {
                    xs.clear();
                    ty = hb;
                } else {
                    return Ok(Obj::array_of(ps.into_iter()));
                }
            }
        }
    }

    /// Native port of `Lean.Compiler.LCNF.instantiateForall` (pure, zero overlay flush).
    fn instantiate_forall_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        mut ty: Obj<Expr>,
        xs: &[Obj<Expr>],
    ) -> SimpR<Obj<Expr>> {
        let mut j = 0usize;
        for i in 0..xs.len() {
            let mut cur = ty.clone();
            if !matches!(cur.borrow().view(rt)?, ExprView::ForallE(_)) {
                if j < i {
                    let refs: SmallVec<[Ref<'_, Expr>; 8]> = xs[j..i].iter().map(|x| x.borrow()).collect();
                    cur = terms::instantiate(rt, cur.borrow(), 0, &refs, true)?;
                    j = i;
                }
                cur = terms::head_beta(rt, cur)?;
            }
            if let ExprView::ForallE(f) = cur.borrow().view(rt)? {
                ty = f.body(rt)?.to_owned();
            } else {
                return Err(SimpErr::BailToLean);
            }
        }
        if j < xs.len() {
            let refs: SmallVec<[Ref<'_, Expr>; 8]> = xs[j..].iter().map(|x| x.borrow()).collect();
            ty = terms::instantiate(rt, ty.borrow(), 0, &refs, true)?;
        }
        Ok(ty)
    }

    /// Native port of `Lean.Compiler.LCNF.FunDecl.etaExpand` (zero overlay flush for single-exit).
    fn fun_decl_eta_expand_lean<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        decl: Obj<LcnfFunDecl>,
    ) -> SimpR<Obj<LcnfFunDecl>> {
        if !one_exit_point_quick(decl.borrow().value()) {
            return self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                unwrap_est(lean_rt::calls::lcnf_fun_decl_eta_expand(rt, decl, cc, cs, coc, cos, Erased)?)
            });
        }
        let d_ty = decl.borrow().type_().to_owned();
        let d_params = decl.borrow().params().to_owned();
        let d_val = decl.borrow().value().to_owned();
        let p_fvars: SmallVec<[Obj<Expr>; 8]> = d_params
            .borrow()
            .iter()
            .map(|p| terms::constructors::mk_fvar(p.fvar_id().to_owned()))
            .collect();
        let val_ty = self.instantiate_forall_lean(rt, d_ty.clone(), &p_fvars)?;
        let ps_new = self.mk_new_params_lean(rt, val_ty)?;
        let mut all_params: Vec<Obj<LcnfParam>> = Vec::with_capacity(d_params.borrow().len() + ps_new.borrow().len());
        for p in d_params.borrow().iter() {
            all_params.push(p.to_owned());
        }
        let mut xs_args: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(ps_new.borrow().len());
        for p in ps_new.borrow().iter() {
            xs_args.push(Obj::<LcnfArg>::fvar(p.fvar_id().to_owned()));
            all_params.push(p.to_owned());
        }
        let new_val = self.code_bind_single_exit(rt, d_val.borrow(), &mut |this, rt, fv| {
            let lv = Obj::<LcnfLetValue>::fvar(fv, Obj::array_of(xs_args.iter().cloned()));
            let aux_ty = this.infer_let_value_type(rt, lv.borrow())?;
            let aux_bn = this.overlay.mk_fresh_binder_name(this.overlay.name_x.clone());
            let aux_decl = this.overlay.mk_let_decl(aux_bn, aux_ty, lv);
            let aux_fv = aux_decl.borrow().fvar_id().to_owned();
            Ok(Obj::<LcnfCode>::let_(aux_decl, Obj::<LcnfCode>::return_(aux_fv)))
        })?;
        Ok(self.update_fun_decl(decl.borrow(), d_ty, Obj::array_of(all_params.into_iter()), new_val))
    }

    fn infer_let_value_type<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> SimpR<Obj<Expr>> {
        match v.view() {
            LcnfLetValueView::Erased => Ok(self.overlay.erased_expr(rt)?),
            LcnfLetValueView::Lit(l) => match l.value().view() {
                LcnfLitValueView::Nat(_) => Ok(self.overlay.nat_expr(rt)?),
                _ => {
                    let Some(e) = let_value_to_expr(rt, v)? else {
                        return Err(SimpErr::BailToLean);
                    };
                    self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                        unwrap_est(lean_rt::calls::lcnf_infer_type(rt, e, cc, cs, coc, cos, Erased)?)
                    })
                }
            },
            LcnfLetValueView::Fvar(f) => {
                let Some(f_ty) = self.overlay.get_type(f.fvar_id()) else {
                    return Err(SimpErr::BailToLean);
                };
                if f.args().len() == 0 {
                    return Ok(f_ty);
                }
                let args: SmallVec<[Obj<LcnfArg>; 8]> = f.args().iter().map(|a| a.to_owned()).collect();
                Ok(self.infer_app_type_lean(rt, f_ty, &args)?)
            }
            LcnfLetValueView::Const(_) => {
                let Some(e) = let_value_to_expr(rt, v)? else {
                    return Err(SimpErr::BailToLean);
                };
                self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                    unwrap_est(lean_rt::calls::lcnf_infer_type(rt, e, cc, cs, coc, cos, Erased)?)
                })
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    fn mk_aux_fun_decl<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        params: Obj<Array<LcnfParam>>,
        code: Obj<LcnfCode>,
        prefix: Obj<Name>,
    ) -> SimpR<Obj<LcnfFunDecl>> {
        let code_ty = self.code_infer_type_lean(rt, code.borrow())?;
        let ty = if params.borrow().len() == 0 {
            code_ty
        } else {
            self.mk_forall_params_lean(rt, params.borrow(), code_ty.borrow())?
        };
        let bn = self.overlay.mk_fresh_binder_name(prefix);
        Ok(self.overlay.mk_fun_decl(bn, ty, params, code))
    }

    // ---- Code.bind (for inlineApp?) ----

    fn code_bind_single_exit<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        f: &mut impl FnMut(&mut Self, &mut Rt<MetaHost<C>>, Obj<FVarId>) -> SimpR<Obj<LcnfCode>>,
    ) -> SimpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let nk = self.code_bind_single_exit(rt, c.k(), f)?;
                Ok(Obj::<LcnfCode>::let_(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Fun(c) => {
                let nk = self.code_bind_single_exit(rt, c.k(), f)?;
                Ok(Obj::<LcnfCode>::fun(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 4]> = SmallVec::with_capacity(alts.len());
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let nk = self.code_bind_single_exit(rt, a.code(), f)?;
                            nalts.push(Obj::<LcnfAlt>::alt(
                                a.ctor_name().to_owned(),
                                a.params().to_owned(),
                                nk,
                            ));
                        }
                        LcnfAltView::Default(a) => {
                            let nk = self.code_bind_single_exit(rt, a.code(), f)?;
                            nalts.push(Obj::<LcnfAlt>::default(nk));
                        }
                        LcnfAltView::CtorAlt(a) => {
                            let nk = self.code_bind_single_exit(rt, a.code(), f)?;
                            nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                        }
                    }
                }
                let nalts_arr = Obj::array_of(nalts.into_iter());
                let res_ty = self.mk_cases_result_type_lean(rt, nalts_arr.borrow())?;
                Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                    cs.type_name().to_owned(),
                    res_ty,
                    cs.discr().to_owned(),
                    nalts_arr,
                )))
            }
            LcnfCodeView::Return(r) => f(self, rt, r.fvar_id().to_owned()),
            _ => Err(SimpErr::BailToLean),
        }
    }

    fn code_bind_to_jmp<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        jp_fv: Ref<'_, FVarId>,
        bound_jps: &mut FVarSet,
    ) -> SimpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let nk = self.code_bind_to_jmp(rt, c.k(), jp_fv, bound_jps)?;
                Ok(Obj::<LcnfCode>::let_(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Fun(c) => {
                let nk = self.code_bind_to_jmp(rt, c.k(), jp_fv, bound_jps)?;
                Ok(Obj::<LcnfCode>::fun(c.decl().to_owned(), nk))
            }
            LcnfCodeView::Jp(c) => {
                let fd = c.decl();
                let nval = self.code_bind_to_jmp(rt, fd.value(), jp_fv, bound_jps)?;
                let nval_ty = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                    unwrap_est(lean_rt::calls::lcnf_code_infer_type(rt, 0, nval.clone(), cc, cs, coc, cos, Erased)?)
                })?;
                let nty = if fd.params().len() == 0 {
                    nval_ty
                } else {
                    let ps = fd.params().to_owned();
                    self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                        unwrap_est(lean_rt::calls::lcnf_mk_forall_params(rt, 0, ps, nval_ty.borrow(), cc, cs, coc, cos, Erased)?)
                    })?
                };
                let nfd = self.update_fun_decl(fd, nty, fd.params().to_owned(), nval);
                bound_jps.insert(fd.fvar_id());
                let nk = self.code_bind_to_jmp(rt, c.k(), jp_fv, bound_jps)?;
                Ok(Obj::<LcnfCode>::jp(nfd, nk))
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                if alts.len() == 0 {
                    return Err(SimpErr::BailToLean);
                }
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let nk = self.code_bind_to_jmp(rt, a.code(), jp_fv, bound_jps)?;
                            nalts.push(Obj::<LcnfAlt>::alt(
                                a.ctor_name().to_owned(),
                                a.params().to_owned(),
                                nk,
                            ));
                        }
                        LcnfAltView::Default(a) => {
                            let nk = self.code_bind_to_jmp(rt, a.code(), jp_fv, bound_jps)?;
                            nalts.push(Obj::<LcnfAlt>::default(nk));
                        }
                        LcnfAltView::CtorAlt(a) => {
                            let nk = self.code_bind_to_jmp(rt, a.code(), jp_fv, bound_jps)?;
                            nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                        }
                    }
                }
                let nalts_arr = Obj::array_of(nalts.into_iter());
                let res_ty = self.mk_cases_result_type_lean(rt, nalts_arr.borrow())?;
                Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                    cs.type_name().to_owned(),
                    res_ty,
                    cs.discr().to_owned(),
                    nalts_arr,
                )))
            }
            LcnfCodeView::Return(r) => Ok(Obj::<LcnfCode>::jmp(
                jp_fv.to_owned(),
                Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(r.fvar_id().to_owned()))),
            )),
            LcnfCodeView::Jmp(j) => {
                if !bound_jps.contains(j.fvar_id()) {
                    return Err(SimpErr::BailToLean);
                }
                Ok(code.to_owned())
            }
            LcnfCodeView::Unreach(u) => {
                let aux_p = self.overlay.mk_aux_param(u.type_().to_owned(), false);
                let jmp_code = Obj::<LcnfCode>::jmp(
                    jp_fv.to_owned(),
                    Obj::array_of(std::iter::once(Obj::<LcnfArg>::fvar(aux_p.borrow().fvar_id().to_owned()))),
                );
                let new_ty = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                    unwrap_est(lean_rt::calls::lcnf_code_infer_type(rt, 0, jmp_code, cc, cs, coc, cos, Erased)?)
                })?;
                self.overlay.erase_param_id(aux_p.borrow().fvar_id());
                Ok(Obj::<LcnfCode>::unreach(new_ty))
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    // ---- specializePartialApp & inlineApp? ----

    fn specialize_partial_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        info: &InlineCandidate,
    ) -> SimpR<Obj<LcnfFunDecl>> {
        let mut sub: FVarMap<Obj<LcnfArg>> = FVarMap::new();
        let params = info.params.borrow();
        let args = info.args.borrow();
        for i in 0..args.len() {
            sub.insert(
                params.get(i).unwrap().fvar_id().to_owned(),
                args.get(i).unwrap().to_owned(),
            );
        }
        let mut params_new: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(params.len() - args.len());
        for i in args.len()..params.len() {
            let p = params.get(i).unwrap();
            let nty = self.intr_expr_go(rt, &sub, p.type_())?;
            let np = self.overlay.mk_aux_param(nty, false);
            sub.insert(p.fvar_id().to_owned(), Obj::<LcnfArg>::fvar(np.borrow().fvar_id().to_owned()));
            params_new.push(np);
        }
        let code = self.intr_code(rt, &mut sub, info.value.borrow())?;
        self.update_fun_decl_info(code.borrow(), false);
        self.mk_aux_fun_decl(rt, Obj::array_of(params_new.into_iter()), code, self.overlay.name_f.clone())
    }

    fn inline_app<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        let_decl: Ref<'_, LcnfLetDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> SimpR<Option<Obj<LcnfCode>>> {
        let Some(info) = self.inline_candidate(rt, let_decl.value())? else {
            return Ok(None);
        };
        let inlined_const: Option<(Obj<Name>, Option<u64>)> =
            if let LcnfLetValueView::Const(c) = let_decl.value().view() {
                let dn = c.decl_name();
                let prev = self.inline_stack_occs.get(dn).copied();
                let num_occs = prev.unwrap_or(0) + 1;
                if info.recursive {
                    let decl_opt = if self.phase == 0 {
                        env::compiler::lookup_base_decl_in_env(rt, self.env.borrow(), dn)?
                    } else {
                        env::compiler::lookup_mono_decl_in_env(rt, self.env.borrow(), dn)?
                    };
                    let is_if_reduce = decl_opt
                        .and_then(|o| {
                            o.borrow().get().and_then(|d| {
                                d.inline_attr()
                                    .get()
                                    .map(|k| matches!(k.view(), LcnfInlineAttributeKindView::InlineIfReduce))
                            })
                        })
                        .unwrap_or(false);
                    if is_if_reduce && num_occs > self.max_rec_inline_if_reduce {
                        return Err(SimpErr::BailToLean);
                    }
                }
                self.inline_stack_occs.insert(dn.to_owned(), num_occs);
                Some((dn.to_owned(), prev))
            } else {
                None
            };

        let res = (|| -> SimpR<Obj<LcnfCode>> {
            let fvar_id = let_decl.fvar_id();
            let num_args = info.args.borrow().len();
            let arity = info.params.borrow().len();
            if num_args < arity {
                let fun_decl = self.specialize_partial_app(rt, &info)?;
                self.add_fvar_subst(fvar_id, fun_decl.borrow().fvar_id());
                self.mark_simplified();
                let next_code = Obj::<LcnfCode>::fun(fun_decl, k.to_owned());
                return self.simp_code(rt, next_code.borrow());
            }
            let head_args: SmallVec<[Obj<LcnfArg>; 8]> =
                (0..arity).map(|i| info.args.borrow().get(i).unwrap().to_owned()).collect();
            let code = self.beta_reduce(rt, info.params.borrow(), info.value.borrow(), &head_args, false)?;
            if code_is_return_of(k, fvar_id) && num_args == arity {
                self.mark_simplified();
                return self.simp_code(rt, code.borrow());
            }
            let code = self.simp_code(rt, code.borrow())?;
            let simp_k = |this: &mut Self, rt: &mut Rt<MetaHost<C>>, result: Obj<FVarId>| -> SimpR<Obj<LcnfCode>> {
                if num_args > arity {
                    let tail_args: SmallVec<[Obj<LcnfArg>; 8]> = (arity..num_args)
                        .map(|i| info.args.borrow().get(i).unwrap().to_owned())
                        .collect();
                    let lv = Obj::<LcnfLetValue>::fvar(result, Obj::array_of(tail_args.into_iter()));
                    let ty = this.infer_let_value_type(rt, lv.borrow())?;
                    let bn = this.overlay.mk_fresh_binder_name(this.overlay.name_x.clone());
                    let decl = this.overlay.mk_let_decl(bn, ty, lv);
                    this.add_fvar_subst(fvar_id, decl.borrow().fvar_id());
                    let next_code = Obj::<LcnfCode>::let_(decl, k.to_owned());
                    this.simp_code(rt, next_code.borrow())
                } else {
                    this.add_fvar_subst(fvar_id, result.borrow());
                    this.simp_code(rt, k)
                }
            };
            self.mark_simplified();
            if one_exit_point_quick(code.borrow()) {
                self.code_bind_single_exit(rt, code.borrow(), &mut |this, rt, fv| {
                    this.used.insert(fv.borrow());
                    simp_k(this, rt, fv)
                })
            } else {
                let f_ty = info.f_type.clone();
                let expected_ty = self.infer_app_type_lean(rt, f_ty, &head_args)?;
                let hb = terms::head_beta(rt, expected_ty.clone())?;
                if matches!(hb.borrow().view(rt)?, ExprView::ForallE(_)) {
                    let aux_fun = self.mk_aux_fun_decl(rt, Obj::array_of(std::iter::empty()), code, self.overlay.name_f.clone())?;
                    let aux_fun = self.fun_decl_eta_expand_lean(rt, aux_fun)?;
                    let aux_fv = aux_fun.borrow().fvar_id().to_owned();
                    let nk = simp_k(self, rt, aux_fv)?;
                    Ok(self.attach_code_decls(rt, &[Obj::<LcnfCodeDecl>::fun(aux_fun)], nk)?)
                } else {
                    let jp_param = self.overlay.mk_aux_param(expected_ty, false);
                    let jp_p_fv = jp_param.borrow().fvar_id().to_owned();
                    let jp_val = simp_k(self, rt, jp_p_fv)?;
                    let jp_decl = self.mk_aux_fun_decl(
                        rt,
                        Obj::array_of(std::iter::once(jp_param)),
                        jp_val,
                        self.overlay.name_jp.clone(),
                    )?;
                    let jp_fv = jp_decl.borrow().fvar_id().to_owned();
                    let mut bound_jps = FVarSet::new();
                    let bound_code = self.code_bind_to_jmp(rt, code.borrow(), jp_fv.borrow(), &mut bound_jps)?;
                    self.has_jp = true;
                    Ok(Obj::<LcnfCode>::jp(jp_decl, bound_code))
                }
            }
        })();

        if let Some((dn, prev)) = inlined_const {
            match prev {
                Some(v) => {
                    self.inline_stack_occs.insert(dn, v);
                }
                None => {
                    self.inline_stack_occs.remove(dn.borrow());
                }
            }
        }
        res.map(Some)
    }

    // ---- inlineProjInst? (fully in-overlay) ----

    fn follow_proj_chain_to_const(
        &self,
        start: Ref<'_, FVarId>,
        projs: &mut SmallVec<[usize; 4]>,
    ) -> Option<(Obj<Name>, Obj<List<Level>>, Obj<Array<LcnfArg>>)> {
        let mut cur = start;
        loop {
            let d = self.overlay.find_let(cur)?;
            match d.value().view() {
                LcnfLetValueView::Proj(p) => {
                    let idx = p.idx().to_machine::<usize>()?;
                    projs.push(idx);
                    cur = p.struct_();
                }
                LcnfLetValueView::Const(c) => {
                    return Some((c.decl_name().to_owned(), c.us().to_owned(), c.args().to_owned()));
                }
                _ => return None,
            }
        }
    }

    fn inline_proj_inst<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        e: Ref<'_, LcnfLetValue>,
    ) -> SimpR<Option<(Vec<Obj<LcnfCodeDecl>>, Obj<FVarId>)>> {
        let LcnfLetValueView::Proj(p) = e.view() else {
            return Ok(None);
        };
        let Some(idx_u) = p.idx().to_machine::<usize>() else {
            return Err(SimpErr::BailToLean);
        };
        let s_ty = {
            let Some(d0) = self.overlay.find_let(p.struct_()) else {
                return Ok(None);
            };
            let mut cur = p.struct_();
            let mut reaches_const = false;
            for _ in 0..64 {
                let Some(d) = self.overlay.find_let(cur) else {
                    break;
                };
                match d.value().view() {
                    LcnfLetValueView::Proj(pp) => cur = pp.struct_(),
                    LcnfLetValueView::Const(_) => {
                        reaches_const = true;
                        break;
                    }
                    _ => break,
                }
            }
            if !reaches_const {
                return Ok(None);
            }
            d0.type_().to_owned()
        };
        let Some(s_head_const) = expr_head_const_lean(rt, s_ty.borrow())? else {
            return Ok(None);
        };
        let Some(is_cls) = env::is_class_in_env(rt, self.env.borrow(), s_head_const.borrow())? else {
            return Err(SimpErr::BailToLean);
        };
        if !is_cls {
            return Ok(None);
        }
        let checked_env = Env::resolve(rt, self.env.borrow())?;
        let e_cls_opt = if self.phase == 0 {
            proj_field_is_class_fast(
                rt,
                checked_env,
                self.env.borrow(),
                s_ty.borrow(),
                s_head_const.borrow(),
                idx_u,
            )?
        } else {
            None
        };
        if let Some(e_cls) = e_cls_opt {
            if e_cls {
                return Ok(None);
            }
        } else {
            let Some(e_ty) = infer_proj_type_native(rt, checked_env, s_ty.borrow(), idx_u, self.phase != 0)? else {
                return Err(SimpErr::BailToLean);
            };
            if let Some(e_head) = rt.elab().m.st_ref().head_const(e_ty) {
                let e_head_lean = syntax::lean_name_owned(&mut rt.host, e_head);
                let Some(e_cls) = env::is_class_in_env(rt, self.env.borrow(), e_head_lean.borrow())? else {
                    return Err(SimpErr::BailToLean);
                };
                if e_cls {
                    return Ok(None);
                }
            }
        }
        let mut projs: SmallVec<[usize; 4]> = smallvec::smallvec![idx_u];
        let mut cur_fv = p.struct_().to_owned();
        let mut decls: Vec<Obj<LcnfCodeDecl>> = Vec::new();
        let erase_decls = |this: &mut Self, code: Option<Ref<'_, LcnfCode>>, ds: &[Obj<LcnfCodeDecl>]| {
            if let Some(c) = code {
                this.overlay.erase_code(c);
            }
            for d in ds {
                match d.borrow().view() {
                    LcnfCodeDeclView::Let(x) => this.overlay.erase_let_id(x.decl().fvar_id()),
                    LcnfCodeDeclView::Fun(x) => this.overlay.erase_fun_decl(x.decl(), true),
                    LcnfCodeDeclView::Jp(x) => this.overlay.erase_fun_decl(x.decl(), true),
                    _ => {}
                }
            }
        };
        loop {
            let Some((decl_name, us, args)) = self.follow_proj_chain_to_const(cur_fv.borrow(), &mut projs) else {
                erase_decls(self, None, &decls);
                return Ok(None);
            };
            match env::ctor_num_params_in_env(rt, self.env.borrow(), decl_name.borrow())? {
                Some(Some(num_params)) => {
                    let Some(proj_i) = projs.pop() else {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    };
                    let arg_idx = num_params + proj_i;
                    if arg_idx >= args.borrow().len() {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    }
                    let next_fv = match args.borrow().get(arg_idx).unwrap().view() {
                        LcnfArgView::Fvar(fv) => fv.fvar_id().to_owned(),
                        LcnfArgView::Erased | LcnfArgView::Type(_) => {
                            let aux = self.overlay.mk_let_decl_erased(rt)?;
                            let fv = aux.borrow().fvar_id().to_owned();
                            decls.push(Obj::<LcnfCodeDecl>::let_(aux));
                            fv
                        }
                    };
                    if projs.is_empty() {
                        return Ok(Some((decls, next_fv)));
                    }
                    cur_fv = next_fv;
                }
                Some(None) => {
                    let decl_opt = if self.phase == 0 {
                        env::compiler::lookup_base_decl_in_env(rt, self.env.borrow(), decl_name.borrow())?
                    } else {
                        env::compiler::lookup_mono_decl_in_env(rt, self.env.borrow(), decl_name.borrow())?
                    };
                    let Some(decl_opt) = decl_opt else {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    };
                    let Some(decl) = decl_opt.borrow().get() else {
                        erase_decls(self, None, &decls);
                        return Ok(None);
                    };
                    let LcnfDeclValueView::Code(code_wrap) = decl.value().view() else {
                        erase_decls(self, None, &decls);
                        return Ok(None);
                    };
                    let sig = decl.to_signature();
                    if decl.recursive() || sig.params().len() != args.borrow().len() {
                        erase_decls(self, None, &decls);
                        return Ok(None);
                    }
                    // Scan the straight-line spine before any level instantiation or beta-reduction.
                    enum Spine<'a> {
                        Let(Ref<'a, LcnfLetDecl>),
                        Fun(Ref<'a, LcnfFunDecl>),
                    }
                    let mut spine: SmallVec<[Spine<'_>; 32]> = SmallVec::new();
                    let mut code_cur = code_wrap.code();
                    let ret_fv = loop {
                        match code_cur.view() {
                            LcnfCodeView::Let(x) => {
                                spine.push(Spine::Let(x.decl()));
                                code_cur = x.k();
                            }
                            LcnfCodeView::Fun(x) => {
                                spine.push(Spine::Fun(x.decl()));
                                code_cur = x.k();
                            }
                            LcnfCodeView::Return(r) => break Some(r.fvar_id()),
                            _ => break None,
                        }
                    };
                    let Some(mut raw_fv) = ret_fv else {
                        erase_decls(self, None, &decls);
                        return Ok(None);
                    };
                    let mut spine_map: FVarMap<usize> = FVarMap::new();
                    for (j, sp) in spine.iter().enumerate() {
                        let fv = match *sp {
                            Spine::Let(d) => d.fvar_id(),
                            Spine::Fun(d) => d.fvar_id(),
                        };
                        spine_map.insert(fv.to_owned(), j);
                    }
                    // Follow projections directly on the raw spine before materializing anything.
                    while !projs.is_empty() {
                        let Some(&j) = spine_map.get(raw_fv) else {
                            break;
                        };
                        match spine[j] {
                            Spine::Let(ld) => match ld.value().view() {
                                LcnfLetValueView::Proj(pp) => {
                                    let Some(pidx) = pp.idx().to_machine::<usize>() else {
                                        erase_decls(self, None, &decls);
                                        return Err(SimpErr::BailToLean);
                                    };
                                    projs.push(pidx);
                                    raw_fv = pp.struct_();
                                }
                                LcnfLetValueView::Const(c) => {
                                    match env::ctor_num_params_in_env(rt, self.env.borrow(), c.decl_name())? {
                                        Some(Some(num_params)) => {
                                            let Some(proj_i) = projs.pop() else {
                                                erase_decls(self, None, &decls);
                                                return Err(SimpErr::BailToLean);
                                            };
                                            let arg_idx = num_params + proj_i;
                                            if arg_idx >= c.args().len() {
                                                erase_decls(self, None, &decls);
                                                return Err(SimpErr::BailToLean);
                                            }
                                            match c.args().get(arg_idx).unwrap().view() {
                                                LcnfArgView::Fvar(fv) => {
                                                    raw_fv = fv.fvar_id();
                                                }
                                                LcnfArgView::Erased | LcnfArgView::Type(_) => {
                                                    if projs.is_empty() {
                                                        let aux = self.overlay.mk_let_decl_erased(rt)?;
                                                        let fv = aux.borrow().fvar_id().to_owned();
                                                        decls.push(Obj::<LcnfCodeDecl>::let_(aux));
                                                        return Ok(Some((decls, fv)));
                                                    } else {
                                                        erase_decls(self, None, &decls);
                                                        return Ok(None);
                                                    }
                                                }
                                            }
                                        }
                                        Some(None) => break,
                                        None => {
                                            erase_decls(self, None, &decls);
                                            return Err(SimpErr::BailToLean);
                                        }
                                    }
                                }
                                _ => {
                                    erase_decls(self, None, &decls);
                                    return Ok(None);
                                }
                            },
                            Spine::Fun(_) => {
                                erase_decls(self, None, &decls);
                                return Ok(None);
                            }
                        }
                    }
                    // Short-circuit if raw_fv is directly one of `decl`'s parameters.
                    let mut param_hit: Option<usize> = None;
                    for (pi, p) in sig.params().iter().enumerate() {
                        let pfv = p.fvar_id();
                        if pfv.same(raw_fv) || lean_rt::name::eq(pfv, raw_fv) {
                            param_hit = Some(pi);
                            break;
                        }
                    }
                    if let Some(pi) = param_hit {
                        match args.borrow().get(pi).unwrap().view() {
                            LcnfArgView::Fvar(fv) => {
                                let next_fv = fv.fvar_id().to_owned();
                                if projs.is_empty() {
                                    return Ok(Some((decls, next_fv)));
                                }
                                cur_fv = next_fv;
                                continue;
                            }
                            LcnfArgView::Erased | LcnfArgView::Type(_) => {
                                if projs.is_empty() {
                                    let aux = self.overlay.mk_let_decl_erased(rt)?;
                                    let fv = aux.borrow().fvar_id().to_owned();
                                    decls.push(Obj::<LcnfCodeDecl>::let_(aux));
                                    return Ok(Some((decls, fv)));
                                } else {
                                    erase_decls(self, None, &decls);
                                    return Ok(None);
                                }
                            }
                        }
                    }
                    // Backward-slice `spine[..=target_idx]` from `raw_fv` so dead instance fields
                    // are never level-instantiated, internalized, or inserted into the overlay.
                    let Some(&target_idx) = spine_map.get(raw_fv) else {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    };
                    let mut needed: SmallVec<[bool; 64]> = smallvec::smallvec![false; target_idx + 1];
                    let mut live = FVarSet::new();
                    live.insert(raw_fv);
                    for j in (0..=target_idx).rev() {
                        let fv_j = match spine[j] {
                            Spine::Let(d) => d.fvar_id(),
                            Spine::Fun(d) => d.fvar_id(),
                        };
                        if !live.contains(fv_j) {
                            continue;
                        }
                        needed[j] = true;
                        match spine[j] {
                            Spine::Let(d) => self.collect_fvars_let_decl(rt, &mut live, d)?,
                            Spine::Fun(d) => self.collect_fvars_fun_decl(rt, &mut live, d)?,
                        }
                    }
                    let has_levels = us.borrow().uncons().is_some() && sig.level_params().uncons().is_some();
                    let lps = sig.level_params();
                    let mut sub = std::mem::take(&mut self.intr_sub);
                    sub.clear();
                    for (p, a) in sig.params().iter().zip(args.borrow().iter()) {
                        sub.insert(p.fvar_id().to_owned(), a.to_owned());
                    }
                    let mut memo = std::mem::take(&mut self.expr_memo);
                    memo.clear();
                    let mut inst_keep: SmallVec<[lean_rt::obj::Obj; 8]> = SmallVec::new();
                    let mat_res: R<()> = (|| {
                        for j in 0..=target_idx {
                            if !needed[j] {
                                continue;
                            }
                            match spine[j] {
                                Spine::Let(ld) => {
                                    let new_ld = if has_levels {
                                        let ty = terms::levels::instantiate_list::<C, false>(rt, ld.type_(), lps, us.borrow())?;
                                        let val = instantiate_pure_let_value_levels(rt, ld.value(), lps, us.borrow())?;
                                        let inst_ld = Obj::<LcnfLetDecl>::new(
                                            ld.fvar_id().to_owned(),
                                            ld.binder_name().to_owned(),
                                            ty,
                                            val,
                                        );
                                        let r = self.intr_let_decl(rt, &mut sub, &mut memo, inst_ld.borrow())?;
                                        inst_keep.push(inst_ld.erase());
                                        r
                                    } else {
                                        self.intr_let_decl(rt, &mut sub, &mut memo, ld)?
                                    };
                                    match new_ld.borrow().value().view() {
                                        LcnfLetValueView::Const(x) => {
                                            for a in x.args().iter() {
                                                self.add_arg_occ(a);
                                            }
                                        }
                                        LcnfLetValueView::Fvar(x) => {
                                            if let Some(fd) = self.overlay.find_fun_decl_prime(x.fvar_id()) {
                                                self.add_fun_occ(fd.borrow().fvar_id());
                                                for a in x.args().iter() {
                                                    self.add_arg_occ(a);
                                                }
                                            }
                                        }
                                        _ => {}
                                    }
                                    decls.push(Obj::<LcnfCodeDecl>::let_(new_ld));
                                }
                                Spine::Fun(fd) => {
                                    let new_fd = if has_levels {
                                        let inst_fd = instantiate_pure_fun_decl_levels(rt, fd, lps, us.borrow())?;
                                        let r = self.intr_fun_decl(rt, &mut sub, &mut memo, inst_fd.borrow())?;
                                        inst_keep.push(inst_fd.erase());
                                        r
                                    } else {
                                        self.intr_fun_decl(rt, &mut sub, &mut memo, fd)?
                                    };
                                    self.fun_decl_info.insert(
                                        new_fd.borrow().fvar_id().to_owned(),
                                        FunDeclInfo::MustInline,
                                    );
                                    self.update_fun_decl_info(new_fd.borrow().value(), true);
                                    decls.push(Obj::<LcnfCodeDecl>::fun(new_fd));
                                }
                            }
                        }
                        Ok(())
                    })();
                    let mapped = sub.get(raw_fv).cloned();
                    self.intr_sub = sub;
                    memo.clear();
                    self.expr_memo = memo;
                    drop(inst_keep);
                    mat_res?;
                    let Some(mapped_arg) = mapped else {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    };
                    let LcnfArgView::Fvar(fv) = mapped_arg.borrow().view() else {
                        erase_decls(self, None, &decls);
                        return Err(SimpErr::BailToLean);
                    };
                    let next_fv = fv.fvar_id().to_owned();
                    if projs.is_empty() {
                        return Ok(Some((decls, next_fv)));
                    }
                    cur_fv = next_fv;
                }
                None => {
                    erase_decls(self, None, &decls);
                    return Err(SimpErr::BailToLean);
                }
            }
        }
    }

    // ---- inlineJp? ----

    fn inline_jp<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        fv: Ref<'_, FVarId>,
        args: Ref<'_, Array<LcnfArg>>,
    ) -> SimpR<Option<Obj<LcnfCode>>> {
        let Some(fd) = self.overlay.find_fun(fv).map(|d| d.to_owned()) else {
            return Ok(None);
        };
        if !self.should_inline_local(fd.borrow()) {
            return Ok(None);
        }
        self.mark_simplified();
        let arg_vec: SmallVec<[Obj<LcnfArg>; 8]> = args.iter().map(|a| a.to_owned()).collect();
        let code = self.beta_reduce(rt, fd.borrow().params(), fd.borrow().value(), &arg_vec, false)?;
        Ok(Some(code))
    }

    // ---- simpCasesOnCtor? & addDefaultAlt ----

    fn simp_cases_on_ctor<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        cases: Ref<'_, LcnfCases>,
    ) -> SimpR<Option<Obj<LcnfCode>>> {
        let Some(discr) = self.norm_fvar(cases.discr()).map(|d| d.to_owned()) else {
            return Ok(Some(self.overlay.mk_return_erased(rt)?));
        };
        let Some(ctor_info) = self.find_ctor(rt, discr.borrow())? else {
            return Ok(None);
        };
        let ctor_name = ctor_info.ctor_name();
        let Some(ctor_val_opt) = env::ctor_val_obj_in_env(rt, self.env.borrow(), ctor_name.borrow())? else {
            return Err(SimpErr::BailToLean);
        };
        let Some(ctor_val) = ctor_val_opt else {
            return Ok(None);
        };
        let induct = ctor_val.borrow().induct();
        if !(cases.type_name().same(induct) || lean_rt::name::eq(cases.type_name(), induct)) {
            return Ok(None);
        }
        let alts = cases.alts();
        let mut match_idx: Option<usize> = None;
        let mut default_idx: Option<usize> = None;
        for (i, alt) in alts.iter().enumerate() {
            match alt.view() {
                LcnfAltView::Alt(a) => {
                    if a.ctor_name().same(ctor_name.borrow()) || lean_rt::name::eq(a.ctor_name(), ctor_name.borrow()) {
                        match_idx = Some(i);
                        break;
                    }
                }
                LcnfAltView::Default(_) => {
                    if default_idx.is_none() {
                        default_idx = Some(i);
                    }
                }
                _ => {}
            }
        }
        let Some(sel_idx) = match_idx.or(default_idx) else {
            return Err(SimpErr::BailToLean);
        };
        for (i, alt) in alts.iter().enumerate() {
            if i == sel_idx {
                continue;
            }
            match alt.view() {
                LcnfAltView::Alt(a) => {
                    self.overlay.erase_params(a.params());
                    self.overlay.erase_code(a.code());
                }
                LcnfAltView::Default(a) => self.overlay.erase_code(a.code()),
                LcnfAltView::CtorAlt(a) => self.overlay.erase_code(a.code()),
            }
        }
        self.mark_simplified();
        let sel_alt = alts.get(sel_idx).unwrap();
        match sel_alt.view() {
            LcnfAltView::Default(a) => Ok(Some(self.simp_code(rt, a.code())?)),
            LcnfAltView::Alt(a) => {
                let params = a.params();
                let k = a.code();
                match ctor_info {
                    RustCtorInfo::Ctor { num_params, args, .. } => {
                        let args_ref = args.borrow();
                        let n_fields = args_ref.len().saturating_sub(num_params);
                        for i in 0..params.len().min(n_fields) {
                            let p = params.get(i).unwrap();
                            let field = args_ref.get(num_params + i).unwrap();
                            self.subst.insert(p.fvar_id().to_owned(), field.to_owned());
                        }
                        let nk = self.simp_code(rt, k)?;
                        self.overlay.erase_params(params);
                        Ok(Some(nk))
                    }
                    RustCtorInfo::NatVal(n) => {
                        if n.borrow().to_machine::<u64>() == Some(0) {
                            return Ok(Some(self.simp_code(rt, k)?));
                        }
                        let Some(nv) = n.borrow().to_machine::<u64>() else {
                            return Err(SimpErr::BailToLean);
                        };
                        let nat_ty = self.overlay.nat_expr(rt)?;
                        let bn = self.overlay.mk_fresh_binder_name(self.overlay.name_x.clone());
                        let lit_val = Obj::<LcnfLetValue>::lit(Obj::<LcnfLitValue>::nat(Obj::of_u64(nv - 1)));
                        let aux_decl = self.overlay.mk_let_decl(bn, nat_ty, lit_val);
                        if params.len() == 0 {
                            return Err(SimpErr::BailToLean);
                        }
                        self.add_fvar_subst(params.get(0).unwrap().fvar_id(), aux_decl.borrow().fvar_id());
                        let nk = self.simp_code(rt, k)?;
                        self.overlay.erase_params(params);
                        Ok(Some(Obj::<LcnfCode>::let_(aux_decl, nk)))
                    }
                }
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    fn add_default_alt<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        alts: SmallVec<[Obj<LcnfAlt>; 8]>,
    ) -> R<SmallVec<[Obj<LcnfAlt>; 8]>> {
        if alts.len() <= 1 || alts.iter().any(|a| matches!(a.borrow().view(), LcnfAltView::Default(_))) {
            return Ok(alts);
        }
        let mut max_idx = 0usize;
        let mut max_occs = 1usize;
        for i in 0..alts.len() {
            let code_i = match alts[i].borrow().view() {
                LcnfAltView::Alt(a) => a.code(),
                LcnfAltView::Default(a) => a.code(),
                LcnfAltView::CtorAlt(a) => a.code(),
            };
            let mut occs = 1usize;
            for j in (i + 1)..alts.len() {
                let code_j = match alts[j].borrow().view() {
                    LcnfAltView::Alt(a) => a.code(),
                    LcnfAltView::Default(a) => a.code(),
                    LcnfAltView::CtorAlt(a) => a.code(),
                };
                if code_alpha_eqv(rt, code_j, code_i)? {
                    occs += 1;
                }
            }
            if occs > max_occs {
                max_occs = occs;
                max_idx = i;
            }
        }
        if max_occs == 1 {
            return Ok(alts);
        }
        self.mark_simplified();
        let max_code = match alts[max_idx].borrow().view() {
            LcnfAltView::Alt(a) => a.code().to_owned(),
            LcnfAltView::Default(a) => a.code().to_owned(),
            LcnfAltView::CtorAlt(a) => a.code().to_owned(),
        };
        let mut alts_new: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
        let mut first = true;
        for alt in alts {
            let k = match alt.borrow().view() {
                LcnfAltView::Alt(a) => a.code().to_owned(),
                LcnfAltView::Default(a) => a.code().to_owned(),
                LcnfAltView::CtorAlt(a) => a.code().to_owned(),
            };
            if code_alpha_eqv(rt, k.borrow(), max_code.borrow())? {
                if let LcnfAltView::Alt(a) = alt.borrow().view() {
                    self.overlay.erase_params(a.params());
                    if !first {
                        self.overlay.erase_code(a.code());
                    }
                    first = false;
                }
            } else {
                alts_new.push(alt);
            }
        }
        alts_new.push(Obj::<LcnfAlt>::default(max_code));
        Ok(alts_new)
    }

    // ---- Main mutual recursive simpFunDecl & simp ----


    fn simp_fun_or_jp<C: Core>(
        &mut self,
        rt: &mut Rt<MetaHost<C>>,
        code: Ref<'_, LcnfCode>,
        is_fun: bool,
        orig_decl: Ref<'_, LcnfFunDecl>,
        k: Ref<'_, LcnfCode>,
    ) -> SimpR<Obj<LcnfCode>> {
                let mut decl = orig_decl.to_owned();
                let to_be_inlined = self.is_once_or_must_inline(decl.borrow().fvar_id());
                if to_be_inlined {
                    decl = self.norm_fun_decl(rt, decl.borrow())?;
                } else {
                    if is_fun && get_arrow_arity(rt, decl.borrow().type_())? > decl.borrow().params().len() {
                        decl = self.norm_fun_decl(rt, decl.borrow())?;
                        decl = self.fun_decl_eta_expand_lean(rt, decl)?;
                        self.mark_simplified();
                    }
                    decl = self.simp_fun_decl(rt, decl.borrow())?;
                }
                let nk = self.simp_code(rt, k)?;
                if self.used.contains(decl.borrow().fvar_id()) {
                    if to_be_inlined {
                        self.mark_used_fun_decl(rt, decl.borrow())?;
                    }
                    if !is_fun {
                        self.has_jp = true;
                    }
                    if decl.borrow().same(orig_decl) && nk.borrow().same(k) {
                        Ok(code.to_owned())
                    } else if is_fun {
                        Ok(Obj::<LcnfCode>::fun(decl, nk))
                    } else {
                        Ok(Obj::<LcnfCode>::jp(decl, nk))
                    }
                } else {
                    self.overlay.erase_fun_decl(decl.borrow(), true);
                    self.mark_simplified();
                    Ok(nk)
                }
    }

    fn simp_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, decl: Ref<'_, LcnfFunDecl>) -> SimpR<Obj<LcnfFunDecl>> {
        let nty = self.norm_expr(rt, decl.type_())?;
        let nps = self.norm_params(rt, decl.params())?;
        let nval = self.simp_code(rt, decl.value())?;
        Ok(self.update_fun_decl(decl, nty, nps, nval))
    }

    fn simp_code<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, code: Ref<'_, LcnfCode>) -> SimpR<Obj<LcnfCode>> {
        if self.max_rec_depth != 0 && self.rec_depth == self.max_rec_depth {
            return Err(SimpErr::BailToLean);
        }
        self.rec_depth += 1;
        let res = self.simp_code_inner(rt, code);
        self.rec_depth -= 1;
        res
    }

    fn simp_code_inner<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, code: Ref<'_, LcnfCode>) -> SimpR<Obj<LcnfCode>> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let base_decl = c.decl();
                let k = c.k();
                let mut decl = self.norm_let_decl(rt, base_decl)?;
                if !decl.borrow().same(base_decl) && !pure_let_decl_eq(rt, base_decl, decl.borrow())? {
                    self.mark_simplified();
                }
                if let Some(val) = self.simp_value(rt, decl.borrow().value())? {
                    self.mark_simplified();
                    let ty = decl.borrow().type_().to_owned();
                    decl = self.update_let_decl(decl.borrow(), ty, val);
                }
                if is_lc_erased_expr(rt, decl.borrow().type_())?
                    && !matches!(decl.borrow().value().view(), LcnfLetValueView::Erased)
                {
                    self.subst.insert(decl.borrow().fvar_id().to_owned(), Obj::<LcnfArg>::erased());
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    return self.simp_code(rt, k);
                }
                if let LcnfLetValueView::Const(cc) = decl.borrow().value().view()
                    && smap_contains_name(self.folders.borrow(), cc.decl_name())
                    && {
                        match builtin_folder_accepts_const(cc.decl_name()) {
                            None => true,
                            Some(accepts_const) => cc.args().iter().any(|a| {
                                if let LcnfArgView::Fvar(f) = a.view()
                                    && let Some(ld) = self.overlay.find_let(f.fvar_id())
                                {
                                    matches!(ld.value().view(), LcnfLetValueView::Lit(_))
                                        || (accepts_const && matches!(ld.value().view(), LcnfLetValueView::Const(_)))
                                } else {
                                    false
                                }
                            }),
                        }
                    }
                {
                    let d_owned = decl.clone();
                    let folders = self.folders.clone();
                    let folded = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                        unwrap_est(lean_rt::calls::lcnf_apply_folders(
                            rt,
                            d_owned,
                            folders.borrow(),
                            cc,
                            cs,
                            coc,
                            cos,
                            Erased,
                        )?)
                    })?;
                    if let Some(arr) = folded.borrow().get() {
                        self.mark_simplified();
                        let nk = self.simp_code(rt, k)?;
                        let decls: Vec<Obj<LcnfCodeDecl>> = arr.iter().map(|d| d.to_owned()).collect();
                        return Ok(self.attach_code_decls(rt, &decls, nk)?);
                    }
                }
                if let Some(fun_decl) = self.eta_poly_app(rt, decl.borrow())? {
                    let next = Obj::<LcnfCode>::fun(fun_decl, k.to_owned());
                    return self.simp_code(rt, next.borrow());
                }
                if let LcnfLetValueView::Fvar(f) = decl.borrow().value().view()
                    && f.args().len() == 0
                {
                    let target = f.fvar_id().to_owned();
                    self.add_fvar_subst(decl.borrow().fvar_id(), target.borrow());
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    return self.simp_code(rt, k);
                }
                if let Some(inlined) = self.inline_app(rt, decl.borrow(), k)? {
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    return Ok(inlined);
                }
                if let Some((decls, res_fv)) = self.inline_proj_inst(rt, decl.borrow().value())? {
                    self.add_fvar_subst(decl.borrow().fvar_id(), res_fv.borrow());
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    let nk = self.simp_code(rt, k)?;
                    return Ok(self.attach_code_decls(rt, &decls, nk)?);
                }
                let nk = self.simp_code(rt, k)?;
                if self.used.contains(decl.borrow().fvar_id()) {
                    self.mark_used_let_decl(rt, decl.borrow())?;
                    if decl.borrow().same(base_decl) && nk.borrow().same(k) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::let_(decl, nk))
                    }
                } else {
                    self.overlay.erase_let_id(decl.borrow().fvar_id());
                    self.mark_simplified();
                    Ok(nk)
                }
            }
            LcnfCodeView::Fun(c) => self.simp_fun_or_jp(rt, code, true, c.decl(), c.k()),
            LcnfCodeView::Jp(c) => self.simp_fun_or_jp(rt, code, false, c.decl(), c.k()),
            LcnfCodeView::Return(r) => match self.norm_fvar(r.fvar_id()).map(|x| x.to_owned()) {
                None => Ok(self.overlay.mk_return_erased(rt)?),
                Some(fv) => {
                    self.used.insert(fv.borrow());
                    if fv.borrow().same(r.fvar_id()) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::return_(fv))
                    }
                }
            },
            LcnfCodeView::Unreach(u) => {
                let nty = self.norm_expr(rt, u.type_())?;
                if nty.borrow().same(u.type_()) {
                    Ok(code.to_owned())
                } else {
                    Ok(Obj::<LcnfCode>::unreach(nty))
                }
            }
            LcnfCodeView::Jmp(j) => match self.norm_fvar(j.fvar_id()).map(|x| x.to_owned()) {
                None => Ok(self.overlay.mk_return_erased(rt)?),
                Some(fv) => {
                    let nargs = self.norm_args(rt, j.args())?;
                    if let Some(inlined) = self.inline_jp(rt, fv.borrow(), nargs.borrow())? {
                        return self.simp_code(rt, inlined.borrow());
                    }
                    self.used.insert(fv.borrow());
                    for a in nargs.borrow().iter() {
                        self.mark_used_arg(rt, a)?;
                    }
                    if fv.borrow().same(j.fvar_id()) && nargs.borrow().same(j.args()) {
                        Ok(code.to_owned())
                    } else {
                        Ok(Obj::<LcnfCode>::jmp(fv, nargs))
                    }
                }
            },
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                if let Some(res) = self.simp_cases_on_ctor(rt, cs)? {
                    return Ok(res);
                }
                let Some(discr) = self.norm_fvar(cs.discr()).map(|d| d.to_owned()) else {
                    return Ok(self.overlay.mk_return_erased(rt)?);
                };
                let result_ty = self.norm_expr(rt, cs.result_type())?;
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                let mut alts_changed = false;
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Alt(a) => {
                            let k = a.code();
                            let ps = a.params();
                            let mut has_empty_ind = false;
                            if !matches!(k.view(), LcnfCodeView::Unreach(_)) {
                                for p in ps.iter() {
                                    if let Some(head) = expr_head_const_lean(rt, p.type_())? {
                                        let Some(no_ctors) =
                                            env::induct_has_no_ctors_in_env(rt, self.env.borrow(), head.borrow())?
                                        else {
                                            return Err(SimpErr::BailToLean);
                                        };
                                        if no_ctors {
                                            has_empty_ind = true;
                                            break;
                                        }
                                    }
                                }
                            }
                            if has_empty_ind {
                                let ty = self.code_infer_type_lean(rt, k)?;
                                self.overlay.erase_code(k);
                                self.mark_simplified();
                                alts_changed = true;
                                nalts.push(Obj::<LcnfAlt>::alt(
                                    a.ctor_name().to_owned(),
                                    ps.to_owned(),
                                    Obj::<LcnfCode>::unreach(ty),
                                ));
                            } else {
                                let saved = self.push_discr_ctor(rt, discr.borrow(), a.ctor_name(), ps)?;
                                let nk = self.simp_code(rt, k);
                                self.pop_discr_ctor(discr.borrow(), saved);
                                let nk = nk?;
                                if nk.borrow().same(k) {
                                    nalts.push(alt.to_owned());
                                } else {
                                    alts_changed = true;
                                    nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), ps.to_owned(), nk));
                                }
                            }
                        }
                        LcnfAltView::Default(a) => {
                            let nk = self.simp_code(rt, a.code())?;
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                alts_changed = true;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::CtorAlt(_) => return Err(SimpErr::BailToLean),
                    }
                }
                let prev_len = nalts.len();
                let nalts = self.add_default_alt(rt, nalts)?;
                if nalts.len() != prev_len {
                    alts_changed = true;
                }
                if nalts.len() == 1 {
                    match nalts[0].borrow().view() {
                        LcnfAltView::Default(a) => return Ok(a.code().to_owned()),
                        LcnfAltView::Alt(a) => {
                            if !a.params().iter().any(|p| self.used.contains(p.fvar_id())) {
                                self.overlay.erase_params(a.params());
                                self.mark_simplified();
                                return Ok(a.code().to_owned());
                            }
                        }
                        _ => {}
                    }
                }
                if nalts.iter().all(|alt| {
                    let k = match alt.borrow().view() {
                        LcnfAltView::Alt(a) => a.code(),
                        LcnfAltView::Default(a) => a.code(),
                        LcnfAltView::CtorAlt(a) => a.code(),
                    };
                    matches!(k.view(), LcnfCodeView::Unreach(_))
                }) {
                    for alt in &nalts {
                        if let LcnfAltView::Alt(a) = alt.borrow().view() {
                            self.overlay.erase_params(a.params());
                        }
                    }
                    self.mark_simplified();
                    return Ok(Obj::<LcnfCode>::unreach(result_ty));
                }
                self.used.insert(discr.borrow());
                if !alts_changed
                    && result_ty.borrow().same(cs.result_type())
                    && discr.borrow().same(cs.discr())
                {
                    Ok(code.to_owned())
                } else {
                    let nalts_arr = if alts_changed {
                        Obj::array_of(nalts.into_iter())
                    } else {
                        alts.to_owned()
                    };
                    Ok(Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        result_ty,
                        discr,
                        nalts_arr,
                    )))
                }
            }
            _ => Err(SimpErr::BailToLean),
        }
    }

    // ---- Code.applyRenaming ----

    fn apply_renaming_param(&mut self, p: Ref<'_, LcnfParam>) -> Obj<LcnfParam> {
        if let Some(bn) = self.binder_renaming.get(p.fvar_id()).cloned() {
            let np = Obj::<LcnfParam>::new(p.fvar_id().to_owned(), bn, p.type_().to_owned(), p.borrow());
            self.overlay.add_param_update(np.clone());
            np
        } else {
            p.to_owned()
        }
    }

    fn apply_renaming_let(&mut self, d: Ref<'_, LcnfLetDecl>) -> Obj<LcnfLetDecl> {
        if let Some(bn) = self.binder_renaming.get(d.fvar_id()).cloned() {
            let nd = Obj::<LcnfLetDecl>::new(
                d.fvar_id().to_owned(),
                bn,
                d.type_().to_owned(),
                d.value().to_owned(),
            );
            self.overlay.add_let_update(nd.clone());
            nd
        } else {
            d.to_owned()
        }
    }

    fn apply_renaming_fun(&mut self, d: Ref<'_, LcnfFunDecl>) -> Obj<LcnfFunDecl> {
        let new_bn = self.binder_renaming.get(d.fvar_id()).cloned();
        let d_with_bn = if let Some(bn) = new_bn {
            let nd = Obj::<LcnfFunDecl>::new(
                d.fvar_id().to_owned(),
                bn,
                d.params().to_owned(),
                d.type_().to_owned(),
                d.value().to_owned(),
            );
            self.overlay.add_fun_update(nd.clone());
            nd
        } else {
            d.to_owned()
        };
        let nval = self.apply_renaming_code(d_with_bn.borrow().value());
        self.update_fun_decl(
            d_with_bn.borrow(),
            d_with_bn.borrow().type_().to_owned(),
            d_with_bn.borrow().params().to_owned(),
            nval,
        )
    }

    fn apply_renaming_code(&mut self, code: Ref<'_, LcnfCode>) -> Obj<LcnfCode> {
        match code.view() {
            LcnfCodeView::Let(c) => {
                let nd = self.apply_renaming_let(c.decl());
                let nk = self.apply_renaming_code(c.k());
                if nd.borrow().same(c.decl()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::let_(nd, nk)
                }
            }
            LcnfCodeView::Fun(c) => {
                let nd = self.apply_renaming_fun(c.decl());
                let nk = self.apply_renaming_code(c.k());
                if nd.borrow().same(c.decl()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::fun(nd, nk)
                }
            }
            LcnfCodeView::Jp(c) => {
                let nd = self.apply_renaming_fun(c.decl());
                let nk = self.apply_renaming_code(c.k());
                if nd.borrow().same(c.decl()) && nk.borrow().same(c.k()) {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::jp(nd, nk)
                }
            }
            LcnfCodeView::Cases(c) => {
                let cs = c.cases();
                let alts = cs.alts();
                let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                let mut changed = false;
                for alt in alts.iter() {
                    match alt.view() {
                        LcnfAltView::Default(a) => {
                            let nk = self.apply_renaming_code(a.code());
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::default(nk));
                            }
                        }
                        LcnfAltView::Alt(a) => {
                            let mut nps: SmallVec<[Obj<LcnfParam>; 8]> =
                                SmallVec::with_capacity(a.params().len());
                            let mut ps_changed = false;
                            for p in a.params().iter() {
                                let np = self.apply_renaming_param(p);
                                if !np.borrow().same(p) {
                                    ps_changed = true;
                                }
                                nps.push(np);
                            }
                            let nk = self.apply_renaming_code(a.code());
                            if !ps_changed && nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                let nps_arr = if ps_changed {
                                    Obj::array_of(nps.into_iter())
                                } else {
                                    a.params().to_owned()
                                };
                                nalts.push(Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), nps_arr, nk));
                            }
                        }
                        LcnfAltView::CtorAlt(a) => {
                            let nk = self.apply_renaming_code(a.code());
                            if nk.borrow().same(a.code()) {
                                nalts.push(alt.to_owned());
                            } else {
                                changed = true;
                                nalts.push(Obj::<LcnfAlt>::ctor_alt(a.info().to_owned(), nk));
                            }
                        }
                    }
                }
                if !changed {
                    code.to_owned()
                } else {
                    Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        cs.result_type().to_owned(),
                        cs.discr().to_owned(),
                        Obj::array_of(nalts.into_iter()),
                    ))
                }
            }
            _ => code.to_owned(),
        }
    }

    // ---- Fixpoint Decl.simp loop ----

    fn run<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mut decl: Obj<LcnfDecl>) -> SimpR<Obj<LcnfDecl>> {
        loop {
            let code = match decl.borrow().value().view() {
                LcnfDeclValueView::Code(c) => c.code().to_owned(),
                LcnfDeclValueView::Extern(_) => return Ok(decl),
            };
            self.reset_iteration();
            self.update_fun_decl_info(code.borrow(), false);
            let mut new_code = self.simp_code(rt, code.borrow())?;
            if !self.binder_renaming.is_empty() {
                new_code = self.apply_renaming_code(new_code.borrow());
            }
            if self.has_jp && is_jp_cases_candidate(new_code.borrow(), self.small_threshold) {
                let jpc = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                    unwrap_est(lean_rt::calls::lcnf_simp_jp_cases(rt, new_code.clone(), cc, cs, coc, cos, Erased)?)
                })?;
                if let Some(jpc_code) = jpc.borrow().get() {
                    let mut dm = decl.into_mut();
                    dm.set_value(Obj::<LcnfDeclValue>::code(jpc_code.to_owned()));
                    let d_jpc = dm.into_obj();
                    decl = self.flush_and_reload(rt, |rt, cc, cs, coc, cos| {
                        unwrap_est(lean_rt::calls::lcnf_decl_reduce_jp_arity(rt, d_jpc, cc, cs, coc, cos, Erased)?)
                    })?;
                    continue;
                }
            }
            if self.simplified {
                let mut dm = decl.into_mut();
                dm.set_value(Obj::<LcnfDeclValue>::code(new_code));
                decl = dm.into_obj();
            } else {
                return Ok(decl);
            }
        }
    }
}



lean_rt::prim! {
    fn lcnf_decl_simp[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfDeclSimp => (decl, config, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfDecl>> {
        if core_ctx.to_cold().options().has_trace() || c_ctx.phase() > 1 {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        }
        if matches!(decl.borrow().value().view(), LcnfDeclValueView::Extern(_)) {
            return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(decl));
        }
        let Some(small_threshold) = c_ctx.config().small_threshold().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(max_rec_inline_if_reduce) = c_ctx.config().max_rec_inline_if_reduce().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(max_rec_depth) = core_ctx.to_cold().max_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let Some(rec_depth) = core_ctx.curr_rec_depth().to_machine::<u64>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        }
        env::simp_decl_cache_begin(rt, checked_env, c_ctx.phase(), small_threshold)?;
        let orig_c_st = c_st.with_value(rt, |st| st.to_owned());
        let orig_core_st = core_st.with_value(rt, |st| st.to_owned());

        let mut eta_poly = config.borrow().eta_poly();
        let mut inline_partial = config.borrow().inline_partial();
        let inline_defs = config.borrow().inline_defs();
        let implemented_by = config.borrow().implemented_by();
        if eta_poly || inline_partial {
            let tl = lean_rt::calls::lcnf_decl_is_template_like(rt, 0, decl.clone(), core_ctx, core_st, Erased)?;
            match tl.borrow().view() {
                EstOutView::Ok(ok) => {
                    if ok.field0().same(Ref::scalar(1)) {
                        eta_poly = false;
                        inline_partial = false;
                    }
                }
                EstOutView::Error(e) => return Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::error(e.field0().to_owned())),
            }
        }
        if env::lean_states(checked_env.exts()) {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        }
        let folder_ext = lean_rt::calls::lcnf_folder_ext(rt)?;
        let folder_state = env::persistent_state_default_in(
            rt,
            folder_ext.borrow().erase(),
            checked_env,
        )?;
        let Ok(folder_pair) = folder_state.borrow().downcast::<Prod<List<Any>, SMap<Name, Any>>>() else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let folders = folder_pair.snd().to_owned();
        let Some(overlay) = SimpOverlay::from_state(rt, c_st, core_st) else {
            return rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w));
        };
        let mut runner = SimpRunner {
            c_ctx,
            c_st,
            core_ctx,
            core_st,
            env: env_obj,
            folders,
            phase: c_ctx.phase(),
            small_threshold,
            max_rec_inline_if_reduce,
            max_rec_depth,
            rec_depth,
            eta_poly,
            inline_partial,
            inline_defs,
            implemented_by,
            overlay,
            subst: FVarMap::new(),
            used: FVarSet::new(),
            binder_renaming: FVarMap::new(),
            fun_decl_info: FVarMap::new(),
            discr_ctor: FVarMap::new(),
            ctor_discr: Vec::new(),
            inline_stack_occs: FVarMap::new(),
            intr_sub: FVarMap::new(),
            expr_memo: FxHashMap::default(),
            visited_exprs: FxHashSet::default(),
            simplified: false,
            has_jp: false,
        };
        let res = runner.run(rt, decl.clone());
        match res {
            Ok(out_decl) => {
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::ok(out_decl))
            }
            Err(SimpErr::Trap(t)) => Err(t),
            Err(SimpErr::LeanErr(e)) => {
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfDecl>>::error(e))
            }
            Err(SimpErr::BailToLean) => {
                c_st.modify(rt, |_| (orig_c_st, ()))?;
                core_st.modify(rt, |_| (orig_core_st, ()))?;
                rt.fallback_fn((decl, config, c_ctx, c_st, core_ctx, core_st, w))
            }
        }
    }
}


// ---- Native `Lean.Compiler.LCNF.Code.cse` ----

enum CseErr {
    Trap(lean_rt::interp::Trap),
    BailToLean,
}

impl From<lean_rt::interp::Trap> for CseErr {
    #[inline]
    fn from(t: lean_rt::interp::Trap) -> Self { Self::Trap(t) }
}

type CseR<T> = Result<T, CseErr>;

#[inline]
fn is_lc_erased_name(n: Ref<'_, Name>) -> bool {
    matches!(n.view(), NameView::Str(s) if s.pre().is_scalar() && s.str().bytes() == b"lcErased")
}

#[inline]
fn hash_mix(h: u64, v: u64) -> u64 {
    h.wrapping_mul(0x9e3779b97f4a7c15) ^ v.wrapping_add(0x517cc1b727220a95)
}

fn hash_levels<C: Core>(rt: &mut Rt<MetaHost<C>>, mut us: Ref<'_, List<Level>>) -> R<u64> {
    let mut h = 0x123456789abcdefu64;
    while let Some((u, tail)) = us.uncons() {
        h = hash_mix(h, terms::constructors::level_bits(rt, u)?);
        us = tail;
    }
    Ok(h)
}

fn hash_arg_cse<C: Core>(rt: &mut Rt<MetaHost<C>>, a: Ref<'_, LcnfArg>) -> R<u64> {
    match a.view() {
        LcnfArgView::Erased => Ok(0x7001),
        LcnfArgView::Fvar(f) => Ok(hash_mix(0x7002, lean_rt::name::hash(f.fvar_id()))),
        LcnfArgView::Type(t) => {
            let e = t.expr();
            if is_lc_erased_expr(rt, e)? {
                Ok(0x7001)
            } else if let ExprView::Fvar(f) = e.view(rt)? {
                Ok(hash_mix(0x7002, lean_rt::name::hash(f.fvar_id(rt)?)))
            } else {
                // `Expr.hash` is stored in the low 32 bits of `Expr.Data` (canonical under `Expr.eqv`).
                let eh = match e.view(rt)? {
                    ExprView::Bvar(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Fvar(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Mvar(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Sort(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Const(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::App(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Lam(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::ForallE(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::LetE(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Lit(x) => x.data(rt)? & 0xffff_ffff,
                    ExprView::Mdata(x) => x.data_computed(rt)? & 0xffff_ffff,
                    ExprView::Proj(x) => x.data(rt)? & 0xffff_ffff,
                };
                Ok(hash_mix(0x7003, eh))
            }
        }
    }
}

fn hash_lit_cse(v: Ref<'_, LcnfLitValue>) -> u64 {
    match v.view() {
        LcnfLitValueView::Nat(n) => {
            if let Some(u) = n.val().to_machine::<u64>() {
                hash_mix(0x5001, u)
            } else {
                0x5001_ffff
            }
        }
        LcnfLitValueView::Str(s) => {
            let mut h = 0x5002u64;
            for &b in s.val().bytes() {
                h = hash_mix(h, b as u64);
            }
            h
        }
        LcnfLitValueView::Uint8(x) => hash_mix(0x5003, x.val() as u64),
        LcnfLitValueView::Uint16(x) => hash_mix(0x5004, x.val() as u64),
        LcnfLitValueView::Uint32(x) => hash_mix(0x5005, x.val() as u64),
        LcnfLitValueView::Uint64(x) => hash_mix(0x5006, x.val()),
        LcnfLitValueView::Usize(x) => hash_mix(0x5007, x.val()),
    }
}

fn hash_let_value_cse<C: Core>(rt: &mut Rt<MetaHost<C>>, v: Ref<'_, LcnfLetValue>) -> R<u64> {
    match v.view() {
        LcnfLetValueView::Erased => Ok(0x1001),
        LcnfLetValueView::Lit(l) => Ok(hash_lit_cse(l.value())),
        LcnfLetValueView::Proj(p) => {
            let mut h = hash_mix(0x2001, lean_rt::name::hash(p.type_name()));
            h = hash_mix(h, p.idx().to_machine::<u64>().unwrap_or(u64::MAX));
            Ok(hash_mix(h, lean_rt::name::hash(p.struct_())))
        }
        LcnfLetValueView::Const(c) => {
            if c.args().len() == 0 && c.us().uncons().is_none() && is_lc_erased_name(c.decl_name()) {
                return Ok(0x1001);
            }
            let mut h = hash_mix(0x3001, lean_rt::name::hash(c.decl_name()));
            h = hash_mix(h, hash_levels(rt, c.us())?);
            h = hash_mix(h, c.args().len() as u64);
            for a in c.args().iter() {
                h = hash_mix(h, hash_arg_cse(rt, a)?);
            }
            Ok(h)
        }
        LcnfLetValueView::Fvar(f) => {
            let mut h = hash_mix(0x4001, lean_rt::name::hash(f.fvar_id()));
            h = hash_mix(h, f.args().len() as u64);
            for a in f.args().iter() {
                h = hash_mix(h, hash_arg_cse(rt, a)?);
            }
            Ok(h)
        }
        _ => Ok(0x9001),
    }
}

fn args_cse_eq<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: Ref<'_, Array<LcnfArg>>,
    b: Ref<'_, Array<LcnfArg>>,
) -> R<bool> {
    if a.len() != b.len() {
        return Ok(false);
    }
    for i in 0..a.len() {
        let x = a.get(i).unwrap();
        let y = b.get(i).unwrap();
        if x.same(y) {
            continue;
        }
        let eq = match (x.view(), y.view()) {
            (LcnfArgView::Erased, LcnfArgView::Erased) => true,
            (LcnfArgView::Fvar(f1), LcnfArgView::Fvar(f2)) => {
                f1.fvar_id().same(f2.fvar_id()) || lean_rt::name::eq(f1.fvar_id(), f2.fvar_id())
            }
            (LcnfArgView::Erased, LcnfArgView::Type(t)) | (LcnfArgView::Type(t), LcnfArgView::Erased) => {
                is_lc_erased_expr(rt, t.expr())?
            }
            (LcnfArgView::Fvar(f), LcnfArgView::Type(t)) | (LcnfArgView::Type(t), LcnfArgView::Fvar(f)) => {
                matches!(t.expr().view(rt)?, ExprView::Fvar(ef) if lean_rt::name::eq(ef.fvar_id(rt)?, f.fvar_id()))
            }
            (LcnfArgView::Type(t1), LcnfArgView::Type(t2)) => {
                terms::expr_eq(rt, t1.expr(), t2.expr(), true)?
            }
            _ => false,
        };
        if !eq {
            return Ok(false);
        }
    }
    Ok(true)
}

#[inline]
fn nat_eq_cse(a: Ref<'_, Nat>, b: Ref<'_, Nat>) -> bool {
    if a.same(b) {
        return true;
    }
    match (a.to_machine::<u64>(), b.to_machine::<u64>()) {
        (Some(x), Some(y)) => x == y,
        (None, None) => a.big() == b.big(),
        _ => false,
    }
}

fn lit_cse_eq(a: Ref<'_, LcnfLitValue>, b: Ref<'_, LcnfLitValue>) -> bool {
    match (a.view(), b.view()) {
        (LcnfLitValueView::Nat(x), LcnfLitValueView::Nat(y)) => nat_eq_cse(x.val(), y.val()),
        (LcnfLitValueView::Str(x), LcnfLitValueView::Str(y)) => x.val().bytes() == y.val().bytes(),
        (LcnfLitValueView::Uint8(x), LcnfLitValueView::Uint8(y)) => x.val() == y.val(),
        (LcnfLitValueView::Uint16(x), LcnfLitValueView::Uint16(y)) => x.val() == y.val(),
        (LcnfLitValueView::Uint32(x), LcnfLitValueView::Uint32(y)) => x.val() == y.val(),
        (LcnfLitValueView::Uint64(x), LcnfLitValueView::Uint64(y)) => x.val() == y.val(),
        (LcnfLitValueView::Usize(x), LcnfLitValueView::Usize(y)) => x.val() == y.val(),
        _ => false,
    }
}

fn let_value_cse_eq<C: Core>(
    rt: &mut Rt<MetaHost<C>>,
    a: Ref<'_, LcnfLetValue>,
    b: Ref<'_, LcnfLetValue>,
) -> R<bool> {
    if a.same(b) {
        return Ok(true);
    }
    let a_erased = matches!(a.view(), LcnfLetValueView::Erased)
        || matches!(a.view(), LcnfLetValueView::Const(c) if c.args().len() == 0 && c.us().uncons().is_none() && is_lc_erased_name(c.decl_name()));
    let b_erased = matches!(b.view(), LcnfLetValueView::Erased)
        || matches!(b.view(), LcnfLetValueView::Const(c) if c.args().len() == 0 && c.us().uncons().is_none() && is_lc_erased_name(c.decl_name()));
    if a_erased || b_erased {
        return Ok(a_erased && b_erased);
    }
    match (a.view(), b.view()) {
        (LcnfLetValueView::Lit(x), LcnfLetValueView::Lit(y)) => Ok(lit_cse_eq(x.value(), y.value())),
        (LcnfLetValueView::Proj(x), LcnfLetValueView::Proj(y)) => Ok(
            (x.struct_().same(y.struct_()) || lean_rt::name::eq(x.struct_(), y.struct_()))
                && nat_eq_cse(x.idx(), y.idx())
                && (x.type_name().same(y.type_name()) || lean_rt::name::eq(x.type_name(), y.type_name())),
        ),
        (LcnfLetValueView::Const(x), LcnfLetValueView::Const(y)) => {
            if !(x.decl_name().same(y.decl_name()) || lean_rt::name::eq(x.decl_name(), y.decl_name())) {
                return Ok(false);
            }
            if !terms::levels_eq(rt, x.us(), y.us())? {
                return Ok(false);
            }
            args_cse_eq(rt, x.args(), y.args())
        }
        (LcnfLetValueView::Fvar(x), LcnfLetValueView::Fvar(y)) => {
            if !(x.fvar_id().same(y.fvar_id()) || lean_rt::name::eq(x.fvar_id(), y.fvar_id())) {
                return Ok(false);
            }
            args_cse_eq(rt, x.args(), y.args())
        }
        _ => Ok(false),
    }
}

struct CseRunner {
    env: Obj<Any>,
    should_elim_fun_decls: bool,
    overlay: SimpOverlay,
    subst: FVarMap<Obj<FVarId>>,
    map: hashbrown::HashTable<(u64, Obj<LcnfLetValue>, Obj<FVarId>)>,
    trail: Vec<(u64, Obj<LcnfLetValue>)>,
    expr_memo: FxHashMap<ObjId, Obj<Expr>>,
}

impl CseRunner {
    #[inline]
    fn norm_fvar<'s>(&'s self, mut fv: Ref<'s, FVarId>) -> Ref<'s, FVarId> {
        if self.subst.is_empty() {
            return fv;
        }
        let mut hops = 0usize;
        while let Some(next) = self.subst.get(fv) {
            fv = next.borrow();
            hops += 1;
            if hops > 64 {
                break;
            }
        }
        fv
    }

    fn norm_expr<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Obj<Expr>> {
        if self.subst.is_empty() || !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        self.expr_memo.clear();
        self.norm_expr_go(rt, e)
    }

    fn norm_expr_go<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, e: Ref<'_, Expr>) -> R<Obj<Expr>> {
        if !has_fvar(rt, e)? {
            return Ok(e.to_owned());
        }
        let key = e.id();
        if let Some(cached) = self.expr_memo.get(&key) {
            return Ok(cached.clone());
        }
        let res = match e.view(rt)? {
            ExprView::Fvar(f) => {
                let fv = f.fvar_id(rt)?;
                let nfv = self.norm_fvar(fv);
                if nfv.same(fv) {
                    e.to_owned()
                } else {
                    terms::constructors::mk_fvar(nfv.to_owned())
                }
            }
            ExprView::App(a) => {
                let (f0, x0) = (a.fn_(rt)?, a.arg(rt)?);
                let f1 = self.norm_expr_go(rt, f0)?;
                let x1 = self.norm_expr_go(rt, x0)?;
                if f1.borrow().same(f0) && x1.borrow().same(x0) {
                    e.to_owned()
                } else {
                    terms::constructors::mk_app(rt, f1, x1)?
                }
            }
            ExprView::ForallE(f) => {
                let (d0, b0) = (f.binder_type(rt)?, f.body(rt)?);
                let d1 = self.norm_expr_go(rt, d0)?;
                let b1 = self.norm_expr_go(rt, b0)?;
                if d1.borrow().same(d0) && b1.borrow().same(b0) {
                    e.to_owned()
                } else {
                    { let bn = f.binder_name(rt)?.to_owned(); let bi = f.binder_info(rt)?; terms::constructors::mk_binding(rt, FORALL, bn, d1, b1, bi)? }
                }
            }
            ExprView::Lam(l) => {
                let (d0, b0) = (l.binder_type(rt)?, l.body(rt)?);
                let d1 = self.norm_expr_go(rt, d0)?;
                let b1 = self.norm_expr_go(rt, b0)?;
                if d1.borrow().same(d0) && b1.borrow().same(b0) {
                    e.to_owned()
                } else {
                    { let bn = l.binder_name(rt)?.to_owned(); let bi = l.binder_info(rt)?; terms::constructors::mk_binding(rt, LAM, bn, d1, b1, bi)? }
                }
            }
            ExprView::Mdata(m) => {
                let inner0 = m.expr(rt)?;
                let inner1 = self.norm_expr_go(rt, inner0)?;
                if inner1.borrow().same(inner0) {
                    e.to_owned()
                } else {
                    { let d = m.data(rt)?.to_owned(); terms::mk_mdata(rt, d, inner1)? }
                }
            }
            _ => e.to_owned(),
        };
        self.expr_memo.insert(key, res.clone());
        Ok(res)
    }

    fn norm_args<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, args: Ref<'_, Array<LcnfArg>>) -> R<Obj<Array<LcnfArg>>> {
        if self.subst.is_empty() || args.len() == 0 {
            return Ok(args.to_owned());
        }
        let mut out: SmallVec<[Obj<LcnfArg>; 8]> = SmallVec::with_capacity(args.len());
        let mut changed = false;
        for a in args.iter() {
            let na = match a.view() {
                LcnfArgView::Fvar(f) => {
                    let nfv = self.norm_fvar(f.fvar_id());
                    if nfv.same(f.fvar_id()) {
                        a.to_owned()
                    } else {
                        changed = true;
                        Obj::<LcnfArg>::fvar(nfv.to_owned())
                    }
                }
                LcnfArgView::Type(t) => {
                    let ne = self.norm_expr(rt, t.expr())?;
                    if ne.borrow().same(t.expr()) {
                        a.to_owned()
                    } else {
                        changed = true;
                        Obj::<LcnfArg>::type_(ne)
                    }
                }
                LcnfArgView::Erased => a.to_owned(),
            };
            out.push(na);
        }
        if !changed {
            Ok(args.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn norm_params<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, ps: Ref<'_, Array<LcnfParam>>) -> R<Obj<Array<LcnfParam>>> {
        if self.subst.is_empty() || ps.len() == 0 {
            return Ok(ps.to_owned());
        }
        let mut out: SmallVec<[Obj<LcnfParam>; 8]> = SmallVec::with_capacity(ps.len());
        let mut changed = false;
        for p in ps.iter() {
            let nty = self.norm_expr(rt, p.type_())?;
            if nty.borrow().same(p.type_()) {
                out.push(p.to_owned());
            } else {
                changed = true;
                let np = Obj::<LcnfParam>::new(p.fvar_id().to_owned(), p.binder_name().to_owned(), nty, p.borrow());
                self.overlay.add_param_update(np.clone());
                out.push(np);
            }
        }
        if !changed {
            Ok(ps.to_owned())
        } else {
            Ok(Obj::array_of(out.into_iter()))
        }
    }

    fn norm_let_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfLetDecl>) -> R<Obj<LcnfLetDecl>> {
        if self.subst.is_empty() {
            return Ok(d.to_owned());
        }
        let nty = self.norm_expr(rt, d.type_())?;
        let v = d.value();
        let nv = match v.view() {
            LcnfLetValueView::Proj(p) => {
                let nfv = self.norm_fvar(p.struct_());
                if nfv.same(p.struct_()) {
                    v.to_owned()
                } else {
                    Obj::<LcnfLetValue>::proj(p.type_name().to_owned(), p.idx().to_owned(), nfv.to_owned())
                }
            }
            LcnfLetValueView::Const(c) => {
                let nargs = self.norm_args(rt, c.args())?;
                if nargs.borrow().same(c.args()) {
                    v.to_owned()
                } else {
                    Obj::<LcnfLetValue>::const_(c.decl_name().to_owned(), c.us().to_owned(), nargs)
                }
            }
            LcnfLetValueView::Fvar(f) => {
                let nfv = self.norm_fvar(f.fvar_id()).to_owned();
                let nargs = self.norm_args(rt, f.args())?;
                if nfv.borrow().same(f.fvar_id()) && nargs.borrow().same(f.args()) {
                    v.to_owned()
                } else {
                    Obj::<LcnfLetValue>::fvar(nfv, nargs)
                }
            }
            _ => v.to_owned(),
        };
        if nty.borrow().same(d.type_()) && nv.borrow().same(v) {
            Ok(d.to_owned())
        } else {
            let nd = Obj::<LcnfLetDecl>::new(d.fvar_id().to_owned(), d.binder_name().to_owned(), nty, nv);
            self.overlay.add_let_update(nd.clone());
            Ok(nd)
        }
    }

    fn pop_scope<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, mark: usize) -> R<()> {
        while self.trail.len() > mark {
            let (h, val) = self.trail.pop().unwrap();
            let mut trap: Option<lean_rt::interp::Trap> = None;
            let entry = self.map.find_entry(h, |(_, k, _)| {
                if trap.is_some() {
                    return false;
                }
                match let_value_cse_eq(rt, k.borrow(), val.borrow()) {
                    Ok(b) => b,
                    Err(t) => {
                        trap = Some(t);
                        false
                    }
                }
            });
            if let Some(t) = trap {
                return Err(t);
            }
            if let Ok(occ) = entry {
                occ.remove();
            }
        }
        Ok(())
    }

    fn go_fun_decl<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, d: Ref<'_, LcnfFunDecl>) -> CseR<Obj<LcnfFunDecl>> {
        let nty = self.norm_expr(rt, d.type_())?;
        let nps = self.norm_params(rt, d.params())?;
        let mark = self.trail.len();
        let nval = self.go(rt, d.value());
        self.pop_scope(rt, mark)?;
        let nval = nval?;
        if nty.borrow().same(d.type_()) && nps.borrow().same(d.params()) && nval.borrow().same(d.value()) {
            Ok(d.to_owned())
        } else {
            let nd = Obj::<LcnfFunDecl>::new(
                d.fvar_id().to_owned(),
                d.binder_name().to_owned(),
                nps,
                nty,
                nval,
            );
            self.overlay.add_fun_update(nd.clone());
            Ok(nd)
        }
    }

    fn go<C: Core>(&mut self, rt: &mut Rt<MetaHost<C>>, root: Ref<'_, LcnfCode>) -> CseR<Obj<LcnfCode>> {
        enum Frame<'a> {
            Let(Ref<'a, LcnfCode>, Ref<'a, LcnfLetDecl>, Obj<LcnfLetDecl>),
            Fun(Ref<'a, LcnfCode>, Ref<'a, LcnfFunDecl>, Obj<LcnfFunDecl>),
            Jp(Ref<'a, LcnfCode>, Ref<'a, LcnfFunDecl>, Obj<LcnfFunDecl>),
        }
        let mut frames: Vec<Frame<'_>> = Vec::new();
        let mut cur = root;
        let mut tail = loop {
            match cur.view() {
                LcnfCodeView::Let(c) => {
                    let orig_decl = c.decl();
                    let decl = self.norm_let_decl(rt, orig_decl)?;
                    let val = decl.borrow().value();
                    let never_extract = if let LcnfLetValueView::Const(cc) = val.view() {
                        env::compiler::has_never_extract(rt, self.env.borrow(), cc.decl_name().erase())?
                    } else {
                        false
                    };
                    if !never_extract {
                        let h = hash_let_value_cse(rt, val)?;
                        let mut trap: Option<lean_rt::interp::Trap> = None;
                        let hit = self
                            .map
                            .find(h, |(_, k, _)| {
                                if trap.is_some() {
                                    return false;
                                }
                                match let_value_cse_eq(rt, k.borrow(), val) {
                                    Ok(b) => b,
                                    Err(t) => {
                                        trap = Some(t);
                                        false
                                    }
                                }
                            })
                            .map(|(_, _, fv)| fv.clone());
                        if let Some(t) = trap {
                            return Err(CseErr::Trap(t));
                        }
                        if let Some(existing_fv) = hit {
                            self.overlay.erase_let_id(decl.borrow().fvar_id());
                            self.subst.insert(decl.borrow().fvar_id().to_owned(), existing_fv);
                            cur = c.k();
                            continue;
                        }
                        let val_owned = val.to_owned();
                        let fv_owned = decl.borrow().fvar_id().to_owned();
                        self.map.insert_unique(h, (h, val_owned.clone(), fv_owned), |(eh, _, _)| *eh);
                        self.trail.push((h, val_owned));
                    }
                    frames.push(Frame::Let(cur, orig_decl, decl));
                    cur = c.k();
                }
                LcnfCodeView::Fun(c) => {
                    if self.should_elim_fun_decls {
                        return Err(CseErr::BailToLean);
                    }
                    let orig_decl = c.decl();
                    let decl = self.go_fun_decl(rt, orig_decl)?;
                    frames.push(Frame::Fun(cur, orig_decl, decl));
                    cur = c.k();
                }
                LcnfCodeView::Jp(c) => {
                    let orig_decl = c.decl();
                    let decl = self.go_fun_decl(rt, orig_decl)?;
                    frames.push(Frame::Jp(cur, orig_decl, decl));
                    cur = c.k();
                }
                LcnfCodeView::Cases(c) => {
                    let cs = c.cases();
                    let discr = self.norm_fvar(cs.discr()).to_owned();
                    let res_ty = self.norm_expr(rt, cs.result_type())?;
                    let alts = cs.alts();
                    let mut nalts: SmallVec<[Obj<LcnfAlt>; 8]> = SmallVec::with_capacity(alts.len());
                    let mut alts_changed = false;
                    for alt in alts.iter() {
                        let mark = self.trail.len();
                        let nalt = match alt.view() {
                            LcnfAltView::Alt(a) => {
                                let nps = self.norm_params(rt, a.params())?;
                                let nk = self.go(rt, a.code());
                                self.pop_scope(rt, mark)?;
                                let nk = nk?;
                                if nps.borrow().same(a.params()) && nk.borrow().same(a.code()) {
                                    alt.to_owned()
                                } else {
                                    alts_changed = true;
                                    Obj::<LcnfAlt>::alt(a.ctor_name().to_owned(), nps, nk)
                                }
                            }
                            LcnfAltView::Default(a) => {
                                let nk = self.go(rt, a.code());
                                self.pop_scope(rt, mark)?;
                                let nk = nk?;
                                if nk.borrow().same(a.code()) {
                                    alt.to_owned()
                                } else {
                                    alts_changed = true;
                                    Obj::<LcnfAlt>::default(nk)
                                }
                            }
                            LcnfAltView::CtorAlt(_) => {
                                self.pop_scope(rt, mark)?;
                                return Err(CseErr::BailToLean);
                            }
                        };
                        nalts.push(nalt);
                    }
                    if !alts_changed
                        && discr.borrow().same(cs.discr())
                        && res_ty.borrow().same(cs.result_type())
                    {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::cases(Obj::<LcnfCases>::new(
                        cs.type_name().to_owned(),
                        res_ty,
                        discr,
                        Obj::array_of(nalts.into_iter()),
                    ));
                }
                LcnfCodeView::Return(r) => {
                    let fv = self.norm_fvar(r.fvar_id());
                    if fv.same(r.fvar_id()) {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::return_(fv.to_owned());
                }
                LcnfCodeView::Jmp(j) => {
                    let fv = self.norm_fvar(j.fvar_id()).to_owned();
                    let nargs = self.norm_args(rt, j.args())?;
                    if fv.borrow().same(j.fvar_id()) && nargs.borrow().same(j.args()) {
                        break cur.to_owned();
                    }
                    break Obj::<LcnfCode>::jmp(fv, nargs);
                }
                LcnfCodeView::Unreach(_) => break cur.to_owned(),
                _ => return Err(CseErr::BailToLean),
            }
        };
        for frame in frames.into_iter().rev() {
            tail = match frame {
                Frame::Let(orig_code, orig_decl, decl) => {
                    let orig_k = match orig_code.view() {
                        LcnfCodeView::Let(c) => c.k(),
                        _ => unreachable!(),
                    };
                    if decl.borrow().same(orig_decl) && tail.borrow().same(orig_k) {
                        orig_code.to_owned()
                    } else {
                        Obj::<LcnfCode>::let_(decl, tail)
                    }
                }
                Frame::Fun(orig_code, orig_decl, decl) => {
                    let orig_k = match orig_code.view() {
                        LcnfCodeView::Fun(c) => c.k(),
                        _ => unreachable!(),
                    };
                    if decl.borrow().same(orig_decl) && tail.borrow().same(orig_k) {
                        orig_code.to_owned()
                    } else {
                        Obj::<LcnfCode>::fun(decl, tail)
                    }
                }
                Frame::Jp(orig_code, orig_decl, decl) => {
                    let orig_k = match orig_code.view() {
                        LcnfCodeView::Jp(c) => c.k(),
                        _ => unreachable!(),
                    };
                    if decl.borrow().same(orig_decl) && tail.borrow().same(orig_k) {
                        orig_code.to_owned()
                    } else {
                        Obj::<LcnfCode>::jp(decl, tail)
                    }
                }
            };
        }
        Ok(tail)
    }
}

lean_rt::prim! {
    /// Whole-pass native implementation of `Lean.Compiler.LCNF.Code.cse`.
    fn lcnf_code_cse[C: Core](rt: MetaHost<C>) for lean_rt::overrides::LcnfCodeCse => (should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w) -> Obj<EstOut<Any, Any, LcnfCode>> {
        let env_obj = core_st.with_value(rt, |st| st.env().to_owned());
        let checked_env = Env::resolve(rt, env_obj.borrow())?;
        if !env::elaborates_natively(rt, checked_env) {
            return rt.fallback_fn((should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w));
        }
        let Some(overlay) = SimpOverlay::from_state(rt, c_st, core_st) else {
            return rt.fallback_fn((should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w));
        };
        let mut runner = CseRunner {
            env: env_obj,
            should_elim_fun_decls,
            overlay,
            subst: FVarMap::new(),
            map: hashbrown::HashTable::new(),
            trail: Vec::new(),
            expr_memo: FxHashMap::default(),
        };
        match runner.go(rt, code.borrow()) {
            Ok(new_code) => {
                runner.overlay.flush(rt, c_st, core_st)?;
                Ok(Obj::<EstOut<Any, Any, LcnfCode>>::ok(new_code))
            }
            Err(CseErr::Trap(t)) => Err(t),
            Err(CseErr::BailToLean) => {
                rt.fallback_fn((should_elim_fun_decls, code, c_ctx, c_st, core_ctx, core_st, w))
            }
        }
    }
}

pub(super) fn register<C: Core>(rt: &mut Rt<MetaHost<C>>) {
    rt.over_sig(lcnf_decl_simp::<C>());
    rt.over_sig(lcnf_code_cse::<C>());
}
