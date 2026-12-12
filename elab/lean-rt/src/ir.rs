//! Lean 4.35's IR (`Lean.Compiler.IR.Basic`), decoded from its objects into flat blocks.
//!
//! A body is a block of instructions ending in a terminator (`case`, `ret`, `jmp`, `unreachable`). Join
//! points become numbered blocks of their function, so `jmp` is a jump to a block with parameters.
#![forbid(unsafe_code)]
use crate::obj::*;
use crate::view::{Array, Nat, Str};
use crate::views::{IrAltView, IrArgView, IrDeclView, IrExprView, IrFnBodyView, IrLitValView, IrTypeView, NameView};
use crate::views as lean;

/// An IR string literal made persistent: an instruction borrows it on every execution.
fn lasting_str(value: Ref<'_, Str>) -> Ref<'static, Str> {
    if value.is_persistent() || value.ref_count() > 0 {
        value.lasting()
    } else {
        Obj::<Str>::string_of(value.as_str()).persist()
    }
}

/// An IR natural-number literal made persistent: an instruction borrows it on every execution.
fn lasting_nat(value: Ref<'_, Nat>) -> Ref<'static, Nat> {
    if value.is_scalar() || value.is_persistent() || value.ref_count() > 0 {
        value.lasting()
    } else {
        Obj::<Nat>::of_big(value.big()).persist()
    }
}

/// Runtime storage classes. Aggregate values use object slots; their field types belong to the IR image.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ty {
    Float,
    U8,
    U16,
    U32,
    U64,
    USize,
    Erased,
    Object,
    TObject,
    Float32,
    Struct,
    Union,
    Tagged,
    Void,
}
impl Ty {
    /// Whether values of this type are boxed objects or scalars in a pointer-sized slot.
    pub fn is_obj(&self) -> bool {
        matches!(self, Ty::Object | Ty::TObject | Ty::Tagged | Ty::Struct | Ty::Union)
    }
}

#[derive(Clone, Copy, Debug)]
pub enum Arg {
    Var(u32),
    Erased,
}

#[derive(Clone, Debug)]
pub struct CtorInfo {
    pub cidx: u32,
    pub size: u32,
    pub usize: u32,
    pub ssize: u32,
}

/// A literal, persistent: an instruction borrows it on every execution.
#[derive(Clone, Copy)]
pub enum Lit {
    Num(Ref<'static, crate::view::Nat>),
    Str(Ref<'static, crate::view::Str>),
}

impl std::fmt::Debug for Lit {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Lit::Num(n) => write!(f, "Num({})", n.big()),
            Lit::Str(s) => write!(f, "Str({:?})", s.as_str()),
        }
    }
}

impl Lit {
    /// The string literal `s`.
    pub fn string(s: &str) -> Lit {
        Lit::Str(Obj::<Str>::string_of(s).persist())
    }
    /// The natural-number literal `n`.
    pub fn number(n: u64) -> Lit {
        Lit::Num(Obj::<Nat>::of_u64(n).persist())
    }
    /// The literal's object.
    pub fn object(self) -> Ref<'static> {
        match self {
            Lit::Num(n) => n.erase(),
            Lit::Str(s) => s.erase(),
        }
    }
}

#[derive(Clone, Debug)]
pub enum Expr {
    Ctor(CtorInfo, Vec<Arg>),
    Reset(u32, u32),
    Reuse(u32, CtorInfo, bool, Vec<Arg>),
    Proj(u32, u32),
    UProj(u32, u32),
    SProj(u32, u32, u32),
    Fap(u32, Vec<Arg>),
    Pap(u32, Vec<Arg>),
    Ap(u32, Vec<Arg>),
    Box(Ty, u32),
    Unbox(u32),
    Lit(Lit),
    IsShared(u32),
}

#[derive(Clone, Debug)]
pub enum Instr {
    VDecl(u32, Ty, Expr),
    Set(u32, u32, Arg),
    SetTag(u32, u32),
    USet(u32, u32, u32),
    SSet(u32, u32, u32, u32, Ty),
    Inc(u32, u32, bool),
    Dec(u32, u32, bool),
    Del(u32),
}

#[derive(Clone)]
pub enum Term {
    /// The inductive type cased on (from an alternative's constructor; else the IR's type name, which the impure phase
    /// can leave as `obj` or `tobj`), the scrutinee and its type, and the alternatives: a constructor index (and
    /// whether the constructor has no fields, so that its value is a scalar) or the default.
    Case(Obj<lean::Name>, u32, Ty, Vec<(Option<u32>, bool, Block)>),
    Ret(Arg),
    Jmp(u32, Vec<Arg>),
    Unreachable,
}

impl std::fmt::Debug for Term {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Term::Case(n, x, ty, alts) => f.debug_tuple("Case").field(&crate::name::to_string(n.borrow())).field(x).field(ty).field(alts).finish(),
            Term::Ret(a) => f.debug_tuple("Ret").field(a).finish(),
            Term::Jmp(j, a) => f.debug_tuple("Jmp").field(j).field(a).finish(),
            Term::Unreachable => f.write_str("Unreachable"),
        }
    }
}

#[derive(Clone, Debug)]
pub struct Block {
    pub instrs: Vec<Instr>,
    pub term: Box<Term>,
}

#[derive(Clone, Debug)]
pub struct Param {
    pub x: u32,
    pub borrow: bool,
    pub ty: Ty,
}

#[derive(Clone, Debug)]
pub struct JoinPoint {
    pub params: Vec<Param>,
    pub body: Block,
}

/// A decoded function body.
#[derive(Clone, Debug)]
pub struct Code {
    pub body: Block,
    pub jps: Vec<JoinPoint>,
    /// One more than the largest variable index.
    pub nvars: u32,
    /// The variables of the parameters, in order.
    pub params: Vec<u32>,
}

/// The parts of a `Decl` object every function needs before its body is decoded.
#[derive(Clone)]
pub struct DeclHead {
    pub params: Vec<Param>,
    pub ret: Ty,
    /// For `extern` declarations, the C symbols of their `standard`/`adhoc` entries.
    pub ext: Option<Vec<String>>,
    parts: Parts,
}

/// A signature's name and body: a name the host gives a declaration of its own (with no body), or the declaration
/// it was read from.
#[derive(Clone)]
enum Parts {
    Given { name: Ref<'static, lean::Name> },
    /// A declaration the signature holds.
    Held(Obj<lean::IrDecl>),
    /// A declaration that outlives the signature: an image's, or its [`Head`]'s source. Reading it writes no
    /// reference count, so a lane decoding the heads it inherited copies none of their pages.
    Lasting(Ref<'static, lean::IrDecl>),
}

impl DeclHead {
    /// The signature of a declaration the host implements, named `name`.
    pub fn new(name: Ref<'static, lean::Name>, params: Vec<Param>, ret: Ty, ext: Option<Vec<String>>) -> Self {
        Self { params, ret, ext, parts: Parts::Given { name } }
    }

    /// The declaration the signature was read from.
    fn decl(&self) -> Option<Ref<'_, lean::IrDecl>> {
        match &self.parts {
            Parts::Given { .. } => None,
            Parts::Held(d) => Some(d.borrow()),
            Parts::Lasting(d) => Some(*d),
        }
    }

    pub fn name(&self) -> Ref<'_, lean::Name> {
        let Parts::Given { name } = self.parts else {
            return match self.decl().expect("a declaration Lean defines").view() {
                IrDeclView::Fdecl(x) => x.f(),
                IrDeclView::Extern(x) => x.f(),
            };
        };
        name
    }

    /// The body of a declaration Lean defines (none for an `extern` one or one the host implements).
    pub fn body(&self) -> Option<Ref<'_, lean::IrFnBody>> {
        match self.decl()?.view() {
            IrDeclView::Fdecl(x) => Some(x.body()),
            IrDeclView::Extern(_) => None,
        }
    }

    /// The `sorry` dependency recorded in `fdecl.info.sorryDep?`, if any.
    pub fn sorry_dep(&self) -> Option<String> {
        match self.decl()?.view() {
            IrDeclView::Fdecl(x) => x.info().sorry_dep().get().map(crate::name::to_string),
            IrDeclView::Extern(_) => None,
        }
    }

    /// Rename the signature of a declaration the host implements.
    pub fn set_name(&mut self, name: Ref<'static, lean::Name>) {
        assert!(matches!(self.parts, Parts::Given { .. }), "renaming a declaration Lean defines");
        self.parts = Parts::Given { name };
    }

    /// The signature as [`DeclHead::unpack`] reads it: the `extern` flag, the result type, the parameters (variable,
    /// type, borrow) and the C symbols, little-endian.
    pub fn pack(&self, out: &mut Vec<u8>) {
        out.extend([self.ext.is_some() as u8, ty_code(self.ret)]);
        out.extend(u16::try_from(self.params.len()).expect("IR parameter count").to_le_bytes());
        for p in &self.params {
            out.extend(p.x.to_le_bytes());
            out.extend([ty_code(p.ty), p.borrow as u8]);
        }
        if let Some(syms) = &self.ext {
            out.extend(u16::try_from(syms.len()).expect("extern symbol count").to_le_bytes());
            for s in syms {
                out.extend(u16::try_from(s.len()).expect("extern symbol length").to_le_bytes());
                out.extend(s.as_bytes());
            }
        }
    }

    /// The signature [`DeclHead::pack`] wrote at `record`, of the image declaration `decl`, whose name and body are
    /// read from it when asked.
    pub fn unpack(mut record: &[u8], decl: Ref<'static, lean::IrDecl>) -> Self {
        let mut take = |n: usize| {
            let (head, tail) = record.split_at(n);
            record = tail;
            head
        };
        let (ext, ret) = { let b = take(2); (b[0] != 0, ty_of_code(b[1])) };
        let n = u16::from_le_bytes(take(2).try_into().unwrap());
        let params = (0..n).map(|_| {
            let b = take(6);
            Param { x: u32::from_le_bytes(b[..4].try_into().unwrap()), ty: ty_of_code(b[4]), borrow: b[5] != 0 }
        }).collect();
        let ext = ext.then(|| {
            let n = u16::from_le_bytes(take(2).try_into().unwrap());
            (0..n).map(|_| {
                let len = u16::from_le_bytes(take(2).try_into().unwrap()) as usize;
                String::from_utf8(take(len).to_vec()).expect("a packed extern symbol")
            }).collect()
        });
        Self { params, ret, ext, parts: Parts::Lasting(decl) }
    }
}

const TYS: [Ty; 14] = [Ty::Float, Ty::U8, Ty::U16, Ty::U32, Ty::U64, Ty::USize, Ty::Erased, Ty::Object, Ty::TObject,
    Ty::Float32, Ty::Struct, Ty::Union, Ty::Tagged, Ty::Void];

fn ty_code(t: Ty) -> u8 {
    TYS.iter().position(|&u| u == t).expect("an IR type") as u8
}

fn ty_of_code(c: u8) -> Ty {
    TYS[c as usize]
}

const MAX_PACKED_TABLES: usize = 64;
static PACKED_TABLES: [std::sync::OnceLock<&'static [u8]>; MAX_PACKED_TABLES] = [const { std::sync::OnceLock::new() }; MAX_PACKED_TABLES];
static PACKED_TABLE_LOCK: std::sync::Mutex<usize> = std::sync::Mutex::new(0);

/// Register a mapped packed-signatures table for the rest of the process and return its handle.
pub(crate) fn register_packed_signatures(bytes: &'static [u8]) -> u16 {
    let mut count = PACKED_TABLE_LOCK.lock().unwrap();
    for i in 0..*count {
        if let Some(existing) = PACKED_TABLES[i].get()
            && std::ptr::eq(existing.as_ptr(), bytes.as_ptr())
            && existing.len() == bytes.len()
        {
            return i as u16;
        }
    }
    let id = *count;
    assert!(id < MAX_PACKED_TABLES, "too many packed signature tables");
    PACKED_TABLES[id].set(bytes).expect("unused packed signature slot");
    *count = id + 1;
    id as u16
}

#[inline(always)]
fn packed_slice(table: u16, offset: u32) -> &'static [u8] {
    &PACKED_TABLES[table as usize].get().expect("packed signatures table")[offset as usize..]
}

/// A declaration signature decoded on first use. Imported declarations stay in their image;
/// generated declarations retain their source object while the interpreter can call them.
///
/// Flattened into a single enum so `Option<Head>` stays 32 bytes (keeping `Fun<H>` compact at <= 96 B)
/// while frozen variants hold `&'static DeclHead` with zero refcount writes on clone/drop in lanes.
#[derive(Clone)]
enum HeadInner {
    Given(std::sync::Arc<DeclHead>),
    GivenFrozen(&'static DeclHead),
    Held(Obj<lean::IrDecl>, std::sync::OnceLock<std::sync::Arc<DeclHead>>),
    FrozenHeld(Obj<lean::IrDecl>, &'static DeclHead),
    Image(Ref<'static, lean::IrDecl>, std::sync::OnceLock<std::sync::Arc<DeclHead>>),
    FrozenImage(Ref<'static, lean::IrDecl>, &'static DeclHead),
    Packed {
        decl: Ref<'static, lean::IrDecl>,
        decoded: std::sync::OnceLock<std::sync::Arc<DeclHead>>,
        offset: u32,
        table: u16,
    },
    FrozenPacked {
        decl: Ref<'static, lean::IrDecl>,
        decoded: &'static DeclHead,
        offset: u32,
        table: u16,
    },
}

#[derive(Clone)]
pub struct Head(HeadInner);

impl Head {
    pub fn new(source: Obj<lean::IrDecl>) -> Self {
        Self(HeadInner::Held(source, Default::default()))
    }

    /// A validated declaration in a compacted image, which owns it for the process lifetime.
    pub(crate) fn from_image(source: Ref<'static, lean::IrDecl>) -> Self {
        Self(HeadInner::Image(source, Default::default()))
    }

    /// [`Head::from_image`] with the declaration's signature packed in `table` at `offset`, so
    /// that decoding it reads no page of the image.
    pub(crate) fn from_image_packed(source: Ref<'static, lean::IrDecl>, table: u16, offset: u32) -> Self {
        Self(HeadInner::Packed { decl: source, decoded: Default::default(), offset, table })
    }

    fn decoded_ref(&self) -> Option<&DeclHead> {
        match &self.0 {
            HeadInner::Given(a) => Some(a),
            HeadInner::GivenFrozen(r)
            | HeadInner::FrozenHeld(_, r)
            | HeadInner::FrozenImage(_, r)
            | HeadInner::FrozenPacked { decoded: r, .. } => Some(r),
            HeadInner::Held(_, d)
            | HeadInner::Image(_, d)
            | HeadInner::Packed { decoded: d, .. } => d.get().map(|a| &**a),
        }
    }

    pub fn is_extern(&self) -> bool {
        if let Some(h) = self.decoded_ref() {
            return h.ext.is_some();
        }
        match &self.0 {
            HeadInner::Given(_) | HeadInner::GivenFrozen(_) => false,
            HeadInner::Held(d, _) | HeadInner::FrozenHeld(d, _) => d.borrow().tag() != 0,
            HeadInner::Packed { table, offset, .. } | HeadInner::FrozenPacked { table, offset, .. } => {
                packed_slice(*table, *offset)[0] != 0
            }
            HeadInner::Image(d, _) | HeadInner::FrozenImage(d, _) => d.tag() != 0,
        }
    }

    /// The declaration object the signature is decoded from, or `None` for one given decoded.
    pub fn source(&self) -> Option<Ref<'_, lean::IrDecl>> {
        match &self.0 {
            HeadInner::Given(_) | HeadInner::GivenFrozen(_) => None,
            HeadInner::Held(d, _) | HeadInner::FrozenHeld(d, _) => Some(d.borrow()),
            HeadInner::Image(d, _)
            | HeadInner::FrozenImage(d, _)
            | HeadInner::Packed { decl: d, .. }
            | HeadInner::FrozenPacked { decl: d, .. } => Some(*d),
        }
    }

    /// The address of [`Head::source`], or `0` for one given decoded.
    pub fn source_addr(&self) -> usize {
        self.source().map_or(0, |d| d.addr())
    }

    /// Make the declaration backing this signature safe to decode from another runtime.
    pub(crate) fn mark_shared(&self) {
        match &self.0 {
            HeadInner::Held(d, _) | HeadInner::FrozenHeld(d, _) => d.mark_mt(),
            HeadInner::Given(a) => {
                a.name().mark_mt();
                if let Some(body) = a.body() { body.mark_mt(); }
            }
            HeadInner::GivenFrozen(r) => {
                r.name().mark_mt();
                if let Some(body) = r.body() { body.mark_mt(); }
            }
            HeadInner::Image(_, _)
            | HeadInner::FrozenImage(_, _)
            | HeadInner::Packed { .. }
            | HeadInner::FrozenPacked { .. } => {}
        }
    }

    pub(crate) fn needs_sharing(&self) -> bool {
        matches!(self.0, HeadInner::Held(_, _) | HeadInner::FrozenHeld(_, _) | HeadInner::Given(_) | HeadInner::GivenFrozen(_))
    }

    /// Decode the signature without storing it in `self`.
    fn decode_uncached(&self) -> DeclHead {
        match &self.0 {
            HeadInner::Packed { decl, offset, table, .. } | HeadInner::FrozenPacked { decl, offset, table, .. } => {
                DeclHead::unpack(packed_slice(*table, *offset), *decl)
            }
            HeadInner::Image(d, _) | HeadInner::FrozenImage(d, _) => decode_lasting(*d),
            HeadInner::Held(d, _) | HeadInner::FrozenHeld(d, _) => decode_head(d.borrow()),
            HeadInner::Given(_) | HeadInner::GivenFrozen(_) => unreachable!("a given head is always decoded"),
        }
    }

    /// Pack this signature into `out` without retaining a decoded `DeclHead` on `self`.
    pub(crate) fn pack_uncached(&self, out: &mut Vec<u8>) {
        if let Some(h) = self.decoded_ref() {
            h.pack(out);
        } else {
            self.decode_uncached().pack(out);
        }
    }

    pub fn extern_symbols(&self) -> Option<&[String]> {
        if self.is_extern() { self.ext.as_deref() } else { None }
    }

    pub fn needs_freeze_for_fork(&self) -> bool {
        match &self.0 {
            HeadInner::Given(_) => true,
            HeadInner::Held(_, cell) | HeadInner::Image(_, cell) | HeadInner::Packed { decoded: cell, .. } => {
                cell.get().is_some()
            }
            HeadInner::GivenFrozen(_)
            | HeadInner::FrozenHeld(_, _)
            | HeadInner::FrozenImage(_, _)
            | HeadInner::FrozenPacked { .. } => false,
        }
    }

    pub fn freeze_for_fork(&mut self) {
        let leaked = |a: &std::sync::Arc<DeclHead>| -> &'static DeclHead {
            let b: &'static std::sync::Arc<DeclHead> = Box::leak(Box::new(std::sync::Arc::clone(a)));
            &**b
        };
        let next = match &self.0 {
            HeadInner::Given(a) => Some(HeadInner::GivenFrozen(leaked(a))),
            HeadInner::Held(d, cell) => cell.get().map(|a| HeadInner::FrozenHeld(d.clone(), leaked(a))),
            HeadInner::Image(d, cell) => cell.get().map(|a| HeadInner::FrozenImage(*d, leaked(a))),
            HeadInner::Packed { decl, decoded, offset, table } => {
                decoded.get().map(|a| HeadInner::FrozenPacked { decl: *decl, decoded: leaked(a), offset: *offset, table: *table })
            }
            HeadInner::GivenFrozen(_)
            | HeadInner::FrozenHeld(_, _)
            | HeadInner::FrozenImage(_, _)
            | HeadInner::FrozenPacked { .. } => None,
        };
        if let Some(n) = next {
            self.0 = n;
        }
    }
}

impl From<DeclHead> for Head {
    fn from(head: DeclHead) -> Self {
        Self(HeadInner::Given(std::sync::Arc::new(head)))
    }
}

const LANE_HEAD_FAST_SLOTS: usize = 1024;

thread_local! {
    static ZYGOTE_FROZEN_HEADS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static ZYGOTE_HEAD_CACHE_EPOCH: std::cell::Cell<u64> = const { std::cell::Cell::new(0) };
    static ZYGOTE_HEAD_PUB_LAYERS: [std::cell::Cell<Option<&'static rustc_hash::FxHashMap<usize, &'static DeclHead>>>; 3] =
        const { [const { std::cell::Cell::new(None) }; 3] };
    static ZYGOTE_HEAD_CACHE: std::cell::RefCell<rustc_hash::FxHashMap<usize, &'static DeclHead>> =
        std::cell::RefCell::new(rustc_hash::FxHashMap::default());
    static LANE_FROZEN_HEADS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    static LANE_HEAD_CACHE: std::cell::RefCell<rustc_hash::FxHashMap<usize, &'static DeclHead>> =
        std::cell::RefCell::new(rustc_hash::FxHashMap::default());
    static LANE_HEAD_FAST: [std::cell::Cell<(usize, Option<&'static DeclHead>)>; LANE_HEAD_FAST_SLOTS] =
        const { [const { std::cell::Cell::new((0, None)) }; LANE_HEAD_FAST_SLOTS] };
}

/// Freeze inherited `Head` `OnceLock`s in the zygote or a forked lane so lazy signature decodes go
/// into a side cache instead of writing into frozen base or inherited zygote pages.
pub(crate) fn touch_lane_head_cache() {
    ZYGOTE_HEAD_PUB_LAYERS.with(|c| { let _ = c[0].get(); });
    ZYGOTE_HEAD_CACHE.with(|c| { let _ = c.borrow().len(); });
    LANE_HEAD_CACHE.with(|c| { let _ = c.borrow().len(); });
}

pub(crate) fn freeze_heads_for_zygote() {
    ZYGOTE_FROZEN_HEADS.set(true);
    ZYGOTE_HEAD_CACHE.with(|c| {
        let old = std::mem::take(&mut *c.borrow_mut());
        std::mem::forget(old);
    });
}

pub(crate) fn freeze_heads_for_lane() {
    LANE_FROZEN_HEADS.set(true);
    LANE_HEAD_FAST.with(|fast| {
        for slot in fast {
            slot.set((0, None));
        }
    });
    LANE_HEAD_CACHE.with(|c| {
        let old = std::mem::take(&mut *c.borrow_mut());
        std::mem::forget(old);
    });
}

/// Promote `old_map` into M1's 3-tier `ZYGOTE_HEAD_PUB_LAYERS` (`[0]=big`, `[1]=mid`, `[2]=small`),
/// retiring superseded tiers cleanly.
fn push_head_layer(old_map: rustc_hash::FxHashMap<usize, &'static DeclHead>) {
    const SMALL_CAP: usize = 64;
    #[inline]
    fn mid_cap(big_len: usize) -> usize {
        512usize.max(big_len.isqrt().saturating_mul(4))
    }
    fn retire_head_map(m: &'static rustc_hash::FxHashMap<usize, &'static DeclHead>) {
        if let Some((k, _)) = m.iter().next() {
            leap_sys::allocator::retire_published_generation(
                k as *const usize as usize,
                m.capacity() * std::mem::size_of::<(usize, &'static DeclHead)>(),
                true,
            );
        }
        leap_sys::allocator::retire_published_generation(
            m as *const rustc_hash::FxHashMap<usize, &'static DeclHead> as usize,
            std::mem::size_of::<rustc_hash::FxHashMap<usize, &'static DeclHead>>(),
            true,
        );
    }
    let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
    ZYGOTE_HEAD_PUB_LAYERS.with(|layers| {
        let big = layers[0].get();
        let mid = layers[1].get();
        let small = layers[2].get();
        let s_total = old_map.len() + small.map_or(0, rustc_hash::FxHashMap::len);
        if small.is_none() && old_map.len() <= SMALL_CAP {
            let boxed: &'static rustc_hash::FxHashMap<usize, &'static DeclHead> = {
                let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                Box::leak(Box::new(old_map))
            };
            layers[2].set(Some(boxed));
        } else {
            let (target_tier, total, merge_mid, merge_big) = if s_total <= SMALL_CAP {
                (2usize, s_total, false, false)
            } else {
                let m_total = s_total + mid.map_or(0, rustc_hash::FxHashMap::len);
                if m_total <= mid_cap(big.map_or(0, rustc_hash::FxHashMap::len)) {
                    (1usize, m_total, true, false)
                } else {
                    (0usize, m_total + big.map_or(0, rustc_hash::FxHashMap::len), true, true)
                }
            };
            let mut merged = {
                let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                rustc_hash::FxHashMap::with_capacity_and_hasher(total, Default::default())
            };
            if merge_big && let Some(t) = big {
                for (&k, &v) in t { merged.insert(k, v); }
            }
            if merge_mid && let Some(t) = mid {
                for (&k, &v) in t { merged.insert(k, v); }
            }
            if let Some(t) = small {
                for (&k, &v) in t { merged.insert(k, v); }
            }
            for (&k, &v) in &old_map { merged.insert(k, v); }
            let old_map_ptr = old_map.iter().next().map_or(0, |(k, _)| k as *const usize as usize);
            let old_map_cap = old_map.capacity();
            std::mem::forget(old_map);
            let boxed: &'static rustc_hash::FxHashMap<usize, &'static DeclHead> = {
                let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                Box::leak(Box::new(merged))
            };
            match target_tier {
                2 => layers[2].set(Some(boxed)),
                1 => {
                    layers[1].set(Some(boxed));
                    layers[2].set(None);
                }
                _ => {
                    layers[0].set(Some(boxed));
                    layers[1].set(None);
                    layers[2].set(None);
                }
            }
            if old_map_ptr != 0 {
                leap_sys::allocator::retire_published_generation(
                    old_map_ptr,
                    old_map_cap * std::mem::size_of::<(usize, &'static DeclHead)>(),
                    true,
                );
            }
            if let Some(t) = small { retire_head_map(t); }
            if merge_mid && let Some(t) = mid { retire_head_map(t); }
            if merge_big && let Some(t) = big { retire_head_map(t); }
        }
    });
}

/// The publisher's frozen signature caches as sealed at a generation, for module threads to read.
pub struct SealedHeads {
    layers: [Option<leap_sys::generation::Shell<rustc_hash::FxHashMap<usize, &'static DeclHead>>>; 3],
}

/// Capture the publisher's frozen signature caches right before a seal, promoting any new tail into the
/// 3-tier published layers with zero per-dispatch slice allocation.
pub fn seal_heads(publisher: &leap_sys::generation::Publisher) -> SealedHeads {
    let tail = ZYGOTE_HEAD_CACHE.with(|c| {
        let mut tail = c.borrow_mut();
        (!tail.is_empty()).then(|| std::mem::take(&mut *tail))
    });
    if let Some(tail) = tail {
        push_head_layer(tail);
    }
    ZYGOTE_HEAD_PUB_LAYERS.with(|l| SealedHeads {
        layers: [
            l[0].get().map(|m| publisher.sealed(m)),
            l[1].get().map(|m| publisher.sealed(m)),
            l[2].get().map(|m| publisher.sealed(m)),
        ],
    })
}

/// Enter a module thread over `sealed`, freezing inherited `Head` `OnceLock`s so lazy signature decodes go into
/// this thread's cache (and arena) rather than writing module-arena pointers into shared `OnceLock`s.
pub fn enter_module_heads(sealed: &'static SealedHeads) {
    LANE_FROZEN_HEADS.set(true);
    LANE_HEAD_FAST.with(|fast| {
        for slot in fast {
            slot.set((0, None));
        }
    });
    ZYGOTE_HEAD_PUB_LAYERS.with(|l| {
        for i in 0..3 {
            assert!(l[i].get().is_none(), "a module thread's head layers before entering its module");
            l[i].set(sealed.layers[i].as_ref().map(|s| s.get()));
        }
    });
    LANE_HEAD_CACHE.with(|c| {
        assert!(c.borrow().is_empty(), "a module thread's lane head cache before entering its module");
    });
}

impl std::ops::Deref for Head {
    type Target = DeclHead;
    #[inline(always)]
    fn deref(&self) -> &DeclHead {
        if let Some(h) = self.decoded_ref() {
            return h;
        }
        self.deref_slow()
    }
}

impl Head {
    #[cold]
    #[inline(never)]
    fn deref_slow(&self) -> &DeclHead {
        let frozen_key = match &self.0 {
            HeadInner::Image(d, _) | HeadInner::Packed { decl: d, .. } => Some((d.addr(), Some(*d))),
            HeadInner::Held(d, _) => Some((d.borrow().addr(), None)),
            _ => None,
        };
        if LANE_FROZEN_HEADS.get() && let Some((key, src)) = frozen_key {
            let slot = ((key >> 4) ^ (key >> 12)) & (LANE_HEAD_FAST_SLOTS - 1);
            if let Some(h) = LANE_HEAD_FAST.with(|fast| {
                let (k, v) = fast[slot].get();
                if k == key { v } else { None }
            }) {
                return h;
            }
            if let Some(h) = ZYGOTE_HEAD_PUB_LAYERS.with(|layers| {
                layers[0].get().and_then(|l| l.get(&key).copied())
                    .or_else(|| layers[1].get().and_then(|l| l.get(&key).copied()))
                    .or_else(|| layers[2].get().and_then(|l| l.get(&key).copied()))
            })
                .or_else(|| ZYGOTE_HEAD_CACHE.with(|cache| {
                    let c = cache.borrow();
                    if c.is_empty() { None } else { c.get(&key).copied() }
                }))
            {
                LANE_HEAD_FAST.with(|fast| fast[slot].set((key, Some(h))));
                return h;
            }
            return LANE_HEAD_CACHE.with(|cache| {
                if let Some(&h) = cache.borrow().get(&key) {
                    LANE_HEAD_FAST.with(|fast| fast[slot].set((key, Some(h))));
                    return h;
                }
                if let Some(d) = src { crate::learned::note_decoded(d); }
                let leaked: &'static DeclHead = Box::leak(Box::new(self.decode_uncached()));
                cache.borrow_mut().insert(key, leaked);
                LANE_HEAD_FAST.with(|fast| fast[slot].set((key, Some(leaked))));
                leaked
            });
        }
        if ZYGOTE_FROZEN_HEADS.get() && let Some((key, src)) = frozen_key {
            return ZYGOTE_HEAD_CACHE.with(|cache| {
                if let Some(&h) = cache.borrow().get(&key) {
                    return h;
                }
                if let Some(h) = ZYGOTE_HEAD_PUB_LAYERS.with(|layers| {
                    layers[0].get().and_then(|l| l.get(&key).copied())
                        .or_else(|| layers[1].get().and_then(|l| l.get(&key).copied()))
                        .or_else(|| layers[2].get().and_then(|l| l.get(&key).copied()))
                }) {
                    return h;
                }
                if let Some(d) = src { crate::learned::note_decoded(d); }
                let leaked: &'static DeclHead = {
                    let _dense = leap_sys::allocator::enter_zygote_dense();
                    Box::leak(Box::new(self.decode_uncached()))
                };
                let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                let epoch = leap_sys::allocator::publish_epoch();
                if leap_sys::allocator::in_publish_mode() && ZYGOTE_HEAD_CACHE_EPOCH.with(|e| e.get()) < epoch {
                    let mut map = cache.borrow_mut();
                    if !map.is_empty() {
                        let old_map = std::mem::take(&mut *map);
                        push_head_layer(old_map);
                    } else if map.capacity() > 0 {
                        let old = std::mem::take(&mut *map);
                        std::mem::forget(old);
                    }
                    ZYGOTE_HEAD_CACHE_EPOCH.with(|e| e.set(epoch));
                }
                cache.borrow_mut().insert(key, leaked);
                leaked
            });
        }
        assert!(
            !leap_sys::allocator::in_module_thread(),
            "Head::deref wrote a shared OnceLock from a module thread",
        );
        let cell = match &self.0 {
            HeadInner::Held(_, d) | HeadInner::Image(_, d) | HeadInner::Packed { decoded: d, .. } => d,
            _ => unreachable!("already handled by decoded_ref"),
        };
        cell.get_or_init(|| {
            if let Some(d) = self.source() {
                crate::learned::note_decoded(d);
            }
            std::sync::Arc::new(self.decode_uncached())
        })
    }
}

impl std::ops::DerefMut for Head {
    fn deref_mut(&mut self) -> &mut DeclHead {
        let thawed = match &self.0 {
            HeadInner::GivenFrozen(r) => Some(HeadInner::Given(std::sync::Arc::new((*r).clone()))),
            HeadInner::FrozenHeld(d, r) => Some(HeadInner::Held(d.clone(), std::sync::OnceLock::from(std::sync::Arc::new((*r).clone())))),
            HeadInner::FrozenImage(d, r) => Some(HeadInner::Image(*d, std::sync::OnceLock::from(std::sync::Arc::new((*r).clone())))),
            HeadInner::FrozenPacked { decl, decoded, offset, table } => Some(HeadInner::Packed {
                decl: *decl,
                decoded: std::sync::OnceLock::from(std::sync::Arc::new((*decoded).clone())),
                offset: *offset,
                table: *table,
            }),
            _ => None,
        };
        if let Some(t) = thawed {
            self.0 = t;
        }
        if self.decoded_ref().is_none() {
            let decoded = std::sync::Arc::new(self.decode_uncached());
            match &mut self.0 {
                HeadInner::Held(_, d) | HeadInner::Image(_, d) | HeadInner::Packed { decoded: d, .. } => {
                    let _ = d.set(decoded);
                }
                _ => unreachable!(),
            }
        }
        match &mut self.0 {
            HeadInner::Given(a) => std::sync::Arc::make_mut(a),
            HeadInner::Held(_, d) | HeadInner::Image(_, d) | HeadInner::Packed { decoded: d, .. } => {
                std::sync::Arc::make_mut(d.get_mut().expect("decoded signature"))
            }
            _ => unreachable!(),
        }
    }
}

/// An index or a variable of the IR, a small number.
fn idx(n: Ref<'_, Nat>) -> u32 {
    n.small().and_then(|k| u32::try_from(k).ok()).expect("IR index is not a small number")
}

pub fn decode_ty(t: Ref<'_, lean::IrType>) -> Ty {
    match t.view() {
        IrTypeView::Float => Ty::Float,
        IrTypeView::Uint8 => Ty::U8,
        IrTypeView::Uint16 => Ty::U16,
        IrTypeView::Uint32 => Ty::U32,
        IrTypeView::Uint64 => Ty::U64,
        IrTypeView::Usize => Ty::USize,
        IrTypeView::Erased => Ty::Erased,
        IrTypeView::Object => Ty::Object,
        IrTypeView::Tobject => Ty::TObject,
        IrTypeView::Float32 => Ty::Float32,
        IrTypeView::Struct(_) => Ty::Struct,
        IrTypeView::Union(_) => Ty::Union,
        IrTypeView::Tagged => Ty::Tagged,
        IrTypeView::Void => Ty::Void,
    }
}

fn decode_params(a: Ref<'_, Array<lean::IrParam>>) -> Vec<Param> {
    a.iter().map(|p| Param { x: idx(p.x()), ty: decode_ty(p.ty()), borrow: p.borrow() }).collect()
}

/// The signature of declaration `d`, which holds it.
pub fn decode_head(d: Ref<'_, lean::IrDecl>) -> DeclHead {
    let (params, ret, ext) = signature(d);
    DeclHead { params, ret, ext, parts: Parts::Held(d.to_owned()) }
}

/// The signature of declaration `d`, which outlives it.
fn decode_lasting(d: Ref<'static, lean::IrDecl>) -> DeclHead {
    let (params, ret, ext) = signature(d);
    DeclHead { params, ret, ext, parts: Parts::Lasting(d) }
}

/// The parameters, result type and `extern` symbols of declaration `d`.
fn signature(d: Ref<'_, lean::IrDecl>) -> (Vec<Param>, Ty, Option<Vec<String>>) {
    match d.view() {
        IrDeclView::Fdecl(x) => (decode_params(x.xs()), decode_ty(x.type_()), None),
        // `ExternAttrData` is a structure with the single field `entries : List ExternEntry`; a `standard` entry
        // (constructor 2) names the C symbol.
        IrDeclView::Extern(x) => {
            let syms = x.ext().iter().filter(|e| !e.is_scalar() && e.obj_tag() == 2).map(|e| e.field(1).str().to_string()).collect();
            (decode_params(x.xs()), decode_ty(x.type_()), Some(syms))
        }
    }
}

/// Resolves function names to function ids while decoding.
pub trait Resolve {
    fn fun(&mut self, name: Ref<'_, lean::Name>) -> u32;
}

struct Dec<'a, R: Resolve> {
    r: &'a mut R,
    jps: Vec<Option<JoinPoint>>,
    /// The join points in scope: Lean's index and ours.
    scope: Vec<(u32, u32)>,
    nvars: u32,
}

impl<R: Resolve> Dec<'_, R> {
    fn var(&mut self, n: Ref<'_, Nat>) -> u32 {
        let v = idx(n);
        self.nvars = self.nvars.max(v + 1);
        v
    }
    fn arg(&mut self, a: Ref<'_, lean::IrArg>) -> Arg {
        match a.view() {
            IrArgView::Var(v) => Arg::Var(self.var(v.id_())),
            IrArgView::Erased => Arg::Erased,
        }
    }
    fn args(&mut self, a: Ref<'_, Array<lean::IrArg>>) -> Vec<Arg> {
        a.iter().map(|x| self.arg(x)).collect()
    }
    fn ctor_info(&mut self, o: Ref<'_, lean::IrCtorInfo>) -> CtorInfo {
        let info = CtorInfo { cidx: idx(o.cidx()), size: idx(o.size()), usize: idx(o.usize()), ssize: idx(o.ssize()) };
        crate::view::check_layout(o.name(), &info);
        info
    }
    fn expr(&mut self, e: Ref<'_, lean::IrExpr>) -> Expr {
        match e.view() {
            IrExprView::Ctor(x) => Expr::Ctor(self.ctor_info(x.i()), self.args(x.ys())),
            IrExprView::Reset(x) => Expr::Reset(idx(x.n()), self.var(x.x())),
            IrExprView::Reuse(x) => {
                let v = self.var(x.x());
                let i = self.ctor_info(x.i());
                let ys = self.args(x.ys());
                Expr::Reuse(v, i, x.updt_header(), ys)
            }
            IrExprView::Proj(x) => Expr::Proj(idx(x.i()), self.var(x.x())),
            IrExprView::Uproj(x) => Expr::UProj(idx(x.i()), self.var(x.x())),
            IrExprView::Sproj(x) => Expr::SProj(idx(x.n()), idx(x.offset()), self.var(x.x())),
            IrExprView::Fap(x) => Expr::Fap(self.r.fun(x.c()), self.args(x.ys())),
            IrExprView::Pap(x) => Expr::Pap(self.r.fun(x.c()), self.args(x.ys())),
            IrExprView::Ap(x) => Expr::Ap(self.var(x.x()), self.args(x.ys())),
            IrExprView::Box(x) => Expr::Box(decode_ty(x.ty()), self.var(x.x())),
            IrExprView::Unbox(x) => Expr::Unbox(self.var(x.x())),
            IrExprView::Lit(x) => Expr::Lit(match x.v().view() {
                IrLitValView::Num(n) => Lit::Num(lasting_nat(n.v())),
                IrLitValView::Str(t) => Lit::Str(lasting_str(t.v())),
            }),
            IrExprView::IsShared(x) => Expr::IsShared(self.var(x.x())),
        }
    }
    fn block(&mut self, mut b: Ref<'_, lean::IrFnBody>) -> Block {
        let mut instrs = Vec::new();
        let depth = self.scope.len();
        let term = loop {
            b = match b.view() {
                IrFnBodyView::Vdecl(x) => {
                    let v = self.var(x.x());
                    instrs.push(Instr::VDecl(v, decode_ty(x.ty()), self.expr(x.e())));
                    x.b()
                }
                IrFnBodyView::Jdecl(x) => {
                    let j = idx(x.j());
                    let params = decode_params(x.xs());
                    for p in &params {
                        self.nvars = self.nvars.max(p.x + 1);
                    }
                    let ours = self.jps.len() as u32;
                    {
                        let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                        self.jps.push(None);
                    }
                    // The join point's body sees the join points declared before it, not itself.
                    let body = self.block(x.v());
                    self.jps[ours as usize] = Some(JoinPoint { params, body });
                    {
                        let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                        self.scope.push((j, ours));
                    }
                    x.b()
                }
                IrFnBodyView::Set(x) => {
                    instrs.push(Instr::Set(self.var(x.x()), idx(x.i()), self.arg(x.y())));
                    x.b()
                }
                IrFnBodyView::SetTag(x) => {
                    instrs.push(Instr::SetTag(self.var(x.x()), idx(x.cidx())));
                    x.b()
                }
                IrFnBodyView::Uset(x) => {
                    instrs.push(Instr::USet(self.var(x.x()), idx(x.i()), self.var(x.y())));
                    x.b()
                }
                IrFnBodyView::Sset(x) => {
                    instrs.push(Instr::SSet(self.var(x.x()), idx(x.i()), idx(x.offset()), self.var(x.y()), decode_ty(x.ty())));
                    x.b()
                }
                IrFnBodyView::Inc(x) => {
                    instrs.push(Instr::Inc(self.var(x.x()), idx(x.n()), x.c()));
                    x.b()
                }
                IrFnBodyView::Dec(x) => {
                    instrs.push(Instr::Dec(self.var(x.x()), idx(x.n()), x.c()));
                    x.b()
                }
                IrFnBodyView::Del(x) => {
                    instrs.push(Instr::Del(self.var(x.x())));
                    x.b()
                }
                IrFnBodyView::Case(x) => {
                    let v = self.var(x.x());
                    let ty = decode_ty(x.x_type());
                    let mut tid = x.tid();
                    let mut alts = Vec::new();
                    for a in x.cs().iter() {
                        match a.view() {
                            IrAltView::Ctor(c) => {
                                let info = c.info();
                                // A constructor's name is its type's, one component longer, and one more for the
                                // implementation of a type with computed fields (`Lean.Expr.const._impl`).
                                fn prefix(n: Ref<'_, lean::Name>) -> Option<(Ref<'_, lean::Name>, bool)> {
                                    match n.view() {
                                        NameView::Str(s) => Some((s.pre(), s.str().bytes() == b"_impl")),
                                        NameView::Num(m) => Some((m.pre(), false)),
                                        NameView::Anonymous => None,
                                    }
                                }
                                if let Some((pre, implemented)) = prefix(info.name()) {
                                    tid = pre;
                                    if implemented && let Some((pre, _)) = prefix(tid) { tid = pre; }
                                }
                                let scalar = [info.size(), info.usize(), info.ssize()].into_iter().all(|k| idx(k) == 0);
                                alts.push((Some(idx(info.cidx())), scalar, self.block(c.b())));
                            }
                            IrAltView::Default(d) => alts.push((None, false, self.block(d.b()))),
                        }
                    }
                    break Term::Case(tid.to_owned(), v, ty, alts);
                }
                IrFnBodyView::Ret(x) => break Term::Ret(self.arg(x.x())),
                IrFnBodyView::Jmp(x) => {
                    let j = idx(x.j());
                    let ours = self.scope.iter().rev().find(|s| s.0 == j).unwrap_or_else(|| panic!("jump to undeclared block_{j}")).1;
                    break Term::Jmp(ours, self.args(x.ys()));
                }
                IrFnBodyView::Unreachable => break Term::Unreachable,
            };
        };
        self.scope.truncate(depth);
        Block { instrs, term: Box::new(term) }
    }
}

/// The body of `head`, a declaration Lean defines, with its function names resolved by `r`.
pub fn decode_code<R: Resolve>(head: &DeclHead, r: &mut R) -> Code {
    let mut d = Dec { r, jps: Vec::new(), scope: Vec::new(), nvars: 0 };
    for p in &head.params {
        d.nvars = d.nvars.max(p.x + 1);
    }
    let body = d.block(head.body().expect("a declaration Lean defines"));
    let nvars = d.nvars;
    Code { body, jps: d.jps.into_iter().map(|j| j.unwrap()).collect(), nvars, params: head.params.iter().map(|p| p.x).collect() }
}

pub fn ty_string(t: &Ty) -> &'static str {
    match t {
        Ty::Float => "float",
        Ty::U8 => "u8",
        Ty::U16 => "u16",
        Ty::U32 => "u32",
        Ty::U64 => "u64",
        Ty::USize => "usize",
        Ty::Erased => "◾",
        Ty::Object => "obj",
        Ty::TObject => "tobj",
        Ty::Float32 => "float32",
        Ty::Struct => "struct",
        Ty::Union => "union",
        Ty::Tagged => "tagged",
        Ty::Void => "void",
    }
}

pub fn head_string(h: &DeclHead) -> String {
    let mut s = format!("def {}", crate::name::to_string(h.name()));
    for p in &h.params {
        s += &format!(" (x_{} : {}{})", p.x, if p.borrow { "@& " } else { "" }, ty_string(&p.ty));
    }
    s += &format!(" : {}", ty_string(&h.ret));
    s
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_packed_signature_unpacks_to_the_one_packed() {
        let params = vec![Param { x: 0, borrow: true, ty: Ty::Object }, Param { x: 7, borrow: false, ty: Ty::U64 },
            Param { x: 70_000, borrow: false, ty: Ty::Struct }];
        let dummy = Obj::<lean::IrDecl>::fdecl(
            Obj::<lean::Name>::anonymous_impl(),
            Obj::<Array<lean::IrParam>>::empty(),
            Obj::<lean::IrType>::object(),
            Obj::<lean::IrFnBody>::unreachable(),
            Obj::<lean::IrDeclInfo>::new(Obj::none(), Obj::small(0), Obj::small(0)),
        ).persist();
        for (ret, ext) in [(Ty::Tagged, None), (Ty::Void, Some(vec!["lean_io_prim".to_string(), String::new()]))] {
            let head = DeclHead::new(Obj::<lean::Name>::anonymous_impl().persist(), params.clone(), ret, ext.clone());
            let mut packed = Vec::new();
            head.pack(&mut packed);
            packed.push(0xff);
            let back = DeclHead::unpack(&packed, dummy);
            assert_eq!(back.ret, ret);
            assert_eq!(back.ext, ext);
            assert_eq!(back.params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>(),
                params.iter().map(|p| (p.x, p.borrow, p.ty)).collect::<Vec<_>>());
            let leaked: &'static [u8] = Box::leak(packed.into_boxed_slice());
            let table = register_packed_signatures(leaked);
            let head = Head::from_image_packed(dummy, table, 0);
            assert_eq!(head.is_extern(), ext.is_some());
        }
    }

    #[test]
    fn signatures_decode_on_use_and_keep_generated_sources_alive() {
        let declaration = Obj::<lean::IrDecl>::fdecl(
            Obj::<lean::Name>::of_str("Deferred.signature"),
            Obj::<Array<lean::IrParam>>::empty(),
            Obj::<lean::IrType>::object(),
            Obj::<lean::IrFnBody>::unreachable(),
            Obj::<lean::IrDeclInfo>::new(Obj::none(), Obj::small(0), Obj::small(0)),
        );
        let mut head = Head::new(declaration);
        assert!(head.decoded_ref().is_none());
        assert!(!head.is_extern());
        assert!(head.extern_symbols().is_none());
        assert!(head.decoded_ref().is_none());
        let mut packed_uncached = Vec::new();
        head.pack_uncached(&mut packed_uncached);
        assert!(head.decoded_ref().is_none(), "pack_uncached must not populate decoded cache");
        assert!(head.params.is_empty());
        let mut packed_cached = Vec::new();
        head.pack(&mut packed_cached);
        assert_eq!(packed_uncached, packed_cached);
        assert_eq!(crate::name::to_string(head.name()), "Deferred.signature");
        assert!(head.ret.is_obj());
        let decoded = head.decoded_ref().unwrap() as *const DeclHead;
        head.ret = Ty::Erased;
        assert_eq!(decoded, &*head as *const DeclHead);
        assert!(!head.ret.is_obj());
        let mut changed = head.clone();
        changed.ret = Ty::Object;
        assert!(changed.ret.is_obj());
        assert!(!head.ret.is_obj());
    }

    #[test]
    fn heap_ir_literals_survive_repeated_owned_uses() {
        let local = Obj::<Str>::string_of("local");
        let local_addr = local.borrow().addr();
        let lit = lasting_str(local.borrow());
        assert_eq!(lit.addr(), local_addr);
        assert!(lit.is_persistent());

        let shared = Obj::<Str>::string_of(" ");
        shared.mark_mt();
        let literal = lasting_str(shared.borrow());
        assert_ne!(literal.addr(), shared.borrow().addr());
        assert!(literal.is_persistent());
        drop(shared);
        for _ in 0..8 { drop(literal.to_owned()); }
        assert_eq!(literal.as_str(), " ");

        let shared_num = Obj::<Nat>::of_big(num_bigint::BigInt::from(u64::MAX));
        shared_num.mark_mt();
        let number = lasting_nat(shared_num.borrow());
        assert_ne!(number.addr(), shared_num.borrow().addr());
        assert!(number.is_persistent());
        drop(shared_num);
        for _ in 0..8 { drop(number.to_owned()); }
        assert_eq!(number.big(), num_bigint::BigInt::from(u64::MAX));
    }

    #[test]
    fn decl_head_reads_sorry_dep_from_fdecl_info() {
        let name = Obj::<lean::Name>::of_str("Test.foo");
        let params = Obj::<Array<lean::IrParam>>::empty();
        let ret = Obj::<lean::IrType>::object();
        let body = Obj::<lean::IrFnBody>::unreachable();
        let clean = Obj::<lean::IrDecl>::fdecl(
            name.clone(), params.clone(), ret.clone(), body.clone(), Obj::<lean::IrDeclInfo>::new(Obj::none(), Obj::small(0), Obj::small(0)),
        );
        assert_eq!(decode_head(clean.borrow()).sorry_dep(), None);

        let culprit = Obj::<lean::Name>::of_str("Test.hasSorry");
        let dirty = Obj::<lean::IrDecl>::fdecl(
            name, params, ret, body, Obj::<lean::IrDeclInfo>::new(Obj::some(culprit), Obj::small(0), Obj::small(0)),
        );
        assert_eq!(decode_head(dirty.borrow()).sorry_dep().as_deref(), Some("Test.hasSorry"));
    }
}
