//! Copy-on-write data in immutable environment snapshots.
use std::{ops::{Deref, DerefMut}, rc::Rc};
use std::sync::atomic::{AtomicBool, Ordering};

pub use leap_sys::allocator::{retire_published, retire_published_generation, retire_published_slice};

static ZYGOTE_MODE: AtomicBool = AtomicBool::new(false);

/// Mark whether the current process is the post-base zygote (between `Zygote::freeze_base` and
/// lane teardown). In zygote mode, `Shared` and the 3-tier frozen collections mutate dedicated
/// owned post-base storage in place without `Box::leak` or `Rc` refcounts, and forked lanes call
/// `freeze_in_lane` / `layer_for_lane` once after fork to borrow that storage read-only.
pub fn set_zygote_mode(on: bool) {
    ZYGOTE_MODE.store(on, Ordering::Release);
}

#[inline(always)]
pub fn in_zygote_mode() -> bool {
    ZYGOTE_MODE.load(Ordering::Relaxed) && !leap_sys::allocator::in_module_thread()
}

#[derive(Debug)]
pub enum Shared<T: 'static> {
    Live(Rc<T>),
    Zygote(Box<T>, u32),
    Frozen(&'static T),
    #[doc(hidden)]
    Moved,
}

impl<T: PartialEq + 'static> PartialEq for Shared<T> {
    fn eq(&self, other: &Self) -> bool { **self == **other }
}
impl<T: Eq + 'static> Eq for Shared<T> {}

impl<T: serde::Serialize + 'static> serde::Serialize for Shared<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        (**self).serialize(serializer)
    }
}
impl<'de, T: serde::Deserialize<'de> + 'static> serde::Deserialize<'de> for Shared<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        T::deserialize(deserializer).map(Shared::from)
    }
}

impl<T: Clone + 'static> Clone for Shared<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        match self {
            Self::Live(rc) => {
                if leap_sys::allocator::zygote_routing() {
                    if !leap_sys::allocator::in_publish_mode() {
                        // Inside `enter_zygote_private()` (or a module thread): never leak private
                        // clones into `pub_dense`. If `rc` already lives in `priv_arena`, share its
                        // refcount directly; otherwise deep-clone into the private heap so pre-freeze
                        // base refcounts are never dirtied.
                        if leap_sys::allocator::is_priv_ptr(Rc::as_ptr(rc) as *const u8)
                            || leap_sys::allocator::in_module_thread()
                        {
                            return Self::Live(rc.clone());
                        }
                        return Self::Live(Rc::new((**rc).clone()));
                    }
                    let _shared = leap_sys::allocator::enter_zygote_shared();
                    let _kind = leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_CLONE);
                    let p0 = if leap_sys::allocator::pub_trace() { leap_sys::allocator::pub_used_bytes() } else { 0 };
                    let out = Self::Frozen(Box::leak(Box::new((**rc).clone())));
                    if leap_sys::allocator::pub_trace() {
                        let p1 = leap_sys::allocator::pub_used_bytes();
                        if p1 > p0 + 16 * 1024 {
                            eprintln!("[pub-shared-clone-live] {} +{:.2} MiB", std::any::type_name::<T>(), (p1 - p0) as f64 / (1024.0 * 1024.0));
                        }
                    }
                    out
                } else if in_zygote_mode() {
                    Self::Frozen(Box::leak(Box::new((**rc).clone())))
                } else {
                    Self::Live(rc.clone())
                }
            }
            Self::Zygote(b, _) => {
                if leap_sys::allocator::zygote_routing() && !leap_sys::allocator::in_publish_mode() {
                    return Self::Live(Rc::new((**b).clone()));
                }
                if in_zygote_mode() {
                    let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                    let _kind = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_CLONE));
                    let p0 = if leap_sys::allocator::pub_trace() { leap_sys::allocator::pub_used_bytes() } else { 0 };
                    let out = Self::Zygote(Box::new((**b).clone()), leap_sys::allocator::publish_epoch() as u32);
                    if leap_sys::allocator::pub_trace() {
                        let p1 = leap_sys::allocator::pub_used_bytes();
                        if p1 > p0 + 16 * 1024 {
                            eprintln!("[pub-shared-clone-zygote] {} +{:.2} MiB", std::any::type_name::<T>(), (p1 - p0) as f64 / (1024.0 * 1024.0));
                        }
                    }
                    out
                } else {
                    Self::Live(Rc::new((**b).clone()))
                }
            }
            Self::Frozen(r) => Self::Frozen(*r),
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }
}
/// Copy-on-read string that drops all reference-count writes once frozen before `fork()`.
pub enum SharedStr {
    Live(Rc<str>),
    Frozen(&'static str),
}

impl SharedStr {
    #[inline]
    pub fn as_str(&self) -> &str {
        match self {
            Self::Live(r) => r,
            Self::Frozen(s) => s,
        }
    }

    pub fn freeze(&mut self) {
        if let Self::Live(r) = self {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            let leaked: &'static str = Box::leak(Box::<str>::from(&**r));
            *self = Self::Frozen(leaked);
        }
    }
}

impl Clone for SharedStr {
    #[inline]
    fn clone(&self) -> Self {
        match self {
            Self::Live(r) => Self::Live(Rc::clone(r)),
            Self::Frozen(s) => Self::Frozen(*s),
        }
    }
}

impl Default for SharedStr {
    #[inline]
    fn default() -> Self {
        Self::Frozen("")
    }
}

impl std::ops::Deref for SharedStr {
    type Target = str;
    #[inline]
    fn deref(&self) -> &str { self.as_str() }
}

impl AsRef<str> for SharedStr {
    #[inline]
    fn as_ref(&self) -> &str { self.as_str() }
}

impl std::borrow::Borrow<str> for SharedStr {
    #[inline]
    fn borrow(&self) -> &str { self.as_str() }
}

impl PartialEq for SharedStr {
    #[inline]
    fn eq(&self, other: &Self) -> bool { self.as_str() == other.as_str() }
}
impl Eq for SharedStr {}

impl PartialEq<str> for SharedStr {
    #[inline]
    fn eq(&self, other: &str) -> bool { self.as_str() == other }
}
impl PartialEq<&str> for SharedStr {
    #[inline]
    fn eq(&self, other: &&str) -> bool { self.as_str() == *other }
}
impl PartialOrd for SharedStr {
    #[inline]
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> { Some(self.cmp(other)) }
}
impl Ord for SharedStr {
    #[inline]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering { self.as_str().cmp(other.as_str()) }
}

impl std::hash::Hash for SharedStr {
    #[inline]
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) { self.as_str().hash(state); }
}

impl std::fmt::Debug for SharedStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Debug::fmt(self.as_str(), f) }
}

impl std::fmt::Display for SharedStr {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result { std::fmt::Display::fmt(self.as_str(), f) }
}

impl From<&str> for SharedStr {
    #[inline]
    fn from(s: &str) -> Self { Self::Live(Rc::from(s)) }
}
impl From<String> for SharedStr {
    #[inline]
    fn from(s: String) -> Self { Self::Live(Rc::from(s)) }
}
impl From<Rc<str>> for SharedStr {
    #[inline]
    fn from(r: Rc<str>) -> Self { Self::Live(r) }
}
impl From<Box<str>> for SharedStr {
    #[inline]
    fn from(b: Box<str>) -> Self { Self::Live(Rc::from(b)) }
}

impl serde::Serialize for SharedStr {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> serde::Deserialize<'de> for SharedStr {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let s = String::deserialize(deserializer)?;
        Ok(Self::from(s))
    }
}

impl<T: Default + 'static> Default for Shared<T> {
    fn default() -> Self { Self::from(T::default()) }
}
impl<T: 'static> From<T> for Shared<T> {
    fn from(value: T) -> Self {
        if in_zygote_mode() {
            Self::Zygote(Box::new(value), leap_sys::allocator::publish_epoch() as u32)
        } else {
            Self::Live(Rc::new(value))
        }
    }
}
impl<T: 'static> Shared<T> {
    /// Create an immutable `Shared` value that is frozen directly when publishing in zygote mode
    /// (both with `zygote_routing()` on and in M1a with routing off), so subsequent clones copy only a reference.
    #[inline]
    pub fn immutable(value: T) -> Self {
        if in_zygote_mode() && (!leap_sys::allocator::zygote_routing() || leap_sys::allocator::in_publish_mode()) {
            Self::Frozen(Box::leak(Box::new(value)))
        } else {
            Self::from(value)
        }
    }

    /// Whether `a` and `b` are the same value, not copies: no change made through either since one was cloned from
    /// the other.
    #[inline]
    pub fn into_inner(self) -> T where T: Clone {
        match self {
            Self::Live(r) => Rc::try_unwrap(r).unwrap_or_else(|r| (*r).clone()),
            Self::Zygote(b, _) => *b,
            Self::Frozen(r) => r.clone(),
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }

    #[inline]
    pub fn frozen_ref(&self) -> Option<&'static T> {
        match self {
            Self::Frozen(r) => Some(*r),
            Self::Live(_) | Self::Zygote(_, _) => None,
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }

    #[inline]
    pub fn make_mut(&mut self) -> &mut T where T: Clone {
        &mut **self
    }

    #[inline(always)]
    pub fn ptr_eq(a: &Self, b: &Self) -> bool { std::ptr::eq(&**a as *const T, &**b as *const T) }
    /// The identity of this value, which does not keep it: a change made through the value's only owner makes it
    /// another value, as a clone does.
    pub fn identity(this: &Self) -> Identity<T> {
        match this {
            Self::Live(rc) => Identity::Live(Rc::downgrade(rc)),
            Self::Zygote(b, _) => Identity::Frozen(&**b as *const T),
            Self::Frozen(r) => Identity::Frozen(*r as *const T),
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }
    /// In the zygote, before the value is handed out by `clone`: frozen in the publish arena, so that its clones copy a
    /// reference and a live value's count, on a page lanes map, is not written again. Elsewhere it changes nothing.
    pub fn publish(&mut self) where T: Clone {
        if !in_zygote_mode() { return; }
        match self {
            Self::Live(rc) => {
                let frozen: &'static T = {
                    let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                    Box::leak(Box::new((**rc).clone()))
                };
                let Self::Live(rc) = std::mem::replace(self, Self::Frozen(frozen)) else { unreachable!() };
                std::mem::forget(rc);
            }
            Self::Zygote(..) => self.freeze(),
            Self::Frozen(_) => {}
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }

    /// Freeze this value once in `freeze_base()` before the first `fork()`.
    #[inline]
    pub fn is_frozen(&self) -> bool {
        matches!(self, Self::Frozen(_))
    }

    pub fn freeze(&mut self) where T: 'static {
        match self {
            Self::Live(rc) => {
                let leaked: &'static Rc<T> = Box::leak(Box::new(rc.clone()));
                let r: &'static T = &**leaked;
                *self = Self::Frozen(r);
            }
            Self::Zygote(_, _) => {
                let Self::Zygote(b, _) = std::mem::replace(self, Self::Moved) else { unreachable!() };
                *self = Self::Frozen(Box::leak(b));
            }
            Self::Frozen(_) => {}
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }

    #[inline]
    pub fn layer_for_lane(&mut self) where T: 'static {
        self.freeze_in_lane();
    }

    /// Freeze an inherited `Live` or `Zygote` handle inside a forked lane without touching any
    /// inherited refcount or heap page (only the lane-local `Shared` shell is rewritten).
    pub fn freeze_in_lane(&mut self) where T: 'static {
        match self {
            Self::Live(_) => {
                let Self::Live(rc) = std::mem::replace(self, Self::Moved) else { unreachable!() };
                let leaked: &'static Rc<T> = Box::leak(Box::new(rc));
                *self = Self::Frozen(&**leaked);
            }
            Self::Zygote(_, _) => {
                let Self::Zygote(b, _) = std::mem::replace(self, Self::Moved) else { unreachable!() };
                *self = Self::Frozen(Box::leak(b));
            }
            Self::Frozen(_) => {}
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }

    /// Mutate the inner value before freezing (for recursively freezing nested `Shared` / `FrozenMap` fields).
    pub fn freeze_with(&mut self, f: impl FnOnce(&mut T)) where T: Clone + 'static {
        match self {
            Self::Live(rc) => {
                f(Rc::make_mut(rc));
                self.freeze();
            }
            Self::Zygote(b, ep) => {
                if leap_sys::allocator::zygote_routing() && (*ep as u64) < leap_sys::allocator::publish_epoch() {
                    self.freeze();
                } else {
                    f(b);
                    self.freeze();
                }
            }
            Self::Frozen(_) => {}
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }

    /// Return a mutable reference only if this is a uniquely owned handle (never clones or mutates `Frozen`).
    #[inline]
    pub fn is_stale_zygote(&self) -> bool {
        matches!(self, Self::Zygote(_, ep) if leap_sys::allocator::zygote_routing() && (*ep as u64) < leap_sys::allocator::publish_epoch())
    }

    #[inline]
    pub fn into_zygote_box(self) -> Option<Box<T>> {
        match self {
            Self::Zygote(b, _) => Some(b),
            _ => None,
        }
    }

    /// Take this `Shared<T>` temporarily (leaving a zero-allocation `Moved` placeholder) to split
    /// a struct borrow without allocating a throwaway `T::default()` in the publish arena. The
    /// caller must restore `self` before reading or dropping it.
    #[inline]
    pub fn take_placeholder(&mut self) -> Self {
        std::mem::replace(self, Self::Moved)
    }

    /// Thaw a uniquely-owned `Shared<T>` (never cloned into long-lived publisher snapshots) into
    /// `pub_eph` so replaced `Box<T>` shells are reclaimed once older generation leases end.
    pub fn thaw_ephemeral(&mut self) where T: Clone + 'static {
        if !leap_sys::allocator::zygote_routing() || !in_zygote_mode() {
            return;
        }
        match self {
            Self::Frozen(r) => {
                let old_ptr = *r as *const T;
                let val = (*r).clone();
                let b = {
                    let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                    let _kind = leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_THAW);
                    Box::new(val)
                };
                retire_published(old_ptr, true);
                *self = Self::Zygote(b, leap_sys::allocator::publish_epoch() as u32);
            }
            Self::Zygote(b, ep) if (*ep as u64) < leap_sys::allocator::publish_epoch() => {
                let cur = leap_sys::allocator::publish_epoch();
                let val = (**b).clone();
                let fresh = {
                    let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                    let _kind = leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_EPOCH);
                    Box::new(val)
                };
                let old = std::mem::replace(b, fresh);
                let old_ptr = &*old as *const T;
                std::mem::forget(old);
                retire_published(old_ptr, true);
                *ep = cur as u32;
            }
            _ => {}
        }
    }

    #[inline(always)]
    pub fn unique_mut(&mut self) -> Option<&mut T> {
        match self {
            Self::Live(rc) => Rc::get_mut(rc),
            Self::Zygote(b, ep) => {
                if leap_sys::allocator::zygote_routing() && (*ep as u64) < leap_sys::allocator::publish_epoch() {
                    None
                } else {
                    Some(&mut **b)
                }
            }
            Self::Frozen(_) => None,
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }
}

/// A value's identity ([`Shared::identity`]): its allocation stays reserved, so no other value takes its address.
pub enum Identity<T> {
    Live(std::rc::Weak<T>),
    Frozen(*const T),
}

impl<T: 'static> Identity<T> {
    /// Whether `value` is the value this identifies.
    pub fn is(&self, value: &Shared<T>) -> bool {
        let vp = &**value as *const T;
        match self {
            Self::Live(w) => std::ptr::eq(w.as_ptr(), vp),
            Self::Frozen(p) => std::ptr::eq(*p, vp),
        }
    }
}
impl<T: 'static> Deref for Shared<T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &T {
        match self {
            Self::Live(rc) => rc,
            Self::Zygote(b, _) => b,
            Self::Frozen(r) => r,
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }
}
impl<T: Clone + 'static> DerefMut for Shared<T> {
    #[inline(always)]
    fn deref_mut(&mut self) -> &mut T {
        if let Self::Frozen(r) = self {
            let old_ptr = *r as *const T;
            *self = if in_zygote_mode() {
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                let _kind = leap_sys::allocator::zygote_routing().then(|| leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_THAW));
                let p0 = if leap_sys::allocator::pub_trace() { leap_sys::allocator::pub_used_bytes() } else { 0 };
                let b = Box::new((*r).clone());
                if leap_sys::allocator::pub_trace() {
                    let p1 = leap_sys::allocator::pub_used_bytes();
                    if p1 > p0 + 16 * 1024 {
                        eprintln!("[pub-shared-thaw] {} +{:.2} MiB", std::any::type_name::<T>(), (p1 - p0) as f64 / (1024.0 * 1024.0));
                    }
                }
                retire_published(old_ptr, false);
                Self::Zygote(b, leap_sys::allocator::publish_epoch() as u32)
            } else {
                Self::Live(Rc::new((*r).clone()))
            };
        }
        match self {
            Self::Live(rc) => Rc::make_mut(rc),
            Self::Zygote(b, ep) => {
                if leap_sys::allocator::zygote_routing() {
                    let cur = leap_sys::allocator::publish_epoch();
                    if (*ep as u64) < cur {
                        let _shared = leap_sys::allocator::enter_zygote_shared();
                        let _kind = leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_EPOCH);
                        let p0 = if leap_sys::allocator::pub_trace() { leap_sys::allocator::pub_used_bytes() } else { 0 };
                        let fresh = Box::new((**b).clone());
                        if leap_sys::allocator::pub_trace() {
                            let p1 = leap_sys::allocator::pub_used_bytes();
                            if p1 > p0 + 16 * 1024 {
                                eprintln!("[pub-shared-epoch] {} +{:.2} MiB", std::any::type_name::<T>(), (p1 - p0) as f64 / (1024.0 * 1024.0));
                            }
                        }
                        let old = std::mem::replace(b, fresh);
                        let old_ptr = &*old as *const T;
                        std::mem::forget(old);
                        retire_published(old_ptr, true);
                        *ep = cur as u32;
                    }
                }
                &mut **b
            }
            Self::Frozen(_) | Self::Moved => unreachable!(),
        }
    }
}
impl<'a, T: 'static> IntoIterator for &'a Shared<T> where &'a T: IntoIterator {
    type Item = <&'a T as IntoIterator>::Item;
    type IntoIter = <&'a T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&**self).into_iter() }
}
impl<'a, T: Clone + 'static> IntoIterator for &'a mut Shared<T> where &'a mut T: IntoIterator {
    type Item = <&'a mut T as IntoIterator>::Item;
    type IntoIter = <&'a mut T as IntoIterator>::IntoIter;
    fn into_iter(self) -> Self::IntoIter { (&mut **self).into_iter() }
}

impl<T: 'static, A> FromIterator<A> for Shared<T> where T: FromIterator<A> {
    fn from_iter<I: IntoIterator<Item = A>>(iter: I) -> Self { T::from_iter(iter).into() }
}

impl<T: Clone + 'static> Shared<Vec<T>> {
    /// Push `value` onto a `Shared<Vec<T>>`, avoiding the double-allocation (`Vec::clone` at exact
    /// `len` followed immediately by a capacity-doubling realloc) when cloning across publish epochs.
    #[inline]
    pub fn push_pub(&mut self, value: T, max_cap: usize) {
        if in_zygote_mode()
            && leap_sys::allocator::zygote_routing()
            && (self.is_stale_zygote() || self.is_frozen())
        {
            let _shared = leap_sys::allocator::enter_zygote_shared();
            let cur_len = self.len();
            let next_cap = (cur_len + 1).next_power_of_two().min(max_cap).max(cur_len + 1);
            let mut v = Vec::with_capacity(next_cap);
            v.extend_from_slice(self.as_slice());
            v.push(value);
            *self = Shared::from(v);
            return;
        }
        self.push(value);
    }

    /// Thaw a uniquely-owned `Shared<Vec<T>>` (such as `Held::flags` and its chunks) into
    /// `pub_eph`, retiring both the previous `Box<Vec<T>>` and its `Vec` buffer once older
    /// generation leases end.
    pub fn thaw_ephemeral_vec(&mut self) {
        if !leap_sys::allocator::zygote_routing() || !in_zygote_mode() {
            return;
        }
        if self.is_stale_zygote() || self.is_frozen() {
            let len = self.len();
            let mut v = {
                let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                let _kind = leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_THAW);
                Vec::with_capacity(len)
            };
            v.extend_from_slice(self.as_slice());
            let fresh = {
                let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                let _kind = leap_sys::allocator::enter_pub_kind(leap_sys::allocator::PUB_KIND_THAW);
                Shared::from(v)
            };
            let old = std::mem::replace(self, fresh);
            Self::retire_pub_vec(old);
        }
    }

    fn retire_pub_vec(old: Self) {
        match old {
            Self::Frozen(r) => {
                let box_ptr = r as *const Vec<T> as usize;
                let buf_ptr = r.as_ptr() as usize;
                let buf_bytes = r.capacity() * std::mem::size_of::<T>();
                retire_published_generation(box_ptr, std::mem::size_of::<Vec<T>>(), true);
                if buf_bytes > 0 {
                    retire_published_generation(buf_ptr, buf_bytes, true);
                }
            }
            Self::Zygote(b, _) => {
                let box_ptr = &*b as *const Vec<T> as usize;
                let buf_ptr = b.as_ptr() as usize;
                let buf_bytes = b.capacity() * std::mem::size_of::<T>();
                std::mem::forget(b);
                retire_published_generation(box_ptr, std::mem::size_of::<Vec<T>>(), true);
                if buf_bytes > 0 {
                    retire_published_generation(buf_ptr, buf_bytes, true);
                }
            }
            Self::Live(_) | Self::Moved => {}
        }
    }

    /// Push `value` onto an open `AppendVec`/`ChunkDir` backing `Shared<Vec<T>>`, routing
    /// mutable/replaceable allocations to `pub_eph` (or `pub_ded` when `dedicated` is true) so
    /// capacity-doubling reallocs and cross-epoch copies are reclaimed instead of leaking into
    /// immortal `pub_dense`.
    #[inline]
    fn push_pub_eph(&mut self, value: T, max_cap: usize, unique: bool, dedicated: bool) {
        if in_zygote_mode() && leap_sys::allocator::zygote_routing() {
            if self.is_stale_zygote() || self.is_frozen() {
                let cur_len = self.len();
                let next_cap = (cur_len + 1).next_power_of_two().min(max_cap).max(cur_len + 1);
                let mut v = {
                    let _g = if dedicated {
                        leap_sys::allocator::enter_zygote_dedicated_pages()
                    } else {
                        leap_sys::allocator::enter_zygote_ephemeral()
                    };
                    Vec::with_capacity(next_cap)
                };
                v.extend_from_slice(self.as_slice());
                v.push(value);
                let fresh = {
                    let _g = if dedicated {
                        leap_sys::allocator::enter_zygote_dedicated_pages()
                    } else {
                        leap_sys::allocator::enter_zygote_ephemeral()
                    };
                    Shared::from(v)
                };
                let old = std::mem::replace(self, fresh);
                if unique {
                    Self::retire_pub_vec(old);
                } else {
                    std::mem::forget(old);
                }
                return;
            }
            let _g = if dedicated {
                leap_sys::allocator::enter_zygote_dedicated_pages()
            } else {
                leap_sys::allocator::enter_zygote_ephemeral()
            };
            self.push(value);
            return;
        }
        self.push_pub(value, max_cap);
    }
}

#[cfg(test)]
const APPEND_CHUNK_SHIFT: usize = 4;
#[cfg(test)]
const APPEND_CHUNK_LEN: usize = 1 << APPEND_CHUNK_SHIFT;
const APPEND_DIR_SHIFT: usize = 6;
const APPEND_DIR_LEN: usize = 1 << APPEND_DIR_SHIFT;
const APPEND_DIR_MASK: usize = APPEND_DIR_LEN - 1;

/// Choose chunk shift based on `size_of::<T>()` so large elements (such as `discr::Node`, ~72-88 B)
/// use small 8-element chunks (~640 B instead of 5 KiB) to slash epoch-boundary CoW amplification,
/// while small elements (`u32`, `Name`, etc.) use 16-element chunks (4× less tail-clone churn).
#[inline(always)]
const fn chunk_shift_for<T>() -> usize {
    let sz = std::mem::size_of::<T>();
    if sz >= 48 {
        3
    } else {
        4
    }
}

/// Two-level copy-on-write directory of full leaf chunks (`64 × 64 = 4,096` elements per top-level
/// directory entry) so epoch-boundary clones in a frozen zygote stay O(1) (~1–4 KiB) even for
/// multi-hundred-thousand-element discrimination tries.
struct ChunkDir<U: Clone + 'static> {
    blocks: Option<Shared<Vec<Shared<Vec<U>>>>>,
    tail: Option<Shared<Vec<U>>>,
    blocks_aliased: std::cell::Cell<bool>,
    tail_aliased: std::cell::Cell<bool>,
    tail_in_eph: bool,
}

impl<U: Clone + 'static> Clone for ChunkDir<U> {
    fn clone(&self) -> Self {
        let b_frozen = self.blocks.as_ref().is_some_and(Shared::is_frozen);
        let t_frozen = self.tail.as_ref().is_some_and(Shared::is_frozen);
        if in_zygote_mode() {
            if b_frozen { self.blocks_aliased.set(true); }
            if t_frozen { self.tail_aliased.set(true); }
        }
        Self {
            blocks: self.blocks.clone(),
            tail: self.tail.clone(),
            blocks_aliased: std::cell::Cell::new(b_frozen),
            tail_aliased: std::cell::Cell::new(t_frozen),
            tail_in_eph: self.tail_in_eph,
        }
    }
}

impl<U: Clone + 'static> Default for ChunkDir<U> {
    fn default() -> Self {
        Self {
            blocks: None,
            tail: None,
            blocks_aliased: std::cell::Cell::new(false),
            tail_aliased: std::cell::Cell::new(false),
            tail_in_eph: false,
        }
    }
}

impl<U: Clone + 'static> ChunkDir<U> {
    fn freeze_with(&mut self, mut f: impl FnMut(&mut U)) {
        if let Some(blocks) = &mut self.blocks {
            blocks.freeze_with(|blocks| {
                for b in blocks.iter_mut() {
                    b.freeze_with(|items| {
                        for u in items.iter_mut() {
                            f(u);
                        }
                    });
                }
            });
        }
        if let Some(tail) = &mut self.tail {
            tail.freeze_with(|items| {
                for u in items.iter_mut() {
                    f(u);
                }
            });
        }
    }
    fn layer_for_lane(&mut self) {
        if let Some(blocks) = &mut self.blocks { blocks.freeze_in_lane(); }
        if let Some(tail) = &mut self.tail { tail.freeze_in_lane(); }
    }
    #[inline]
    fn len(&self) -> usize {
        (self.blocks.as_ref().map_or(0, |b| b.len()) << APPEND_DIR_SHIFT)
            + self.tail.as_ref().map_or(0, |t| t.len())
    }
    #[inline]
    fn is_empty(&self) -> bool {
        self.blocks.as_ref().is_none_or(|b| b.is_empty())
            && self.tail.as_ref().is_none_or(|t| t.is_empty())
    }
    #[inline]
    fn ptr_eq(&self, other: &Self) -> bool {
        let b_eq = match (&self.blocks, &other.blocks) {
            (Some(a), Some(b)) => Shared::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        let t_eq = match (&self.tail, &other.tail) {
            (Some(a), Some(b)) => Shared::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        b_eq && t_eq
    }
    #[inline(always)]
    fn get(&self, c: usize) -> Option<&U> {
        let b = c >> APPEND_DIR_SHIFT;
        let n = self.blocks.as_ref().map_or(0, |bl| bl.len());
        if b < n {
            self.blocks.as_ref().unwrap()[b].get(c & APPEND_DIR_MASK)
        } else if b == n {
            self.tail.as_ref()?.get(c & APPEND_DIR_MASK)
        } else {
            None
        }
    }
    #[inline]
    fn get_mut(&mut self, c: usize) -> Option<&mut U> {
        let b = c >> APPEND_DIR_SHIFT;
        let n = self.blocks.as_ref().map_or(0, |bl| bl.len());
        if b < n {
            self.blocks.as_mut().unwrap()[b].get_mut(c & APPEND_DIR_MASK)
        } else if b == n {
            self.tail.as_mut()?.get_mut(c & APPEND_DIR_MASK)
        } else {
            None
        }
    }
    #[inline]
    fn compact_full_tail(&mut self, freeze: bool) -> Shared<Vec<U>> {
        let old = self.tail.take().expect("full ChunkDir tail");
        self.tail_aliased.set(false);
        let in_eph = std::mem::replace(&mut self.tail_in_eph, false);
        if in_eph && in_zygote_mode() && leap_sys::allocator::zygote_routing() {
            let mut dense_v = Vec::with_capacity(APPEND_DIR_LEN);
            match old {
                Shared::Zygote(mut b, _) => {
                    dense_v.extend(b.drain(..));
                    drop(b);
                }
                other => {
                    dense_v.extend_from_slice(other.as_slice());
                    std::mem::forget(other);
                }
            }
            return if freeze {
                Shared::Frozen(Box::leak(Box::new(dense_v)))
            } else {
                Shared::from(dense_v)
            };
        }
        let mut full = old;
        if freeze && in_zygote_mode() {
            full.freeze();
        }
        full
    }
    #[inline]
    fn push_block_pub(&mut self, full: Shared<Vec<U>>) {
        if let Some(blocks) = &mut self.blocks {
            let unique_blocks = !self.blocks_aliased.get();
            let b_replaced = blocks.is_stale_zygote() || blocks.is_frozen();
            blocks.push_pub_eph(full, usize::MAX, unique_blocks, true);
            if b_replaced {
                self.blocks_aliased.set(false);
            }
        } else {
            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
            let mut v = Vec::with_capacity(4);
            v.push(full);
            self.blocks = Some(Shared::from(v));
            self.blocks_aliased.set(false);
        }
    }
    #[inline]
    fn push(&mut self, val: U) {
        if in_zygote_mode() && leap_sys::allocator::zygote_routing() {
            if let Some(tail) = &mut self.tail {
                let unique_tail = !self.tail_aliased.get();
                let replaced = tail.is_stale_zygote() || tail.is_frozen();
                if replaced || self.tail_in_eph {
                    tail.push_pub_eph(val, APPEND_DIR_LEN, unique_tail, false);
                    if replaced {
                        self.tail_aliased.set(false);
                        self.tail_in_eph = true;
                    }
                } else {
                    tail.push(val);
                }
            } else {
                let mut v = Vec::with_capacity(4.min(APPEND_DIR_LEN));
                v.push(val);
                self.tail = Some(Shared::from(v));
                self.tail_aliased.set(false);
                self.tail_in_eph = false;
            }
            if self.tail.as_ref().is_some_and(|t| t.len() == APPEND_DIR_LEN) {
                let full = self.compact_full_tail(true);
                self.push_block_pub(full);
            }
            return;
        }
        let tail = self.tail.get_or_insert_with(|| Shared::from(Vec::new()));
        tail.push_pub(val, APPEND_DIR_LEN);
        if tail.len() == APPEND_DIR_LEN {
            let full = self.compact_full_tail(true);
            let blocks = self.blocks.get_or_insert_with(|| Shared::from(Vec::new()));
            blocks.push_pub(full, usize::MAX);
        }
    }
    #[inline]
    fn push_nested(&mut self, val: U) {
        if in_zygote_mode() && leap_sys::allocator::zygote_routing() {
            if let Some(tail) = &mut self.tail {
                let unique_tail = !self.tail_aliased.get();
                let replaced = tail.is_stale_zygote() || tail.is_frozen();
                if replaced || self.tail_in_eph {
                    tail.push_pub_eph(val, APPEND_DIR_LEN, unique_tail, false);
                    if replaced {
                        self.tail_aliased.set(false);
                        self.tail_in_eph = true;
                    }
                } else {
                    tail.push(val);
                }
            } else {
                let mut v = Vec::with_capacity(4.min(APPEND_DIR_LEN));
                v.push(val);
                self.tail = Some(Shared::from(v));
                self.tail_aliased.set(false);
                self.tail_in_eph = false;
            }
            if self.tail.as_ref().is_some_and(|t| t.len() == APPEND_DIR_LEN) {
                let full = self.compact_full_tail(false);
                self.push_block_pub(full);
            }
            return;
        }
        let tail = self.tail.get_or_insert_with(|| Shared::from(Vec::new()));
        tail.push_pub(val, APPEND_DIR_LEN);
        if tail.len() == APPEND_DIR_LEN {
            let full = self.compact_full_tail(false);
            let blocks = self.blocks.get_or_insert_with(|| Shared::from(Vec::new()));
            blocks.push_pub(full, usize::MAX);
        }
    }
    fn freeze_open_with(&mut self, mut f: impl FnMut(&mut U)) {
        if let Some(blocks) = &mut self.blocks && !blocks.is_frozen() {
            blocks.freeze_with(|blocks| {
                for b in blocks.iter_mut() {
                    if !b.is_frozen() {
                        b.freeze_with(|items| {
                            for u in items.iter_mut() {
                                f(u);
                            }
                        });
                    }
                }
            });
        }
        if let Some(tail) = &mut self.tail && !tail.is_frozen() {
            tail.freeze_with(|tail| {
                for u in tail.iter_mut() {
                    f(u);
                }
            });
        }
    }
    fn pop(&mut self) -> Option<U> {
        if let Some(tail) = &mut self.tail && let Some(v) = tail.pop() {
            return Some(v);
        }
        if let Some(blocks) = &mut self.blocks && let Some(mut last) = blocks.pop() {
            let v = last.pop();
            self.tail = Some(last);
            self.tail_aliased.set(true);
            return v;
        }
        None
    }
    fn clear(&mut self) {
        self.blocks = None;
        self.tail = None;
        self.blocks_aliased.set(false);
        self.tail_aliased.set(false);
        self.tail_in_eph = false;
    }
    fn truncate(&mut self, len: usize) {
        if len >= self.len() { return; }
        let full = len >> APPEND_DIR_SHIFT;
        let tail_len = len & APPEND_DIR_MASK;
        let n_blocks = self.blocks.as_ref().map_or(0, |b| b.len());
        if full < n_blocks {
            let blocks = self.blocks.as_mut().unwrap();
            if tail_len == 0 {
                blocks.truncate(full);
                self.tail = None;
                self.tail_aliased.set(false);
            } else {
                let mut new_tail = blocks[full].clone();
                new_tail.truncate(tail_len);
                blocks.truncate(full);
                self.tail = Some(new_tail);
                self.tail_aliased.set(true);
            }
        } else if let Some(tail) = &mut self.tail {
            tail.truncate(tail_len);
        }
    }
    fn iter(&self) -> impl Iterator<Item = &U> {
        self.blocks.iter().flat_map(|bl| bl.iter()).flat_map(|b| b.iter())
            .chain(self.tail.iter().flat_map(|t| t.iter()))
    }
    fn iter_mut(&mut self) -> impl Iterator<Item = &mut U> {
        self.blocks.iter_mut().flat_map(|bl| bl.iter_mut()).flat_map(|b| b.iter_mut())
            .chain(self.tail.iter_mut().flat_map(|t| t.iter_mut()))
    }
}

/// A flat immutable prefix plus two-level fixed-size copy-on-write chunks and an open tail for O(1) indexing and
/// O(1) declaration-time environment snapshots without RRB tree traversal.
pub struct AppendVec<T: Clone + 'static> {
    base: Shared<Vec<T>>,
    /// Frozen full chunks of exactly `APPEND_CHUNK_LEN` elements each, organized in a 2-level directory.
    chunks: ChunkDir<Shared<Vec<T>>>,
    /// Open tail with `tail.len() < APPEND_CHUNK_LEN` (`None` when empty to avoid allocating empty boxes).
    tail: Option<Shared<Vec<T>>>,
    len: usize,
    tail_aliased: std::cell::Cell<bool>,
    tail_in_eph: bool,
}

impl<T: Clone + 'static> Clone for AppendVec<T> {
    fn clone(&self) -> Self {
        let t_frozen = self.tail.as_ref().is_some_and(Shared::is_frozen);
        if in_zygote_mode() && t_frozen {
            self.tail_aliased.set(true);
        }
        Self {
            base: self.base.clone(),
            chunks: self.chunks.clone(),
            tail: self.tail.clone(),
            len: self.len,
            tail_aliased: std::cell::Cell::new(t_frozen),
            tail_in_eph: self.tail_in_eph,
        }
    }
}

impl<T: Clone + 'static> Default for AppendVec<T> {
    fn default() -> Self { Vec::new().into() }
}

impl<T: Clone + 'static> From<Vec<T>> for AppendVec<T> {
    fn from(base: Vec<T>) -> Self {
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        let len = base.len();
        Self { base: base.into(), chunks: ChunkDir::default(), tail: None, len, tail_aliased: std::cell::Cell::new(false), tail_in_eph: false }
    }
}
impl<T: Clone + 'static> AppendVec<T> {
    const CHUNK_SHIFT: usize = chunk_shift_for::<T>();
    const CHUNK_LEN: usize = 1 << Self::CHUNK_SHIFT;
    const CHUNK_MASK: usize = Self::CHUNK_LEN - 1;

    /// Freeze all backing buffers so post-fork clones/drops perform zero refcount writes.
    pub fn freeze(&mut self) where T: 'static {
        self.base.freeze();
        self.chunks.freeze_with(Shared::freeze);
        if let Some(tail) = &mut self.tail { tail.freeze(); }
    }
    pub fn layer_for_lane(&mut self) where T: 'static {
        if in_zygote_mode() {
            self.chunks.freeze_open_with(Shared::freeze);
        }
        self.base.freeze_in_lane();
        self.chunks.layer_for_lane();
        if let Some(tail) = &mut self.tail { tail.freeze_in_lane(); }
    }
    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }
    #[inline(always)]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<&T> {
        let b = self.base.len();
        if i < b {
            return self.base.get(i);
        }
        let j = i - b;
        let c = j >> Self::CHUNK_SHIFT;
        let n = self.chunks.len();
        if c < n {
            self.chunks.get(c)?.get(j & Self::CHUNK_MASK)
        } else if c == n {
            self.tail.as_ref()?.get(j & Self::CHUNK_MASK)
        } else {
            None
        }
    }
    #[inline]
    pub fn get_mut(&mut self, i: usize) -> Option<&mut T> {
        let b = self.base.len();
        if i < b {
            return self.base.get_mut(i);
        }
        let j = i - b;
        let c = j >> Self::CHUNK_SHIFT;
        let n = self.chunks.len();
        if c < n {
            self.chunks.get_mut(c)?.get_mut(j & Self::CHUNK_MASK)
        } else if c == n {
            self.tail.as_mut()?.get_mut(j & Self::CHUNK_MASK)
        } else {
            None
        }
    }
    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        let t_eq = match (&self.tail, &other.tail) {
            (Some(a), Some(b)) => Shared::ptr_eq(a, b),
            (None, None) => true,
            _ => false,
        };
        Shared::ptr_eq(&self.base, &other.base)
            && self.chunks.ptr_eq(&other.chunks)
            && t_eq
    }

    #[inline]
    pub fn push_back(&mut self, value: T) {
        self.push(value);
    }

    #[inline]
    pub fn clear(&mut self) {
        *self = Self::default();
    }

    #[inline]
    fn push_tail_pub(&mut self, value: T) {
        let routing = leap_sys::allocator::zygote_routing();
        if let Some(tail) = &mut self.tail {
            if routing && in_zygote_mode() {
                let unique = !self.tail_aliased.get();
                let replaced = tail.is_stale_zygote() || tail.is_frozen();
                if replaced || self.tail_in_eph {
                    // Only multi-epoch growing tails (proven by a cross-epoch replacement) go to
                    // `pub_eph` so write-once per-module vectors never pin mixed 4 KiB `pub_eph` pages.
                    tail.push_pub_eph(value, Self::CHUNK_LEN, unique, false);
                    if replaced {
                        self.tail_aliased.set(false);
                        self.tail_in_eph = true;
                    }
                } else {
                    tail.push(value);
                }
            } else {
                tail.push_pub(value, Self::CHUNK_LEN);
            }
        } else {
            let mut v = Vec::with_capacity(4.min(Self::CHUNK_LEN));
            v.push(value);
            self.tail = Some(Shared::from(v));
            self.tail_aliased.set(false);
            self.tail_in_eph = false;
        }
    }

    #[inline]
    fn compact_full_tail(&mut self, freeze: bool) -> Shared<Vec<T>> {
        let old = self.tail.take().expect("full AppendVec tail");
        self.tail_aliased.set(false);
        let in_eph = std::mem::replace(&mut self.tail_in_eph, false);
        if in_eph && in_zygote_mode() && leap_sys::allocator::zygote_routing() {
            let mut dense_v = Vec::with_capacity(Self::CHUNK_LEN);
            match old {
                Shared::Zygote(mut b, _) => {
                    dense_v.extend(b.drain(..));
                    drop(b);
                }
                other => {
                    dense_v.extend_from_slice(other.as_slice());
                    std::mem::forget(other);
                }
            }
            return if freeze {
                Shared::Frozen(Box::leak(Box::new(dense_v)))
            } else {
                Shared::from(dense_v)
            };
        }
        let mut full = old;
        if freeze && in_zygote_mode() {
            full.freeze();
        }
        full
    }

    #[inline]
    pub fn push(&mut self, value: T) {
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        self.push_tail_pub(value);
        self.len += 1;
        if self.tail.as_ref().is_some_and(|t| t.len() == Self::CHUNK_LEN) {
            let full = self.compact_full_tail(true);
            self.chunks.push(full);
        }
    }
    /// Push like [`Self::push`], deferring chunk freezing until [`Self::freeze_open_with`] freezes
    /// nested `Shared` elements inside each chunk at the end of the publish epoch.
    #[inline]
    pub fn push_nested(&mut self, value: T) {
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        self.push_tail_pub(value);
        self.len += 1;
        if self.tail.as_ref().is_some_and(|t| t.len() == Self::CHUNK_LEN) {
            let full = self.compact_full_tail(false);
            self.chunks.push_nested(full);
        }
    }
    /// Freeze only chunks and tail entries created or edited in the current publish epoch.
    pub fn freeze_open_with(&mut self, mut f: impl FnMut(&mut T)) {
        if !self.base.is_frozen() {
            self.base.freeze_with(|base| {
                for v in base.iter_mut() {
                    f(v);
                }
            });
        }
        self.chunks.freeze_open_with(|ch| {
            if !ch.is_frozen() {
                ch.freeze_with(|items| {
                    for v in items.iter_mut() {
                        f(v);
                    }
                });
            }
        });
        if let Some(tail) = &mut self.tail && !tail.is_frozen() {
            tail.freeze_with(|tail| {
                for v in tail.iter_mut() {
                    f(v);
                }
            });
        }
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        self.base.iter().chain(self.chunks.iter().flat_map(|c| c.iter())).chain(self.tail.iter().flat_map(|t| t.iter()))
    }
    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut T> {
        self.base.iter_mut().chain(self.chunks.iter_mut().flat_map(|c| c.iter_mut())).chain(self.tail.iter_mut().flat_map(|t| t.iter_mut()))
    }
    pub fn pop(&mut self) -> Option<T> {
        if let Some(tail) = &mut self.tail && let Some(v) = tail.pop() {
            self.len -= 1;
            return Some(v);
        }
        if let Some(mut last) = self.chunks.pop() {
            let v = last.pop();
            self.tail = Some(last);
            self.tail_aliased.set(true);
            if v.is_some() { self.len -= 1; }
            return v;
        }
        let v = self.base.pop();
        if v.is_some() { self.len -= 1; }
        v
    }
    pub fn truncate(&mut self, len: usize) {
        if len >= self.len { return; }
        let b = self.base.len();
        if len < b {
            self.base.truncate(len);
            self.chunks.clear();
            self.tail = None;
            self.tail_aliased.set(false);
        } else if len == b {
            self.chunks.clear();
            self.tail = None;
            self.tail_aliased.set(false);
        } else {
            let rem = len - b;
            let full = rem >> Self::CHUNK_SHIFT;
            let tail_len = rem & Self::CHUNK_MASK;
            if full < self.chunks.len() {
                if tail_len == 0 {
                    self.chunks.truncate(full);
                    self.tail = None;
                    self.tail_aliased.set(false);
                } else {
                    let mut new_tail = self.chunks.get(full).expect("chunk").clone();
                    new_tail.truncate(tail_len);
                    self.chunks.truncate(full);
                    self.tail = Some(new_tail);
                    self.tail_aliased.set(true);
                }
            } else if let Some(tail) = &mut self.tail {
                tail.truncate(tail_len);
            }
        }
        self.len = len;
    }
}
impl<T: Clone + 'static> std::ops::Index<usize> for AppendVec<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T { self.get(i).expect("environment vector index") }
}
impl<T: Clone + 'static> std::ops::IndexMut<usize> for AppendVec<T> {
    #[inline]
    fn index_mut(&mut self, i: usize) -> &mut T {
        let b = self.base.len();
        if i < b {
            return &mut self.base[i];
        }
        let j = i - b;
        let c = j >> Self::CHUNK_SHIFT;
        if c < self.chunks.len() {
            &mut self.chunks.get_mut(c).expect("chunk")[j & Self::CHUNK_MASK]
        } else {
            &mut self.tail.as_mut().expect("environment vector index")[j & Self::CHUNK_MASK]
        }
    }
}
impl<T: Clone + serde::Serialize + 'static> serde::Serialize for AppendVec<T> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len()))?;
        for item in self.iter() {
            seq.serialize_element(item)?;
        }
        seq.end()
    }
}
impl<'de, T: Clone + serde::Deserialize<'de> + 'static> serde::Deserialize<'de> for AppendVec<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        Vec::<T>::deserialize(deserializer).map(Self::from)
    }
}

/// A three-layer map (`base` -> `zygote` -> `own`) so neither the zygote after freezing the base
/// nor forked lanes dirty inherited pages when inserting entries.
enum LaneVal<V: 'static> {
    Owned(V),
    /// Small non-`Drop` value stored inline in published layers without per-entry boxing.
    Inline(V),
    Frozen(&'static V),
    Removed,
}

impl<V: 'static> LaneVal<V> {
    #[inline]
    fn as_opt_ref(&self) -> Option<&V> {
        match self {
            Self::Owned(v) | Self::Inline(v) => Some(v),
            Self::Frozen(r) => Some(r),
            Self::Removed => None,
        }
    }
    #[inline]
    fn clone_frozen(&self) -> Self
    where
        V: Clone,
    {
        match self {
            Self::Inline(v) => Self::Inline(v.clone()),
            Self::Frozen(r) => Self::Frozen(*r),
            Self::Removed => Self::Removed,
            Self::Owned(_) => unreachable!("all publish-mode LaneMap entries are Inline, Frozen, or Removed"),
        }
    }
}

pub struct LaneMap<K: 'static, V: 'static> {
    base: rustc_hash::FxHashMap<K, LaneVal<V>>,
    /// In a module view (`LaneMap::view`), borrows the publisher's frozen `base` without cloning.
    sealed_base: Option<&'static rustc_hash::FxHashMap<K, LaneVal<V>>>,
    /// At most 4 inline published tiers, newest-first (`[t0 < 64, t1 < 512, t2 < 4096, t3]`),
    /// capping lookup depth at `<= 4` direct pointer checks while keeping write amplification O(1).
    pub_tiers: [Option<&'static rustc_hash::FxHashMap<K, LaneVal<V>>>; 4],
    zygote: rustc_hash::FxHashMap<K, LaneVal<V>>,
    /// In a module view (`LaneMap::view`), borrows the publisher's open `own` at the seal without cloning.
    sealed_zygote: Option<&'static rustc_hash::FxHashMap<K, LaneVal<V>>>,
    own: rustc_hash::FxHashMap<K, LaneVal<V>>,
    own_epoch: u64,
    /// True once a newer layer has inserted/removed a key that also exists in an older layer, so `get` must
    /// check newest-to-oldest (`own` -> `zygote` -> `pub_tiers[0..4]` -> `base`).
    shadowed: bool,
}

impl<K: 'static, V: 'static> Default for LaneMap<K, V> {
    fn default() -> Self {
        Self {
            base: Default::default(),
            sealed_base: None,
            pub_tiers: [None; 4],
            zygote: Default::default(),
            sealed_zygote: None,
            own: Default::default(),
            own_epoch: 0,
            shadowed: false,
        }
    }
}

const PUB_TIER_CAPS: [usize; 3] = [64, 512, 4096];

#[inline]
fn retire_lane_tier_table<K, V>(layer: &rustc_hash::FxHashMap<K, LaneVal<V>>) {
    if let Some((k, _)) = layer.iter().next() {
        retire_published_generation(
            k as *const K as usize,
            layer.capacity() * std::mem::size_of::<(K, LaneVal<V>)>(),
            true,
        );
    }
}

#[inline]
fn retire_lane_tier<K, V>(layer: &'static rustc_hash::FxHashMap<K, LaneVal<V>>) {
    let ptr = layer.iter().next().map_or(
        layer as *const rustc_hash::FxHashMap<K, LaneVal<V>> as usize,
        |(k, _)| k as *const K as usize,
    );
    retire_published_generation(
        ptr,
        std::mem::size_of::<rustc_hash::FxHashMap<K, LaneVal<V>>>()
            + layer.capacity() * std::mem::size_of::<(K, LaneVal<V>)>(),
        true,
    );
    retire_published(layer as *const rustc_hash::FxHashMap<K, LaneVal<V>>, true);
}

fn rebuild_lane_tier<K: Eq + std::hash::Hash + Clone + 'static, V: Clone + 'static>(
    newest_first: &[&rustc_hash::FxHashMap<K, LaneVal<V>>],
) -> &'static rustc_hash::FxHashMap<K, LaneVal<V>> {
    let total: usize = newest_first.iter().map(|m| m.len()).sum();
    let mut merged = {
        let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
        rustc_hash::FxHashMap::with_capacity_and_hasher(total, Default::default())
    };
    for layer in newest_first {
        for (k, v) in *layer {
            if !merged.contains_key(k) {
                let (kc, vc) = {
                    let _dense = leap_sys::allocator::enter_zygote_dense();
                    (k.clone(), v.clone_frozen())
                };
                let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                merged.insert(kc, vc);
            }
        }
    }
    let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
    Box::leak(Box::new(merged))
}

impl<K: Eq + std::hash::Hash + Clone + 'static, V: Clone + 'static> LaneMap<K, V> {
    #[inline(always)]
    fn base_ref(&self) -> &rustc_hash::FxHashMap<K, LaneVal<V>> {
        self.sealed_base.unwrap_or(&self.base)
    }
    #[inline(always)]
    fn zygote_ref(&self) -> &rustc_hash::FxHashMap<K, LaneVal<V>> {
        self.sealed_zygote.unwrap_or(&self.zygote)
    }
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.base_ref().is_empty()
            && self.pub_tiers[3].is_none()
            && self.pub_tiers[2].is_none()
            && self.pub_tiers[1].is_none()
            && self.pub_tiers[0].is_none()
            && self.zygote_ref().is_empty()
            && self.own.is_empty()
    }
    #[inline]
    pub fn contains_key<Q: Eq + std::hash::Hash + ?Sized>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.get(key).is_some()
    }
    #[inline(always)]
    pub fn get<Q: Eq + std::hash::Hash + ?Sized>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        let base = self.base_ref();
        let zygote = self.zygote_ref();
        if !self.shadowed {
            if !base.is_empty() && let Some(v) = base.get(key) {
                return v.as_opt_ref();
            }
            if let Some(m) = self.pub_tiers[3] && let Some(v) = m.get(key) {
                return v.as_opt_ref();
            }
            if let Some(m) = self.pub_tiers[2] && let Some(v) = m.get(key) {
                return v.as_opt_ref();
            }
            if let Some(m) = self.pub_tiers[1] && let Some(v) = m.get(key) {
                return v.as_opt_ref();
            }
            if let Some(m) = self.pub_tiers[0] && let Some(v) = m.get(key) {
                return v.as_opt_ref();
            }
            if !zygote.is_empty() && let Some(v) = zygote.get(key) {
                return v.as_opt_ref();
            }
            if !self.own.is_empty() {
                return self.own.get(key).and_then(LaneVal::as_opt_ref);
            }
            return None;
        }
        if !self.own.is_empty() && let Some(v) = self.own.get(key) {
            return v.as_opt_ref();
        }
        if !zygote.is_empty() && let Some(v) = zygote.get(key) {
            return v.as_opt_ref();
        }
        if let Some(m) = self.pub_tiers[0] && let Some(v) = m.get(key) {
            return v.as_opt_ref();
        }
        if let Some(m) = self.pub_tiers[1] && let Some(v) = m.get(key) {
            return v.as_opt_ref();
        }
        if let Some(m) = self.pub_tiers[2] && let Some(v) = m.get(key) {
            return v.as_opt_ref();
        }
        if let Some(m) = self.pub_tiers[3] && let Some(v) = m.get(key) {
            return v.as_opt_ref();
        }
        base.get(key).and_then(LaneVal::as_opt_ref)
    }
    #[inline]
    fn pub_newest_opt<Q: Eq + std::hash::Hash + ?Sized>(&self, key: &Q) -> Option<&LaneVal<V>>
    where
        K: std::borrow::Borrow<Q>,
    {
        for m in self.pub_tiers.into_iter().flatten() {
            if let Some(v) = m.get(key) {
                return Some(v);
            }
        }
        None
    }
    fn ensure_own_epoch(&mut self) {
        if leap_sys::allocator::zygote_routing() {
            let cur = leap_sys::allocator::publish_epoch();
            if self.own_epoch < cur {
                if !self.own.is_empty() {
                    let old_own = std::mem::take(&mut self.own);
                    let mut acc = old_own.len();
                    let mut dst = 3usize;
                    for (i, &cap) in PUB_TIER_CAPS.iter().enumerate() {
                        acc += self.pub_tiers[i].map_or(0, rustc_hash::FxHashMap::len);
                        if acc < cap {
                            dst = i;
                            break;
                        }
                    }
                    let mut taken = [None; 4];
                    let mut has_existing = false;
                    for i in 0..=dst {
                        taken[i] = self.pub_tiers[i].take();
                        if taken[i].is_some() {
                            has_existing = true;
                        }
                    }
                    if !has_existing {
                        let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                        self.pub_tiers[dst] = Some(Box::leak(Box::new(old_own)));
                    } else {
                        let mut src = [&old_own; 5];
                        let mut n = 1usize;
                        for layer in taken.into_iter().take(dst + 1).flatten() {
                            src[n] = layer;
                            n += 1;
                        }
                        self.pub_tiers[dst] = Some(rebuild_lane_tier(&src[..n]));
                        retire_lane_tier_table(&old_own);
                        std::mem::forget(old_own);
                        for layer in taken.into_iter().take(dst + 1).flatten() {
                            retire_lane_tier(layer);
                        }
                    }
                } else if self.own.capacity() > 0 {
                    let old = std::mem::take(&mut self.own);
                    std::mem::forget(old);
                }
                self.own_epoch = cur;
            }
        }
    }
    pub fn insert(&mut self, key: K, value: V) {
        // A new epoch's first write moves the lane's own entries into a published tier: the shadowing test then sees
        // the key where it is.
        self.ensure_own_epoch();
        if !self.shadowed
            && ((!self.base_ref().is_empty() && self.base_ref().contains_key(&key))
                || (!self.zygote_ref().is_empty() && self.zygote_ref().contains_key(&key))
                || self.pub_tiers[3].is_some_and(|l| l.contains_key(&key))
                || self.pub_tiers[2].is_some_and(|l| l.contains_key(&key))
                || self.pub_tiers[1].is_some_and(|l| l.contains_key(&key))
                || self.pub_tiers[0].is_some_and(|l| l.contains_key(&key)))
        {
            self.shadowed = true;
        }
        if leap_sys::allocator::zygote_routing() {
            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
            let val = if std::mem::size_of::<V>() <= 32 && !std::mem::needs_drop::<V>() {
                LaneVal::Inline(value)
            } else {
                let _dense = leap_sys::allocator::enter_zygote_dense();
                LaneVal::Frozen(Box::leak(Box::new(value)))
            };
            self.own.insert(key, val);
        } else {
            self.own.insert(key, LaneVal::Owned(value));
        }
    }
    pub fn remove_own(&mut self, key: &K) -> Option<()> {
        let in_own_pre = !self.own.is_empty() && self.own.get(key).is_some_and(|v| v.as_opt_ref().is_some());
        let in_pub_pre = self.pub_newest_opt(key).is_some_and(|v| v.as_opt_ref().is_some());
        if !in_own_pre && !in_pub_pre {
            return None;
        }
        self.ensure_own_epoch();
        let in_pub = self.pub_newest_opt(key).is_some_and(|v| v.as_opt_ref().is_some());
        let in_own = !self.own.is_empty() && self.own.get(key).is_some_and(|v| v.as_opt_ref().is_some());
        if !in_own && !in_pub {
            return None;
        }
        if in_pub {
            let _ded = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dedicated_pages);
            self.shadowed = true;
            self.own.insert(key.clone(), LaneVal::Removed);
            return Some(());
        }
        self.own.remove(key).map(|_| ())
    }
    pub fn len(&self) -> usize {
        self.base_ref().len()
            + self.pub_tiers.iter().filter_map(|t| t.map(rustc_hash::FxHashMap::len)).sum::<usize>()
            + self.zygote_ref().len()
            + self.own.len()
    }
    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.base_ref().keys()
            .chain(self.pub_tiers[3].into_iter().flat_map(|l| l.keys()))
            .chain(self.pub_tiers[2].into_iter().flat_map(|l| l.keys()))
            .chain(self.pub_tiers[1].into_iter().flat_map(|l| l.keys()))
            .chain(self.pub_tiers[0].into_iter().flat_map(|l| l.keys()))
            .chain(self.zygote_ref().keys())
            .chain(self.own.keys())
    }
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.base_ref().values()
            .chain(self.pub_tiers[3].into_iter().flat_map(|l| l.values()))
            .chain(self.pub_tiers[2].into_iter().flat_map(|l| l.values()))
            .chain(self.pub_tiers[1].into_iter().flat_map(|l| l.values()))
            .chain(self.pub_tiers[0].into_iter().flat_map(|l| l.values()))
            .chain(self.zygote_ref().values())
            .chain(self.own.values())
            .filter_map(LaneVal::as_opt_ref)
    }
    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let mut out: Vec<(&K, &V)> = Vec::new();
        if !self.shadowed {
            for (k, v) in self.base_ref().iter()
                .chain(self.pub_tiers[3].into_iter().flat_map(|l| l.iter()))
                .chain(self.pub_tiers[2].into_iter().flat_map(|l| l.iter()))
                .chain(self.pub_tiers[1].into_iter().flat_map(|l| l.iter()))
                .chain(self.pub_tiers[0].into_iter().flat_map(|l| l.iter()))
                .chain(self.zygote_ref().iter())
                .chain(self.own.iter())
            {
                if let Some(val) = v.as_opt_ref() {
                    out.push((k, val));
                }
            }
        } else {
            let mut seen: rustc_hash::FxHashSet<&K> = Default::default();
            for (k, v) in self.own.iter()
                .chain(self.zygote_ref().iter())
                .chain(self.pub_tiers[0].into_iter().flat_map(|l| l.iter()))
                .chain(self.pub_tiers[1].into_iter().flat_map(|l| l.iter()))
                .chain(self.pub_tiers[2].into_iter().flat_map(|l| l.iter()))
                .chain(self.pub_tiers[3].into_iter().flat_map(|l| l.iter()))
                .chain(self.base_ref().iter())
            {
                if seen.insert(k) && let Some(val) = v.as_opt_ref() {
                    out.push((k, val));
                }
            }
        }
        out.into_iter()
    }
    pub fn values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.base.values_mut().chain(self.zygote.values_mut()).chain(self.own.values_mut()).filter_map(|v| match v {
            LaneVal::Owned(x) => Some(x),
            LaneVal::Inline(_) | LaneVal::Frozen(_) | LaneVal::Removed => None,
        })
    }
    pub fn own_values_mut(&mut self) -> impl Iterator<Item = &mut V> {
        self.own.values_mut().filter_map(|v| match v {
            LaneVal::Owned(x) => Some(x),
            LaneVal::Inline(_) | LaneVal::Frozen(_) | LaneVal::Removed => None,
        })
    }
    /// In the zygote after freezing the dependency base: the entries so far become the immutable base layer.
    pub fn freeze_base(&mut self) {
        assert!(self.base.is_empty() && self.zygote.is_empty(), "base already frozen");
        self.base = std::mem::take(&mut self.own);
        self.own_epoch = leap_sys::allocator::publish_epoch();
        self.shadowed = false;
    }
    /// In a lane just forked from the zygote: the entries added since base freeze become the zygote's layer.
    pub fn layer_for_lane(&mut self) {
        assert!(self.zygote.is_empty(), "a lane forked from a lane");
        self.zygote = std::mem::take(&mut self.own);
        self.own_epoch = 0;
    }
}

#[inline]
fn tiers_ptr_eq<T>(a: &[Option<&'static T>; 4], b: &[Option<&'static T>; 4]) -> bool {
    let p = |x: Option<&'static T>| x.map_or(std::ptr::null(), |r| r as *const T);
    std::ptr::eq(p(a[0]), p(b[0]))
        && std::ptr::eq(p(a[1]), p(b[1]))
        && std::ptr::eq(p(a[2]), p(b[2]))
        && std::ptr::eq(p(a[3]), p(b[3]))
}

#[inline]
fn retire_std_map_tier<K, V, S>(layer: &'static std::collections::HashMap<K, V, S>, reclaimable: bool) {
    let ptr = layer.iter().next().map_or(
        layer as *const std::collections::HashMap<K, V, S> as usize,
        |(k, _)| k as *const K as usize,
    );
    retire_published_generation(
        ptr,
        std::mem::size_of::<std::collections::HashMap<K, V, S>>()
            + layer.capacity() * std::mem::size_of::<(K, V)>(),
        reclaimable,
    );
    if reclaimable {
        retire_published(layer as *const std::collections::HashMap<K, V, S>, true);
    }
}

fn promote_std_map_tier<K, V, S>(
    tiers: &mut [Option<&'static std::collections::HashMap<K, V, S>>; 4],
    old_ref: &'static std::collections::HashMap<K, V, S>,
    reclaimable: bool,
) where
    K: Eq + std::hash::Hash + Clone + 'static,
    V: Clone + 'static,
    S: std::hash::BuildHasher + Default + 'static,
{
    let mut acc = old_ref.len();
    let mut dst = 3usize;
    for (i, &cap) in PUB_TIER_CAPS.iter().enumerate() {
        acc += tiers[i].map_or(0, std::collections::HashMap::len);
        if acc < cap {
            dst = i;
            break;
        }
    }
    let mut taken = [None; 4];
    let mut has_existing = false;
    for i in 0..=dst {
        taken[i] = tiers[i].take();
        if taken[i].is_some() {
            has_existing = true;
        }
    }
    if !has_existing {
        tiers[dst] = Some(old_ref);
        return;
    }
    let mut total = old_ref.len();
    for layer in taken.into_iter().take(dst + 1).flatten() {
        total += layer.len();
    }
    let mut merged = {
        let _g = if reclaimable {
            leap_sys::allocator::enter_zygote_dedicated_pages()
        } else {
            leap_sys::allocator::enter_zygote_shared()
        };
        std::collections::HashMap::with_capacity_and_hasher(total, S::default())
    };
    for (k, v) in old_ref.iter() {
        let (kc, vc) = {
            let _dense = leap_sys::allocator::enter_zygote_dense();
            (k.clone(), v.clone())
        };
        let _g = if reclaimable {
            leap_sys::allocator::enter_zygote_dedicated_pages()
        } else {
            leap_sys::allocator::enter_zygote_shared()
        };
        merged.insert(kc, vc);
    }
    for layer in taken.into_iter().take(dst + 1).flatten() {
        for (k, v) in layer.iter() {
            if !merged.contains_key(k) {
                let (kc, vc) = {
                    let _dense = leap_sys::allocator::enter_zygote_dense();
                    (k.clone(), v.clone())
                };
                let _g = if reclaimable {
                    leap_sys::allocator::enter_zygote_dedicated_pages()
                } else {
                    leap_sys::allocator::enter_zygote_shared()
                };
                merged.insert(kc, vc);
            }
        }
    }
    let leaked = {
        let _g = if reclaimable {
            leap_sys::allocator::enter_zygote_dedicated_pages()
        } else {
            leap_sys::allocator::enter_zygote_shared()
        };
        Box::leak(Box::new(merged))
    };
    tiers[dst] = Some(leaked);
    retire_std_map_tier(old_ref, reclaimable);
    for layer in taken.into_iter().take(dst + 1).flatten() {
        retire_std_map_tier(layer, reclaimable);
    }
}

/// Immutable imported metadata with persistent overrides for saved declaration environments.
pub struct LayeredMap<K: Clone + 'static, V: Clone + 'static> {
    base: Shared<rustc_hash::FxHashMap<K, V>>,
    /// At most 4 inline published tiers, newest-first (`[t0 < 64, t1 < 512, t2 < 4096, t3]`).
    pub_tiers: [Option<&'static rustc_hash::FxHashMap<K, Option<V>>>; 4],
    /// Post-base zygote additions/tombstones: mutated in-place in the zygote (`Shared::Zygote`),
    /// promoted into `pub_tiers` on new epochs, and frozen to `Shared::Frozen` in lanes.
    zygote: Option<Shared<rustc_hash::FxHashMap<K, Option<V>>>>,
    changes: Option<im::HashMap<K, Option<Rc<V>>, rustc_hash::FxBuildHasher>>,
    /// 64-bit two-bit Bloom filter over keys in `changes`, avoiding `im::HashMap` lookups on the
    /// common miss path when a frozen lane records a handful of local updates.
    bloom: u64,
    len: usize,
    /// Set in a forked lane so updates always go into `changes` instead of mutating `base` or `zygote`.
    frozen: bool,
    /// True once a post-base zygote insert/remove has shadowed an existing key, requiring newest-to-oldest lookup.
    shadowed: bool,
    /// True only on uniquely-owned zygote roots (never cloned in zygote mode), allowing `pub_ded` reclamation.
    reclaimable: bool,
}

impl<K: Clone + 'static, V: Clone + 'static> Clone for LayeredMap<K, V> {
    #[inline]
    fn clone(&self) -> Self {
        assert!(!self.reclaimable || !in_zygote_mode(), "reclaimable LayeredMap cloned in zygote");
        Self {
            base: self.base.clone(),
            pub_tiers: self.pub_tiers,
            zygote: self.zygote.clone(),
            changes: self.changes.clone(),
            bloom: self.bloom,
            len: self.len,
            frozen: self.frozen,
            shadowed: self.shadowed,
            reclaimable: false,
        }
    }
}

#[inline(always)]
fn bloom_mask_usize(i: usize) -> u64 {
    let x = (i as u64).wrapping_mul(0x517cc1b727220a95);
    (1u64 << (x & 63)) | (1u64 << ((x >> 6) & 63))
}

#[inline]
fn bloom_mask<K: std::hash::Hash + ?Sized>(key: &K) -> u64 {
    use std::hash::Hasher;
    let mut h = rustc_hash::FxHasher::default();
    key.hash(&mut h);
    let x = h.finish();
    (1u64 << (x & 63)) | (1u64 << ((x >> 6) & 63))
}

impl<K: Clone + Eq + std::hash::Hash + 'static, V: Clone + 'static> Default for LayeredMap<K, V> {
    fn default() -> Self { Self::from(rustc_hash::FxHashMap::default()) }
}

impl<K: Clone + Eq + std::hash::Hash + 'static, V: Clone + 'static> From<rustc_hash::FxHashMap<K, V>> for LayeredMap<K, V> {
    fn from(base: rustc_hash::FxHashMap<K, V>) -> Self {
        Self { len: base.len(), base: Shared::from(base), pub_tiers: [None; 4], zygote: None, changes: None, bloom: 0, frozen: false, shadowed: false, reclaimable: false }
    }
}

impl<K: Clone + Eq + std::hash::Hash + 'static, V: Clone + 'static> LayeredMap<K, V> {
    /// Mark this map as uniquely owned in the zygote so superseded tiers are reclaimed via `pub_ded`.
    pub fn enable_reclaim(&mut self) {
        self.reclaimable = true;
    }
    /// Permanently disable reclamation (e.g. if a non-deferred zygote clone is taken).
    pub fn disable_reclaim(&mut self) {
        self.reclaimable = false;
    }

    /// Clone into an independent non-reclaimable map (safe even when `self.reclaimable` in zygote mode,
    /// because it copies entries instead of sharing reclaimable `pub_tiers` pointers).
    pub fn clone_detached(&self) -> Self {
        if self.reclaimable && in_zygote_mode() {
            let mut map = rustc_hash::FxHashMap::with_capacity_and_hasher(self.len(), Default::default());
            for (k, v) in self.iter() {
                map.insert(k.clone(), v.clone());
            }
            Self::from(map)
        } else {
            self.clone()
        }
    }

    /// The structure census's entries: the base's (a lane's inherited) and the changes' (a lane's own); and the bytes
    /// of an entry of each.
    pub fn census_layers(&self) -> ([usize; 2], [usize; 2]) {
        let pub_n: usize = self.pub_tiers.iter().filter_map(|t| t.map(rustc_hash::FxHashMap::len)).sum();
        let base_n = self.base.len() + pub_n + self.zygote.as_ref().map_or(0, |z| z.len());
        ([base_n, self.changes.as_ref().map_or(0, im::HashMap::len)], [std::mem::size_of::<(K, V)>(), std::mem::size_of::<(K, Option<Rc<V>>)>()])
    }

    /// Leave spare buckets for failed lookups before sharing imported metadata.
    pub fn reserve_imported(&mut self) {
        assert!(self.changes.as_ref().is_none_or(im::HashMap::is_empty));
        let base = self.base.unique_mut().expect("unshared imported metadata");
        base.reserve(base.len());
    }

    /// Flatten and freeze the base map once in `freeze_base()` before the first `fork()`.
    pub fn freeze_for_fork(&mut self) {
        let tiers = std::mem::replace(&mut self.pub_tiers, [None; 4]);
        for layer in tiers.into_iter().rev().flatten() {
            let base = &mut *self.base;
            for (k, v) in layer.iter() {
                match v {
                    Some(v) => { base.insert(k.clone(), v.clone()); }
                    None => { base.remove(k); }
                }
            }
        }
        if let Some(zyg) = self.zygote.take() {
            if !zyg.is_empty() {
                let base = &mut *self.base;
                for (k, v) in zyg.iter() {
                    match v {
                        Some(v) => { base.insert(k.clone(), v.clone()); }
                        None => { base.remove(k); }
                    }
                }
            }
        }
        if let Some(changes) = self.changes.take() {
            if !changes.is_empty() {
                let base = &mut *self.base;
                for (k, v) in changes.iter() {
                    match v {
                        Some(v) => { base.insert(k.clone(), (**v).clone()); }
                        None => { base.remove(k); }
                    }
                }
            }
            self.bloom = 0;
        }
        self.base.freeze();
        self.shadowed = false;
    }

    pub fn freeze_for_share(&mut self) {
        if let Some(z) = &mut self.zygote {
            if !z.is_frozen() {
                z.freeze();
            }
        }
    }

    pub fn freeze_for_lane(&mut self) {
        self.frozen = true;
        if let Some(z) = &mut self.zygote {
            z.freeze_in_lane();
        }
    }

    fn zyg_mut(&mut self) -> &mut rustc_hash::FxHashMap<K, Option<V>> {
        if leap_sys::allocator::zygote_routing()
            && let Some(z) = &self.zygote
            && (z.is_stale_zygote() || z.is_frozen())
            && !z.is_empty()
        {
            let reclaim = self.reclaimable;
            let old_ref: &'static rustc_hash::FxHashMap<K, Option<V>> = {
                let _g = if reclaim {
                    leap_sys::allocator::enter_zygote_dedicated_pages()
                } else {
                    leap_sys::allocator::enter_zygote_shared()
                };
                match self.zygote.take().unwrap() {
                    Shared::Frozen(r) => r,
                    Shared::Zygote(b, _) => Box::leak(b),
                    Shared::Live(rc) => Box::leak(Box::new((*rc).clone())),
                    Shared::Moved => unreachable!(),
                }
            };
            promote_std_map_tier(&mut self.pub_tiers, old_ref, reclaim);
        }
        let _g = leap_sys::allocator::zygote_routing().then(|| {
            if self.reclaimable {
                leap_sys::allocator::enter_zygote_dedicated_pages()
            } else {
                leap_sys::allocator::enter_zygote_shared()
            }
        });
        self.zygote.get_or_insert_with(|| Shared::from(rustc_hash::FxHashMap::default())).make_mut()
    }

    #[inline(always)]
    fn get_inherited(&self, key: &K) -> Option<&V> {
        if !self.shadowed {
            if let Some(v) = self.base.get(key) {
                return Some(v);
            }
            if let Some(m) = self.pub_tiers[3] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(m) = self.pub_tiers[2] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(m) = self.pub_tiers[1] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(m) = self.pub_tiers[0] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(z) = &self.zygote
                && let Some(entry) = z.get(key)
            {
                return entry.as_ref();
            }
            return None;
        }
        if let Some(z) = &self.zygote
            && let Some(entry) = z.get(key)
        {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[0] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[1] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[2] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[3] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        self.base.get(key)
    }

    #[inline]
    pub fn get(&self, key: &K) -> Option<&V> {
        if self.bloom == 0 { return self.get_inherited(key); }
        let mask = bloom_mask(key);
        if (self.bloom & mask) != mask { return self.get_inherited(key); }
        if let Some(value) = self.changes.as_ref().and_then(|c| c.get(key)) { value.as_deref() }
        else { self.get_inherited(key) }
    }

    #[inline]
    pub fn contains_key(&self, key: &K) -> bool { self.get(key).is_some() }

    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if !self.frozen && self.changes.as_ref().is_none_or(im::HashMap::is_empty) {
            if self.zygote.is_none() && self.pub_tiers.iter().all(Option::is_none) && let Some(base) = self.base.unique_mut() {
                let old = base.insert(key, value);
                self.len += usize::from(old.is_none());
                return old;
            }
            if in_zygote_mode() {
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                let old = {
                    let _priv = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_private);
                    self.get_inherited(&key).cloned()
                };
                if old.is_some() {
                    self.shadowed = true;
                }
                self.len += usize::from(old.is_none());
                let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                    .then(leap_sys::allocator::enter_zygote_dedicated_pages);
                self.zyg_mut().insert(key, Some(value));
                return old;
            }
        }
        let old = self.get(&key).cloned();
        self.len += usize::from(old.is_none());
        self.bloom |= bloom_mask(&key);
        self.changes.get_or_insert_with(Default::default).insert(key, Some(Rc::new(value)));
        old
    }

    pub fn remove(&mut self, key: &K) -> Option<V> {
        if !self.frozen && self.changes.as_ref().is_none_or(im::HashMap::is_empty) {
            if self.zygote.is_none() && self.pub_tiers.iter().all(Option::is_none) && let Some(base) = self.base.unique_mut() {
                let old = base.remove(key);
                self.len -= usize::from(old.is_some());
                return old;
            }
            if in_zygote_mode() {
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                let old = self.get_inherited(key)?.clone();
                // A new epoch's first write publishes the zygote's layer: the key is then in a lower one.
                self.zyg_mut();
                let in_lower = self.base.contains_key(key)
                    || self.pub_tiers.iter().flatten().any(|l| l.contains_key(key));
                if in_lower {
                    self.shadowed = true;
                    let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                        .then(leap_sys::allocator::enter_zygote_dedicated_pages);
                    self.zyg_mut().insert(key.clone(), None);
                } else if self.zygote.is_some() {
                    self.zyg_mut().remove(key);
                }
                self.len -= 1;
                return Some(old);
            }
        }
        let old = self.get(key)?.clone();
        if self.get_inherited(key).is_some() {
            self.bloom |= bloom_mask(key);
            self.changes.get_or_insert_with(Default::default).insert(key.clone(), None);
        } else if let Some(changes) = &mut self.changes {
            changes.remove(key);
        }
        self.len -= 1;
        Some(old)
    }

    fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let zyg = self.zygote.as_deref();
        let tiers = self.pub_tiers;
        let chg = self.changes.as_ref();
        let base_iter = self.base.iter().filter(move |(k, _)| {
            !chg.is_some_and(|c| c.contains_key(*k))
                && !zyg.is_some_and(|z| z.contains_key(*k))
                && !tiers.iter().flatten().any(|l| l.contains_key(*k))
        });
        let pub_iter = (0..4usize).rev().flat_map(move |idx| {
            tiers[idx].into_iter().flat_map(move |layer| {
                layer.iter().filter_map(move |(k, v)| {
                    if chg.is_some_and(|c| c.contains_key(k))
                        || zyg.is_some_and(|z| z.contains_key(k))
                        || tiers[..idx].iter().flatten().any(|newer| newer.contains_key(k))
                    {
                        return None;
                    }
                    v.as_ref().map(|v| (k, v))
                })
            })
        });
        let zyg_iter = zyg.into_iter().flat_map(|z| z.iter()).filter_map(move |(k, v)| {
            if chg.is_some_and(|c| c.contains_key(k)) { return None; }
            v.as_ref().map(|v| (k, v))
        });
        let chg_iter = chg.into_iter().flat_map(|c| c.iter()).filter_map(|(k, v)| v.as_deref().map(|v| (k, v)));
        base_iter.chain(pub_iter).chain(zyg_iter).chain(chg_iter)
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> { self.iter().map(|(key, _)| key) }

    pub fn len(&self) -> usize { self.len }
}

/// A set over a [`LayeredMap`]: a lane forked from the zygote inserts into its own layer instead of copying the set.
#[derive(Clone)]
pub struct LayeredSet<K: Clone + 'static>(LayeredMap<K, ()>);

pub struct LayeredSetIdentity<K: Clone + Eq + std::hash::Hash + 'static> {
    base: Identity<rustc_hash::FxHashMap<K, ()>>,
    pub_tiers: [Option<&'static rustc_hash::FxHashMap<K, Option<()>>>; 4],
    zygote: Option<Identity<rustc_hash::FxHashMap<K, Option<()>>>>,
    changes: Option<im::HashMap<K, Option<Rc<()>>, rustc_hash::FxBuildHasher>>,
    len: usize,
}

impl<K: Clone + Eq + std::hash::Hash + 'static> Default for LayeredSet<K> {
    fn default() -> Self { Self(LayeredMap::default()) }
}

impl<K: Clone + Eq + std::hash::Hash + 'static> From<rustc_hash::FxHashSet<K>> for LayeredSet<K> {
    fn from(set: rustc_hash::FxHashSet<K>) -> Self { Self(LayeredMap::from(set.into_iter().map(|k| (k, ())).collect::<rustc_hash::FxHashMap<_, _>>())) }
}

impl<K: Clone + Eq + std::hash::Hash + 'static> LayeredSet<K> {
    /// Freeze the zygote's entries for a forked lane: inserts go into the lane's own layer.
    pub fn enable_reclaim(&mut self) { self.0.enable_reclaim(); }
    pub fn disable_reclaim(&mut self) { self.0.disable_reclaim(); }
    pub fn freeze_for_fork(&mut self) { self.0.freeze_for_fork(); }
    pub fn freeze_for_share(&mut self) { self.0.freeze_for_share(); }
    pub fn freeze_for_lane(&mut self) { self.0.freeze_for_lane(); }
    /// Identity of this set's current state (pointer-stable without ABA while the underlying tables live).
    pub fn identity(&self) -> LayeredSetIdentity<K> {
        LayeredSetIdentity {
            base: Shared::identity(&self.0.base),
            pub_tiers: self.0.pub_tiers,
            zygote: self.0.zygote.as_ref().map(Shared::identity),
            changes: self.0.changes.clone(),
            len: self.0.len,
        }
    }
    pub fn same_identity(&self, id: &LayeredSetIdentity<K>) -> bool {
        let same_zyg = match (&self.0.zygote, &id.zygote) {
            (None, None) => true,
            (Some(a), Some(b)) => b.is(a),
            _ => false,
        };
        self.0.len == id.len
            && id.base.is(&self.0.base)
            && tiers_ptr_eq(&self.0.pub_tiers, &id.pub_tiers)
            && same_zyg
            && match (&self.0.changes, &id.changes) {
                (None, None) => true,
                (Some(a), Some(b)) => a.ptr_eq(b),
                _ => false,
            }
    }
    /// Leave spare buckets for failed lookups before sharing imported metadata.
    pub fn reserve_imported(&mut self) { self.0.reserve_imported(); }
    /// Whether `key` was not in the set.
    pub fn insert(&mut self, key: K) -> bool { self.0.insert(key, ()).is_none() }
    /// Whether `key` was in the set.
    pub fn remove(&mut self, key: &K) -> bool { self.0.remove(key).is_some() }
    #[inline]
    pub fn contains(&self, key: &K) -> bool { self.0.contains_key(key) }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.len() == 0 }
    pub fn iter(&self) -> impl Iterator<Item = &K> { self.0.keys() }
}

impl<'a, K: Clone + Eq + std::hash::Hash + 'static> IntoIterator for &'a LayeredSet<K> {
    type Item = &'a K;
    type IntoIter = Box<dyn Iterator<Item = &'a K> + 'a>;
    fn into_iter(self) -> Self::IntoIter { Box::new(self.iter()) }
}

impl<K: Clone + Eq + std::hash::Hash + 'static> std::iter::Extend<K> for LayeredSet<K> {
    fn extend<I: IntoIterator<Item = K>>(&mut self, keys: I) {
        for key in keys { self.insert(key); }
    }
}

impl<K: Clone + Eq + std::hash::Hash + serde::Serialize + 'static> serde::Serialize for LayeredSet<K> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len()))?;
        for key in self.iter() { seq.serialize_element(key)?; }
        seq.end()
    }
}

impl<'de, K: Clone + Eq + std::hash::Hash + serde::Deserialize<'de> + 'static> serde::Deserialize<'de> for LayeredSet<K> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        rustc_hash::FxHashSet::<K>::deserialize(deserializer).map(Self::from)
    }
}

impl<K: Clone + Eq + std::hash::Hash + 'static, V: Clone + 'static> std::ops::Index<&K> for LayeredMap<K, V> {
    type Output = V;
    fn index(&self, key: &K) -> &V { self.get(key).expect("environment metadata key") }
}

impl<K: Clone + Eq + std::hash::Hash + serde::Serialize + 'static, V: Clone + serde::Serialize + 'static> serde::Serialize for LayeredMap<K, V> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.len))?;
        for (key, value) in self.iter() { map.serialize_entry(key, value)?; }
        map.end()
    }
}

impl<'de, K: Clone + Eq + std::hash::Hash + serde::Deserialize<'de> + 'static, V: Clone + serde::Deserialize<'de> + 'static> serde::Deserialize<'de> for LayeredMap<K, V> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        rustc_hash::FxHashMap::<K, V>::deserialize(deserializer).map(Self::from)
    }
}

const NAME_BIT_CHUNK_WORDS: usize = 64;
const NAME_BIT_CHUNK_SHIFT: usize = 12; // 64 * 64 = 4096 names per 512-byte leaf chunk
const NAME_BIT_MID_SHIFT: usize = 4; // 16 leaf chunks (65536 names) per 256-byte mid node
const NAME_BIT_MID_LEN: usize = 1 << NAME_BIT_MID_SHIFT;
const NAME_BIT_MID_MASK: usize = NAME_BIT_MID_LEN - 1;
const NAME_BIT_ROOT_LEN: usize = 64; // 64 mid nodes = 4,194,304 names in one inline 1 KiB box

#[derive(Clone)]
struct NameBitMid([Option<Shared<[u64; NAME_BIT_CHUNK_WORDS]>>; NAME_BIT_MID_LEN]);

impl Default for NameBitMid {
    fn default() -> Self {
        Self([const { None }; NAME_BIT_MID_LEN])
    }
}

#[derive(Clone)]
struct NameBitRoot([Option<Shared<NameBitMid>>; NAME_BIT_ROOT_LEN]);

impl Default for NameBitRoot {
    fn default() -> Self {
        Self([const { None }; NAME_BIT_ROOT_LEN])
    }
}

/// Two-level 16-way copy-on-write bitset over [`Name`] indices: every level (`NameBitRoot`,
/// `NameBitMid`, `[u64; 64]`) is a single inline `Box` allocation (zero inner `Vec` buffer).
#[derive(Clone, Default)]
struct NameBits {
    root: Option<Shared<NameBitRoot>>,
    overflow: Option<Shared<Vec<Option<Shared<NameBitMid>>>>>,
}

impl NameBits {
    fn from_keys(keys: impl Iterator<Item = crate::name::Name>) -> Self {
        let mut raw: Vec<Option<[u64; NAME_BIT_CHUNK_WORDS]>> = Vec::new();
        for n in keys {
            let idx = n.0 as usize;
            let c = idx >> NAME_BIT_CHUNK_SHIFT;
            if c >= raw.len() {
                raw.resize(c + 1, None);
            }
            let chunk = raw[c].get_or_insert([0u64; NAME_BIT_CHUNK_WORDS]);
            chunk[(idx >> 6) & (NAME_BIT_CHUNK_WORDS - 1)] |= 1u64 << (idx & 63);
        }
        let n_mids = raw.len().div_ceil(NAME_BIT_MID_LEN);
        if n_mids == 0 {
            return Self::default();
        }
        let mut root_arr = [const { None }; NAME_BIT_ROOT_LEN];
        let mut ov_vec: Vec<Option<Shared<NameBitMid>>> = Vec::new();
        for d in 0..n_mids {
            let base = d << NAME_BIT_MID_SHIFT;
            let end = (base + NAME_BIT_MID_LEN).min(raw.len());
            let mid = if raw[base..end].iter().all(|o| o.is_none()) {
                None
            } else {
                let mut arr = [const { None }; NAME_BIT_MID_LEN];
                for m in 0..(end - base) {
                    if let Some(leaf) = raw[base + m].take() {
                        arr[m] = Some(Shared::from(leaf));
                    }
                }
                Some(Shared::from(NameBitMid(arr)))
            };
            if d < NAME_BIT_ROOT_LEN {
                root_arr[d] = mid;
            } else {
                ov_vec.push(mid);
            }
        }
        let overflow = if ov_vec.is_empty() { None } else { Some(Shared::from(ov_vec)) };
        Self { root: Some(Shared::from(NameBitRoot(root_arr))), overflow }
    }

    fn freeze_mid(mid: &mut Shared<NameBitMid>) {
        if !mid.is_frozen() {
            mid.freeze_with(|m| {
                for c in m.0.iter_mut().flatten() {
                    if !c.is_frozen() {
                        c.freeze();
                    }
                }
            });
        }
    }

    fn freeze_for_fork(&mut self) {
        if let Some(root) = &mut self.root {
            root.freeze_with(|r| {
                for mid in r.0.iter_mut().flatten() {
                    Self::freeze_mid(mid);
                }
            });
        }
        if let Some(ov) = &mut self.overflow {
            ov.freeze_with(|mids| {
                for mid in mids.iter_mut().flatten() {
                    Self::freeze_mid(mid);
                }
            });
        }
    }

    fn freeze_for_share(&mut self) {
        if let Some(root) = &mut self.root {
            if !root.is_frozen() {
                root.freeze_with(|r| {
                    for mid in r.0.iter_mut().flatten() {
                        Self::freeze_mid(mid);
                    }
                });
            }
        }
        if let Some(ov) = &mut self.overflow {
            if !ov.is_frozen() {
                ov.freeze_with(|mids| {
                    for mid in mids.iter_mut().flatten() {
                        Self::freeze_mid(mid);
                    }
                });
            }
        }
    }

    /// Freeze a stale `Shared::Zygote(Box<T>, old_epoch)` in place without writing to any sealed
    /// page or deep-cloning its siblings: leaks the box into `Shared::Frozen(&'static T)` so a
    /// subsequent `DerefMut` clones only frozen handles, never nested `Shared::Zygote` subtrees.
    fn freeze_stale_root_for_clone(&mut self) {
        if let Some(root) = &mut self.root
            && root.is_stale_zygote()
        {
            let old = std::mem::replace(root, Shared::Moved);
            let r: &'static NameBitRoot = match old {
                Shared::Zygote(b, _) => Box::leak(b),
                other => { *root = other; return; }
            };
            let mut next = [const { None }; NAME_BIT_ROOT_LEN];
            for (dst, src) in next.iter_mut().zip(r.0.iter()) {
                *dst = src.as_ref().map(|m| match m {
                    Shared::Frozen(mr) => Shared::Frozen(*mr),
                    Shared::Zygote(mb, _) => Shared::Frozen(&**mb),
                    other => other.clone(),
                });
            }
            *root = Shared::from(NameBitRoot(next));
        }
        if let Some(ov) = &mut self.overflow
            && ov.is_stale_zygote()
        {
            let old = std::mem::replace(ov, Shared::Moved);
            let r: &'static Vec<Option<Shared<NameBitMid>>> = match old {
                Shared::Zygote(b, _) => Box::leak(b),
                other => { *ov = other; return; }
            };
            let mut next = Vec::with_capacity(r.len());
            for src in r.iter() {
                next.push(src.as_ref().map(|m| match m {
                    Shared::Frozen(mr) => Shared::Frozen(*mr),
                    Shared::Zygote(mb, _) => Shared::Frozen(&**mb),
                    other => other.clone(),
                }));
            }
            *ov = Shared::from(next);
        }
    }

    fn freeze_stale_mid_for_clone(mid: &mut Shared<NameBitMid>) {
        if mid.is_stale_zygote() {
            let old = std::mem::replace(mid, Shared::Moved);
            let r: &'static NameBitMid = match old {
                Shared::Zygote(b, _) => Box::leak(b),
                other => { *mid = other; return; }
            };
            let mut next = [const { None }; NAME_BIT_MID_LEN];
            for (dst, src) in next.iter_mut().zip(r.0.iter()) {
                *dst = src.as_ref().map(|c| match c {
                    Shared::Frozen(cr) => Shared::Frozen(*cr),
                    Shared::Zygote(cb, _) => Shared::Frozen(&**cb),
                    other => other.clone(),
                });
            }
            *mid = Shared::from(NameBitMid(next));
        }
    }

    fn freeze_for_lane(&mut self) {
        if let Some(root) = &mut self.root {
            root.freeze_in_lane();
        }
        if let Some(ov) = &mut self.overflow {
            ov.freeze_in_lane();
        }
    }

    #[inline(always)]
    fn has(&self, n: crate::name::Name) -> bool {
        let idx = n.0 as usize;
        let c = idx >> NAME_BIT_CHUNK_SHIFT;
        let d = c >> NAME_BIT_MID_SHIFT;
        let m = c & NAME_BIT_MID_MASK;
        let w = (idx >> 6) & (NAME_BIT_CHUNK_WORDS - 1);
        let bit = 1u64 << (idx & 63);
        let mid = if d < NAME_BIT_ROOT_LEN {
            let Some(root) = &self.root else { return false };
            let Some(mid) = &root.0[d] else { return false };
            mid
        } else if let Some(ov) = &self.overflow {
            let Some(Some(mid)) = ov.get(d - NAME_BIT_ROOT_LEN) else { return false };
            mid
        } else {
            return false;
        };
        let Some(leaf) = &mid.0[m] else { return false };
        (leaf[w] & bit) != 0
    }

    #[inline]
    fn set(&mut self, n: crate::name::Name) {
        if self.has(n) {
            return;
        }
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        if in_zygote_mode() && leap_sys::allocator::zygote_routing() {
            self.freeze_stale_root_for_clone();
        }
        let idx = n.0 as usize;
        let c = idx >> NAME_BIT_CHUNK_SHIFT;
        let d = c >> NAME_BIT_MID_SHIFT;
        let m = c & NAME_BIT_MID_MASK;
        let w = (idx >> 6) & (NAME_BIT_CHUNK_WORDS - 1);
        let bit = 1u64 << (idx & 63);
        let mid = if d < NAME_BIT_ROOT_LEN {
            let root = self.root.get_or_insert_with(|| Shared::from(NameBitRoot::default()));
            root.0[d].get_or_insert_with(|| Shared::from(NameBitMid::default()))
        } else {
            let od = d - NAME_BIT_ROOT_LEN;
            let ov = self.overflow.get_or_insert_with(|| Shared::from(Vec::new()));
            if od >= ov.len() {
                ov.resize_with(od + 1, || None);
            }
            ov[od].get_or_insert_with(|| Shared::from(NameBitMid::default()))
        };
        if in_zygote_mode() && leap_sys::allocator::zygote_routing() {
            Self::freeze_stale_mid_for_clone(mid);
        }
        let leaf = mid.0[m].get_or_insert_with(|| Shared::from([0u64; NAME_BIT_CHUNK_WORDS]));
        leaf[w] |= bit;
    }
}

/// A [`LayeredMap`] keyed by [`Name`] with a conservative chunked bitset pre-filter,
/// rejecting the common ~98% miss probes in two loads without hashing or probing the underlying `FxHashMap`.
#[derive(Clone)]
pub struct NameBitMap<V: Clone + 'static> {
    map: LayeredMap<crate::name::Name, V>,
    bits: NameBits,
}

impl<V: Clone + 'static> Default for NameBitMap<V> {
    fn default() -> Self {
        Self { map: LayeredMap::default(), bits: NameBits::default() }
    }
}

impl<V: Clone + 'static> From<rustc_hash::FxHashMap<crate::name::Name, V>> for NameBitMap<V> {
    fn from(base: rustc_hash::FxHashMap<crate::name::Name, V>) -> Self {
        let bits = NameBits::from_keys(base.keys().copied());
        Self { map: LayeredMap::from(base), bits }
    }
}

impl<V: Clone + 'static> NameBitMap<V> {
    pub fn census_layers(&self) -> ([usize; 2], [usize; 2]) { self.map.census_layers() }
    pub fn enable_reclaim(&mut self) { self.map.enable_reclaim(); }
    pub fn disable_reclaim(&mut self) { self.map.disable_reclaim(); }
    pub fn reserve_imported(&mut self) { self.map.reserve_imported(); }
    pub fn freeze_for_fork(&mut self) {
        self.map.freeze_for_fork();
        self.bits.freeze_for_fork();
    }
    pub fn freeze_for_share(&mut self) {
        self.map.freeze_for_share();
        self.bits.freeze_for_share();
    }
    pub fn freeze_for_lane(&mut self) { self.map.freeze_for_lane(); self.bits.freeze_for_lane(); }
    #[inline(always)]
    pub fn get(&self, key: &crate::name::Name) -> Option<&V> {
        if !self.bits.has(*key) {
            return None;
        }
        self.map.get(key)
    }
    #[inline(always)]
    pub fn contains_key(&self, key: &crate::name::Name) -> bool {
        self.bits.has(*key) && self.map.contains_key(key)
    }
    pub fn insert(&mut self, key: crate::name::Name, value: V) -> Option<V> {
        self.bits.set(key);
        self.map.insert(key, value)
    }
    pub fn remove(&mut self, key: &crate::name::Name) -> Option<V> {
        if !self.bits.has(*key) {
            return None;
        }
        self.map.remove(key)
    }
    pub fn keys(&self) -> impl Iterator<Item = &crate::name::Name> { self.map.keys() }
    pub fn len(&self) -> usize { self.map.len() }
}

impl<V: Clone + 'static> std::ops::Index<&crate::name::Name> for NameBitMap<V> {
    type Output = V;
    fn index(&self, key: &crate::name::Name) -> &V { self.get(key).expect("environment metadata key") }
}

impl<V: Clone + serde::Serialize + 'static> serde::Serialize for NameBitMap<V> {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.map.serialize(serializer)
    }
}

impl<'de, V: Clone + serde::Deserialize<'de> + 'static> serde::Deserialize<'de> for NameBitMap<V> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        rustc_hash::FxHashMap::<crate::name::Name, V>::deserialize(deserializer).map(Self::from)
    }
}

/// A [`LayeredSet`] of [`Name`]s with a conservative chunked bitset pre-filter.
#[derive(Clone, Default)]
pub struct NameBitSet {
    set: LayeredSet<crate::name::Name>,
    bits: NameBits,
}

impl From<rustc_hash::FxHashSet<crate::name::Name>> for NameBitSet {
    fn from(s: rustc_hash::FxHashSet<crate::name::Name>) -> Self {
        let bits = NameBits::from_keys(s.iter().copied());
        Self { set: LayeredSet::from(s), bits }
    }
}

impl NameBitSet {
    pub fn enable_reclaim(&mut self) { self.set.enable_reclaim(); }
    pub fn disable_reclaim(&mut self) { self.set.disable_reclaim(); }
    pub fn freeze_for_fork(&mut self) {
        self.set.freeze_for_fork();
        self.bits.freeze_for_fork();
    }
    pub fn freeze_for_share(&mut self) {
        self.set.freeze_for_share();
        self.bits.freeze_for_share();
    }
    pub fn freeze_for_lane(&mut self) { self.set.freeze_for_lane(); self.bits.freeze_for_lane(); }
    pub fn identity(&self) -> LayeredSetIdentity<crate::name::Name> { self.set.identity() }
    pub fn same_identity(&self, id: &LayeredSetIdentity<crate::name::Name>) -> bool { self.set.same_identity(id) }
    pub fn reserve_imported(&mut self) { self.set.reserve_imported(); }
    pub fn insert(&mut self, key: crate::name::Name) -> bool {
        self.bits.set(key);
        self.set.insert(key)
    }
    pub fn remove(&mut self, key: &crate::name::Name) -> bool {
        if !self.bits.has(*key) {
            return false;
        }
        self.set.remove(key)
    }
    #[inline(always)]
    pub fn contains(&self, key: &crate::name::Name) -> bool {
        self.bits.has(*key) && self.set.contains(key)
    }
    pub fn len(&self) -> usize { self.set.len() }
    pub fn is_empty(&self) -> bool { self.set.is_empty() }
    pub fn iter(&self) -> impl Iterator<Item = &crate::name::Name> { self.set.iter() }
}

impl<'a> IntoIterator for &'a NameBitSet {
    type Item = &'a crate::name::Name;
    type IntoIter = Box<dyn Iterator<Item = &'a crate::name::Name> + 'a>;
    fn into_iter(self) -> Self::IntoIter { Box::new(self.iter()) }
}

impl std::iter::Extend<crate::name::Name> for NameBitSet {
    fn extend<I: IntoIterator<Item = crate::name::Name>>(&mut self, keys: I) {
        for key in keys { self.insert(key); }
    }
}

impl serde::Serialize for NameBitSet {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        self.set.serialize(serializer)
    }
}

impl<'de> serde::Deserialize<'de> for NameBitSet {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        rustc_hash::FxHashSet::<crate::name::Name>::deserialize(deserializer).map(Self::from)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The epoch maps in a frozen zygote, against a plain map: a fork's new epoch publishes a layer of 64 or more
    /// entries on its first write, and a replacement or removal of a key that layer took must still win over it.
    #[test]
    fn epoch_promotion_keeps_replacements_and_removals() {
        match leap_sys::process::fork_process().unwrap() {
            Some(pid) => assert_eq!(leap_sys::process::wait(pid), Ok(0), "the zygote model failed (its panic above)"),
            None => {
                let passed = std::panic::catch_unwind(epoch_promotion_model).is_ok();
                leap_sys::process::exit_now(if passed { 0 } else { 1 })
            }
        }
    }

    fn epoch_promotion_model() {
        use std::collections::HashMap;
        leap_sys::allocator::freeze_base();
        set_zygote_mode(true);
        let _publish = leap_sys::allocator::enter_zygote_shared();
        for n in [1u32, 2, 3, 63, 64, 65] {
            let fork = leap_sys::allocator::seal_publish_for_fork;
            let mut lane = LaneMap::<u32, u32>::default();
            let mut lane_drop = LaneMap::<u32, String>::default();
            let mut layered = LayeredMap::<u32, u32>::default();
            let mut frozen = FrozenMap::<u32, u32>::default();
            let mut set = FrozenSet::<u32>::default();
            let mut plain = HashMap::new();
            for i in 0..n {
                lane.insert(i, i);
                lane_drop.insert(i, format!("v{i}"));
                layered.insert(i, i);
                frozen.insert(i, i);
                set.insert(i);
                plain.insert(i, i);
            }
            // Each map's first write after a fork: a removal, then a replacement.
            fork();
            lane.remove_own(&1);
            lane_drop.remove_own(&1);
            layered.remove(&1);
            frozen.remove(&1);
            set.remove(&1);
            plain.remove(&1);
            // At n=1, key 1 is absent so `remove_own(&1)` is a no-op; for n>1 it must seal `own` without recopying.
            if n > 1 {
                assert!(lane.pub_tiers.iter().any(Option::is_some), "LaneMap must seal non-empty own at n={n}");
                assert!(lane_drop.pub_tiers.iter().any(Option::is_some), "LaneMap<String> must seal non-empty own at n={n}");
            }
            fork();
            lane.insert(0, 100);
            lane_drop.insert(0, "v100".to_string());
            // A 1-entry `own` map must seal into a published tier on the first real write in a new epoch.
            assert!(lane.pub_tiers.iter().any(Option::is_some), "LaneMap must seal non-empty own at n={n}");
            assert!(lane_drop.pub_tiers.iter().any(Option::is_some), "LaneMap<String> must seal non-empty own at n={n}");
            layered.insert(0, 100);
            frozen.insert(0, 100);
            plain.insert(0, 100);
            fork();
            lane.insert(n, n);
            lane_drop.insert(n, format!("v{n}"));
            lane.remove_own(&2);
            lane_drop.remove_own(&2);
            layered.remove(&2);
            frozen.remove(&2);
            set.remove(&2);
            plain.insert(n, n);
            plain.remove(&2);
            for i in 0..=n {
                let want = plain.get(&i);
                assert_eq!(lane.get(&i), want, "LaneMap, {n} entries, key {i}");
                assert_eq!(lane_drop.get(&i).map(String::as_str), want.map(|v| format!("v{v}")).as_deref(), "LaneMap<String>, {n} entries, key {i}");
                if i < n {
                    assert_eq!(layered.get(&i), want, "LayeredMap, {n} entries, key {i}");
                    assert_eq!(frozen.get(&i), want, "FrozenMap, {n} entries, key {i}");
                    assert_eq!(set.contains(&i), want.is_some(), "FrozenSet, {n} entries, key {i}");
                }
            }
        }
        // `AppendVec::layer_for_lane` must freeze inner open chunks so editing chunk 0 in a new epoch
        // does not re-clone an untouched sibling chunk.
        let mut av = AppendVec::<u32>::default();
        for i in 0..(APPEND_CHUNK_LEN * 2) as u32 {
            av.push(i);
        }
        av.layer_for_lane();
        leap_sys::allocator::seal_publish_for_fork();
        let chunk1_ptr = av.get(APPEND_CHUNK_LEN).unwrap() as *const u32 as usize;
        av[0] = 999;
        assert_eq!(av[0], 999);
        assert_eq!(av.get(APPEND_CHUNK_LEN).unwrap() as *const u32 as usize, chunk1_ptr);
        // Fable 2.4 regression: mutating a stale Shared::Zygote OUTSIDE in_publish_mode() (under
        // private mode) must still copy onto pub_arena rather than mutating the sealed box in place.
        let mut s = Shared::from(vec![1u32, 2, 3]);
        let old_ptr = (&*s as *const Vec<u32>) as usize;
        leap_sys::allocator::seal_publish_for_fork();
        {
            let _priv = leap_sys::allocator::enter_zygote_private();
            assert!(!leap_sys::allocator::in_publish_mode());
            assert!(s.is_stale_zygote());
            assert!(s.unique_mut().is_none());
            s.push(4);
            let new_ptr = (&*s as *const Vec<u32>) as usize;
            assert_ne!(new_ptr, old_ptr, "stale Shared::Zygote mutated in place outside publish mode");
            assert!(leap_sys::allocator::is_pub_ptr(new_ptr as *const u8), "new copy must live in pub_arena");
            assert!(!leap_sys::allocator::is_priv_ptr(new_ptr as *const u8));
        }
        // FrozenVec SparseOv regression: updates across multiple epochs preserve untouched chunks
        // and reflect all updates accurately.
        let mut fv: FrozenVec<u32> = (0..300u32).collect();
        fv.freeze();
        *fv.get_mut(5).unwrap() = 500;
        *fv.get_mut(200).unwrap() = 2000;
        leap_sys::allocator::seal_publish_for_fork();
        *fv.get_mut(10).unwrap() = 1000;
        *fv.get_mut(200).unwrap() = 2001;
        leap_sys::allocator::seal_publish_for_fork();
        *fv.get_mut(299).unwrap() = 2999;
        assert_eq!(fv[0], 0);
        assert_eq!(fv[5], 500);
        assert_eq!(fv[10], 1000);
        assert_eq!(fv[199], 199);
        assert_eq!(fv[200], 2001);
        assert_eq!(fv[299], 2999);
    }

    #[test]
    fn metadata_branches_share_imports_and_isolate_replacements_and_removals() {
        let mut current = LayeredMap::from([(1, vec![10]), (2, vec![20])].into_iter().collect::<rustc_hash::FxHashMap<_, _>>());
        let saved = current.clone();
        assert_eq!(current.insert(1, vec![11]), Some(vec![10]));
        assert_eq!(current.insert(3, vec![30]), None);
        assert_eq!(current.remove(&2), Some(vec![20]));
        assert_eq!(current.remove(&2), None);
        assert_eq!(current.remove(&3), Some(vec![30]));
        assert_eq!(current.insert(2, vec![21]), None);
        assert!(Shared::ptr_eq(&current.base, &saved.base));
        assert_eq!(saved[&1], vec![10]);
        assert_eq!(saved[&2], vec![20]);
        assert!(!saved.contains_key(&3));
        let restored: LayeredMap<i32, Vec<i32>> = bincode::deserialize(&bincode::serialize(&current).unwrap()).unwrap();
        assert_eq!(restored.len, 2);
        assert_eq!(restored[&1], vec![11]);
        assert_eq!(restored[&2], vec![21]);
        let decoded: rustc_hash::FxHashMap<i32, Vec<i32>> = bincode::deserialize(&bincode::serialize(&current).unwrap()).unwrap();
        assert_eq!(decoded, [(1, vec![11]), (2, vec![21])].into_iter().collect());
    }

    #[test]
    fn frozen_layered_map_isolates_writes_when_unshared() {
        let mut map = LayeredMap::from([(1, 10), (2, 20)].into_iter().collect::<rustc_hash::FxHashMap<_, _>>());
        let base_ptr = &*map.base as *const _;
        map.freeze_for_lane();
        assert_eq!(map.insert(1, 11), Some(10));
        assert_eq!(map.insert(3, 30), None);
        assert_eq!(map.remove(&2), Some(20));
        assert_eq!(&*map.base as *const _, base_ptr);
        assert_eq!(map.base.get(&1), Some(&10));
        assert_eq!(map.base.get(&2), Some(&20));
        assert_eq!(map.base.get(&3), None);
        assert_eq!(map.get(&1), Some(&11));
        assert_eq!(map.get(&2), None);
        assert_eq!(map.get(&3), Some(&30));
    }

    #[test]
    fn environment_vector_branches_share_prefix_and_isolate_updates() {
        let mut current = AppendVec::from(vec![1u32, 2, 3]);
        current.push(4);
        let saved = current.clone();
        current.push(5);
        current[3] = 40;
        assert!(Shared::ptr_eq(&current.base, &saved.base));
        assert_eq!(saved.len(), 4);
        assert_eq!(saved[3], 4);
        assert_eq!(current[3], 40);
        current[0] = 10;
        assert_eq!(saved[0], 1);
        let bytes = bincode::serialize(&current).unwrap();
        assert_eq!(bytes, bincode::serialize(&vec![10u32, 2, 3, 40, 5]).unwrap());
        let restored: AppendVec<u32> = bincode::deserialize(&bytes).unwrap();
        assert_eq!(restored.len(), 5);
        assert_eq!(restored[4], 5);
    }

    #[test]
    fn scoped_vector_changes_preserve_saved_environments_and_the_flat_encoding() {
        let mut current = AppendVec::from((0..4096u32).collect::<Vec<_>>());
        current.push(4096);
        current.push(4097);
        let saved = current.clone();
        assert_eq!(current.pop(), Some(4097));
        current.truncate(4096);
        assert!(Shared::ptr_eq(&current.base, &saved.base));
        current.push(99);
        current.truncate(3);
        current.push(10);
        for value in current.iter_mut() { *value += 1; }
        assert_eq!(current.iter().copied().collect::<Vec<_>>(), vec![1, 2, 3, 11]);
        assert_eq!(bincode::serialize(&current).unwrap(), bincode::serialize(&vec![1u32, 2, 3, 11]).unwrap());
        assert_eq!(saved.len(), 4098);
        assert_eq!(saved[4097], 4097);
    }

    /// An identity does not own its value: the owner changes it without a copy, and the changed value is another.
    #[test]
    fn identity_does_not_keep_the_value() {
        let mut elements = Vec::with_capacity(4);
        elements.extend([1, 2]);
        let mut value: Shared<Vec<u32>> = elements.into();
        let identity = Shared::identity(&value);
        assert!(identity.is(&value));
        let buffer = value.as_ptr();
        value.push(3);
        assert_eq!(value.as_ptr(), buffer, "no copy of the vector's elements");
        assert!(!identity.is(&value));
        let copy = value.clone();
        let identity = Shared::identity(&copy);
        assert!(identity.is(&value));
    }

    #[test]
    fn lane_map_own_shadows_zygote() {
        let mut map = LaneMap::default();
        map.insert(1u32, "z1");
        map.insert(2u32, "z2");
        map.layer_for_lane();
        assert_eq!(map.get(&1), Some(&"z1"));
        map.insert(1u32, "lane1");
        map.insert(3u32, "lane3");
        assert_eq!(map.get(&1), Some(&"lane1"));
        assert_eq!(map.get(&2), Some(&"z2"));
        assert_eq!(map.get(&3), Some(&"lane3"));
    }

    #[test]
    fn append_vec_chunk_boundaries_preserve_snapshots() {
        let mut v = AppendVec::from(vec![0u32, 1, 2]);
        for x in 3..2500u32 {
            v.push(x);
        }
        let snap = v.clone();
        assert_eq!(v.len(), 2500);
        assert_eq!(v.get(2500), None);
        assert_eq!(v.get(3500), None);
        for i in 0..2500usize {
            assert_eq!(v[i], i as u32);
        }
        v[1027] = 9999;
        assert_eq!(v[1027], 9999);
        assert_eq!(snap[1027], 1027);
        v.truncate(1027);
        assert_eq!(v.len(), 1027);
        assert_eq!(v.pop(), Some(1026));
        assert_eq!(v.len(), 1026);
        v.truncate(3);
        assert!(Shared::ptr_eq(&v.base, &snap.base));
        assert_eq!(snap.len(), 2500);
        assert_eq!(snap.iter().copied().collect::<Vec<_>>(), (0..2500u32).collect::<Vec<_>>());
        let encoded = bincode::serialize(&snap).expect("bincode serialize AppendVec");
        let decoded: AppendVec<u32> = bincode::deserialize(&encoded).expect("bincode deserialize AppendVec");
        assert_eq!(decoded.iter().copied().collect::<Vec<_>>(), (0..2500u32).collect::<Vec<_>>());
    }
}

/// Scratch tables retain ordinary declaration-sized storage; unusually large declarations release theirs
/// when their entries are discarded. This bounds retained capacity without limiting a live computation.
pub(crate) fn clear_map<K, V>(map: &mut rustc_hash::FxHashMap<K, V>) {
    if map.capacity() > 1 << 16 { *map = Default::default(); }
    else { map.clear(); }
}

pub(crate) fn clear_name_map<V>(map: &mut lean_rt::name::NameMap<V>) {
    if map.capacity() > 1 << 16 { *map = Default::default(); }
    else { map.clear(); }
}

pub(crate) fn clear_vec<T>(values: &mut Vec<T>) {
    if values.capacity() > 1 << 16 { *values = Vec::new(); }
    else { values.clear(); }
}

pub(crate) fn clear_set<T>(values: &mut rustc_hash::FxHashSet<T>) {
    if values.capacity() > 1 << 16 { *values = Default::default(); }
    else { values.clear(); }
}


/// Persistent map backed by an optional frozen base table, an optional post-base zygote table
/// (mutated in-place in the zygote and frozen to `&'static` in each forked lane), and an
/// `Option<im::HashMap>` lane overlay.
pub struct FrozenMap<K: 'static, V: 'static, S: 'static = rustc_hash::FxBuildHasher> {
    base: Option<&'static std::collections::HashMap<K, V, S>>,
    /// At most 4 inline published tiers, newest-first (`[t0 < 64, t1 < 512, t2 < 4096, t3]`).
    pub_tiers: [Option<&'static std::collections::HashMap<K, Option<V>, S>>; 4],
    zygote: Option<Shared<std::collections::HashMap<K, Option<V>, S>>>,
    overlay: Option<im::HashMap<K, Option<V>, S>>,
    ov_bloom: u64,
    shadowed: bool,
    reclaimable: bool,
}

impl<K: Eq + std::hash::Hash + Clone + std::fmt::Debug + 'static, V: Clone + std::fmt::Debug + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> std::fmt::Debug for FrozenMap<K, V, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}
impl<K: Clone + 'static, V: Clone + 'static, S: Clone + 'static> Clone for FrozenMap<K, V, S> {
    #[inline]
    fn clone(&self) -> Self {
        assert!(!self.reclaimable || !in_zygote_mode(), "reclaimable FrozenMap cloned in zygote");
        Self { base: self.base, pub_tiers: self.pub_tiers, zygote: self.zygote.clone(), overlay: self.overlay.clone(), ov_bloom: self.ov_bloom, shadowed: self.shadowed, reclaimable: false }
    }
}

impl<K: 'static, V: 'static, S: Default + 'static> Default for FrozenMap<K, V, S> {
    #[inline]
    fn default() -> Self {
        Self { base: None, pub_tiers: [None; 4], zygote: None, overlay: None, ov_bloom: 0, shadowed: false, reclaimable: false }
    }
}

impl<K: Eq + std::hash::Hash + Clone + 'static, V: Clone + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> FrozenMap<K, V, S> {
    /// Mark this map as uniquely owned in the zygote so superseded tiers are reclaimed via `pub_ded`.
    pub fn enable_reclaim(&mut self) {
        self.reclaimable = true;
    }
    /// Permanently disable reclamation (e.g. if a non-deferred zygote clone is taken).
    pub fn disable_reclaim(&mut self) {
        self.reclaimable = false;
    }

    #[inline]
    pub fn ptr_eq(&self, other: &Self) -> bool {
        let a = self.base.map_or(std::ptr::null(), |b| b as *const _);
        let b = other.base.map_or(std::ptr::null(), |b| b as *const _);
        if !std::ptr::eq(a, b) { return false; }
        if !tiers_ptr_eq(&self.pub_tiers, &other.pub_tiers) { return false; }
        let same_zyg = match (&self.zygote, &other.zygote) {
            (None, None) => true,
            (Some(x), Some(y)) => Shared::ptr_eq(x, y),
            _ => false,
        };
        if !same_zyg { return false; }
        match (&self.overlay, &other.overlay) {
            (None, None) => true,
            (Some(x), Some(y)) => x.ptr_eq(y),
            _ => false,
        }
    }

    #[inline]
    fn ov_mut(&mut self) -> &mut im::HashMap<K, Option<V>, S> {
        self.overlay.get_or_insert_with(|| im::HashMap::with_hasher(S::default()))
    }

    #[inline]
    fn promote_stale_zygote(&mut self) {
        if leap_sys::allocator::zygote_routing()
            && let Some(z) = &self.zygote
            && (z.is_stale_zygote() || z.is_frozen())
            && !z.is_empty()
        {
            let reclaim = self.reclaimable;
            let old_ref: &'static std::collections::HashMap<K, Option<V>, S> = {
                let _g = if reclaim {
                    leap_sys::allocator::enter_zygote_dedicated_pages()
                } else {
                    leap_sys::allocator::enter_zygote_shared()
                };
                match self.zygote.take().unwrap() {
                    Shared::Frozen(r) => r,
                    Shared::Zygote(b, _) => Box::leak(b),
                    Shared::Live(rc) => Box::leak(Box::new((*rc).clone())),
                    Shared::Moved => unreachable!(),
                }
            };
            promote_std_map_tier(&mut self.pub_tiers, old_ref, reclaim);
        }
    }

    #[inline]
    fn zyg_mut(&mut self) -> &mut std::collections::HashMap<K, Option<V>, S> {
        self.promote_stale_zygote();
        let _g = leap_sys::allocator::zygote_routing().then(|| {
            if self.reclaimable {
                leap_sys::allocator::enter_zygote_dedicated_pages()
            } else {
                leap_sys::allocator::enter_zygote_shared()
            }
        });
        self.zygote.get_or_insert_with(|| Shared::from(std::collections::HashMap::with_hasher(S::default()))).make_mut()
    }

    #[inline(always)]
    fn get_inherited<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        if !self.shadowed {
            if let Some(b) = self.base
                && let Some(v) = b.get(key)
            {
                return Some(v);
            }
            if let Some(m) = self.pub_tiers[3] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(m) = self.pub_tiers[2] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(m) = self.pub_tiers[1] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(m) = self.pub_tiers[0] && let Some(entry) = m.get(key) {
                return entry.as_ref();
            }
            if let Some(z) = &self.zygote
                && let Some(entry) = z.get(key)
            {
                return entry.as_ref();
            }
            return None;
        }
        if let Some(z) = &self.zygote
            && let Some(entry) = z.get(key)
        {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[0] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[1] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[2] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        if let Some(m) = self.pub_tiers[3] && let Some(entry) = m.get(key) {
            return entry.as_ref();
        }
        self.base.and_then(|b| b.get(key))
    }

    #[inline]
    fn get_lower_key_value<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<(&K, &V)>
    where
        K: std::borrow::Borrow<Q>,
    {
        for layer in self.pub_tiers.into_iter().flatten() {
            if let Some((k, opt_v)) = layer.get_key_value(key) {
                return opt_v.as_ref().map(|v| (k, v));
            }
        }
        self.base.and_then(|b| b.get_key_value(key))
    }

    #[inline]
    fn lower_contains_key<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.base.is_some_and(|b| b.contains_key(key))
            || self.pub_tiers.iter().flatten().any(|l| l.contains_key(key))
    }

    #[inline]
    pub fn get<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> Option<&V>
    where
        K: std::borrow::Borrow<Q>,
    {
        if self.ov_bloom != 0 {
            let mask = bloom_mask(key);
            if (self.ov_bloom & mask) == mask
                && let Some(ov) = &self.overlay
                && let Some(entry) = ov.get(key)
            {
                return entry.as_ref();
            }
        }
        self.get_inherited(key)
    }

    #[inline]
    pub fn contains_key<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        self.get(key).is_some()
    }

    #[inline]
    fn absorb_overlay_for_zygote(&mut self) {
        self.ov_bloom = 0;
        if let Some(ov) = self.overlay.take() {
            if !ov.is_empty() {
                self.shadowed = true;
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                let z = self.zyg_mut();
                for (k, v) in ov.iter() {
                    z.insert(k.clone(), v.clone());
                }
            }
            std::mem::forget(ov);
        }
    }

    #[inline]
    pub fn insert(&mut self, key: K, value: V) -> Option<V> {
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            let old = self.get_inherited(&key).cloned();
            if old.is_some() {
                self.shadowed = true;
            }
            let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                .then(leap_sys::allocator::enter_zygote_dedicated_pages);
            self.zyg_mut().insert(key, Some(value));
            return old;
        }
        let old = if self.overlay.as_ref().is_some_and(|ov| ov.contains_key(&key)) {
            None
        } else {
            self.get_inherited(&key).cloned()
        };
        self.ov_bloom |= bloom_mask(&key);
        let prev = self.ov_mut().insert(key, Some(value));
        if let Some(p) = prev { p } else { old }
    }

    #[inline]
    pub fn remove<Q: ?Sized + Eq + std::hash::Hash>(&mut self, key: &Q) -> Option<V>
    where
        K: std::borrow::Borrow<Q>,
        Q: ToOwned<Owned = K>,
    {
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            let old = self.get_inherited(key)?.clone();
            // A new epoch's first write publishes the zygote's layer: the key is then in a lower one.
            self.zyg_mut();
            if self.lower_contains_key(key) {
                self.shadowed = true;
                let k_owned = key.to_owned();
                let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                    .then(leap_sys::allocator::enter_zygote_dedicated_pages);
                self.zyg_mut().insert(k_owned, None);
            } else if self.zygote.is_some() {
                self.zyg_mut().remove(key);
            }
            return Some(old);
        }
        let in_inherited = self.get_inherited(key).is_some();
        if let Some(ov) = &mut self.overlay
            && ov.contains_key(key)
        {
            if in_inherited {
                self.ov_bloom |= bloom_mask(key);
                return ov.insert(key.to_owned(), None).flatten();
            } else {
                return ov.remove(key).flatten();
            }
        }
        if let Some(v) = self.get_inherited(key).cloned() {
            self.ov_bloom |= bloom_mask(key);
            self.ov_mut().insert(key.to_owned(), None);
            return Some(v);
        }
        None
    }

    #[inline]
    pub fn retain(&mut self, mut keep: impl FnMut(&K, &V) -> bool) {
        let mut to_remove = Vec::new();
        for (k, v) in self.iter() {
            if !keep(k, v) {
                to_remove.push(k.clone());
            }
        }
        for k in to_remove {
            self.remove(&k);
        }
    }

    pub fn get_mut<Q>(&mut self, key: &Q) -> Option<&mut V>
    where
        K: std::borrow::Borrow<Q>,
        Q: ?Sized + std::hash::Hash + Eq,
    {
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            self.promote_stale_zygote();
            let seeded = if self.zygote.as_ref().is_some_and(|z| z.contains_key(key)) {
                None
            } else {
                let (orig_k, orig_v) = self.get_lower_key_value(key)?;
                Some((orig_k.clone(), orig_v.clone()))
            };
            if seeded.is_some() {
                self.shadowed = true;
            }
            let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                .then(leap_sys::allocator::enter_zygote_dedicated_pages);
            let z = self.zyg_mut();
            if let Some((orig_k, orig_v)) = seeded {
                z.insert(orig_k, Some(orig_v));
            }
            return z.get_mut(key).and_then(Option::as_mut);
        }
        let seeded = if self.overlay.as_ref().is_some_and(|ov| ov.contains_key(key)) {
            None
        } else {
            let found = if let Some(z) = &self.zygote
                && let Some((orig_k, opt_v)) = z.get_key_value(key)
            {
                opt_v.as_ref().map(|v| (orig_k.clone(), v.clone()))
            } else {
                self.get_lower_key_value(key).map(|(k, v)| (k.clone(), v.clone()))
            };
            Some(found?)
        };
        if seeded.is_some() {
            self.ov_bloom |= bloom_mask(key);
        }
        let ov = self.ov_mut();
        if let Some((orig_k, orig_v)) = seeded {
            ov.insert(orig_k, Some(orig_v));
        }
        ov.get_mut(key).and_then(Option::as_mut)
    }

    #[inline]
    pub fn entry_or_insert_with(&mut self, key: K, f: impl FnOnce() -> V) -> &mut V {
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            self.promote_stale_zygote();
            let mut f = Some(f);
            let mut from_lower = false;
            let seeded = if self.zygote.as_ref().is_some_and(|z| z.contains_key(&key)) {
                None
            } else if let Some((_, v)) = self.get_lower_key_value(&key) {
                from_lower = true;
                Some(v.clone())
            } else {
                Some(f.take().unwrap()())
            };
            if from_lower {
                self.shadowed = true;
            }
            let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                .then(leap_sys::allocator::enter_zygote_dedicated_pages);
            let z = self.zyg_mut();
            if let Some(v) = seeded {
                z.insert(key.clone(), Some(v));
            } else if z.get(&key).is_some_and(Option::is_none) {
                let v = {
                    let _dense = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                    f.take().unwrap()()
                };
                z.insert(key.clone(), Some(v));
            }
            return z.get_mut(&key).and_then(Option::as_mut).expect("inserted entry");
        }
        let mut f = Some(f);
        let seeded = if self.overlay.as_ref().is_some_and(|ov| ov.contains_key(&key)) {
            None
        } else {
            Some(self.get_inherited(&key).cloned().unwrap_or_else(|| f.take().unwrap()()))
        };
        self.ov_bloom |= bloom_mask(&key);
        let ov = self.ov_mut();
        if let Some(v) = seeded {
            ov.insert(key.clone(), Some(v));
        } else if ov.get(&key).is_some_and(Option::is_none) {
            ov.insert(key.clone(), Some(f.take().unwrap()()));
        }
        ov.get_mut(&key).and_then(Option::as_mut).expect("inserted entry")
    }

    #[inline]
    pub fn entry_or_default(&mut self, key: K) -> &mut V where V: Default {
        self.entry_or_insert_with(key, V::default)
    }

    pub fn clear(&mut self) {
        self.base = None;
        self.pub_tiers = [None; 4];
        self.zygote = None;
        self.overlay = None;
        self.ov_bloom = 0;
        self.shadowed = false;
    }

    pub fn is_empty(&self) -> bool {
        if self.base.is_none() && self.pub_tiers.iter().all(Option::is_none) && self.zygote.is_none() {
            return self.overlay.as_ref().is_none_or(|ov| ov.values().all(Option::is_none));
        }
        self.iter().next().is_none()
    }

    pub fn len(&self) -> usize {
        let has_pub = self.pub_tiers.iter().any(Option::is_some);
        if !has_pub && self.zygote.is_none() && self.overlay.is_none() {
            return self.base.map_or(0, |b| b.len());
        }
        if has_pub {
            return self.iter().count();
        }
        let mut n = self.base.map_or(0, |b| b.len());
        if let Some(z) = &self.zygote {
            for (k, v) in z.iter() {
                let in_base = self.base.is_some_and(|b| b.contains_key(k));
                match (in_base, v.is_some()) {
                    (false, true) => n += 1,
                    (true, false) => n -= 1,
                    _ => {}
                }
            }
        }
        if let Some(ov) = &self.overlay {
            for (k, v) in ov.iter() {
                let in_inh = self.get_inherited(k).is_some();
                match (in_inh, v.is_some()) {
                    (false, true) => n += 1,
                    (true, false) => n -= 1,
                    _ => {}
                }
            }
        }
        n
    }

    pub fn iter(&self) -> impl Iterator<Item = (&K, &V)> {
        let zyg = self.zygote.as_deref();
        let tiers = self.pub_tiers;
        let ov = self.overlay.as_ref();
        let base_iter = self.base.into_iter().flat_map(|b| b.iter()).filter(move |(k, _)| {
            !ov.is_some_and(|m| m.contains_key(*k))
                && !zyg.is_some_and(|z| z.contains_key(*k))
                && !tiers.iter().flatten().any(|l| l.contains_key(*k))
        });
        let pub_iter = (0..4usize).rev().flat_map(move |idx| {
            tiers[idx].into_iter().flat_map(move |layer| {
                layer.iter().filter_map(move |(k, v)| {
                    if ov.is_some_and(|m| m.contains_key(k))
                        || zyg.is_some_and(|z| z.contains_key(k))
                        || tiers[..idx].iter().flatten().any(|newer| newer.contains_key(k))
                    {
                        return None;
                    }
                    v.as_ref().map(|v| (k, v))
                })
            })
        });
        let zyg_iter = zyg.into_iter().flat_map(|z| z.iter()).filter_map(move |(k, v)| {
            if ov.is_some_and(|m| m.contains_key(k)) { return None; }
            v.as_ref().map(|v| (k, v))
        });
        let over_iter = ov.into_iter().flat_map(|m| m.iter()).filter_map(|(k, v)| v.as_ref().map(|v| (k, v)));
        base_iter.chain(pub_iter).chain(zyg_iter).chain(over_iter)
    }

    pub fn keys(&self) -> impl Iterator<Item = &K> {
        self.iter().map(|(k, _)| k)
    }

    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.iter().map(|(_, v)| v)
    }

    /// Borrow post-base zygote storage read-only inside a forked lane without touching zygote pages.
    pub fn layer_for_lane(&mut self) {
        if let Some(z) = &mut self.zygote {
            z.freeze_in_lane();
        }
    }

    pub fn layer_for_publish_values(&mut self, mut f: impl FnMut(&mut V)) {
        if in_zygote_mode() {
            self.absorb_overlay_for_zygote();
        }
        if let Some(z) = &mut self.zygote {
            z.freeze_with(|m| {
                for v in m.values_mut().flatten() {
                    f(v);
                }
            });
        }
    }

    /// Flatten `base + zygote + overlay` into a single read-only base table (called once in `freeze_base()`).
    pub fn freeze(&mut self) where K: 'static, V: 'static, S: 'static {
        self.freeze_values(|_| {});
    }

    /// Flatten `base + zygote + overlay` into a read-only base table, applying `f` to freeze each value first.
    pub fn freeze_values(&mut self, mut f: impl FnMut(&mut V)) where K: 'static, V: 'static, S: 'static {
        let has_pub = self.pub_tiers.iter().any(Option::is_some);
        let has_zyg = self.zygote.as_ref().is_some_and(|z| !z.is_empty());
        let has_ov = self.overlay.as_ref().is_some_and(|ov| !ov.is_empty());
        if !has_pub && !has_zyg && !has_ov {
            self.pub_tiers = [None; 4];
            self.zygote = None;
            self.overlay = None;
            self.ov_bloom = 0;
            self.shadowed = false;
            return;
        }
        let mut flat: std::collections::HashMap<K, V, S> = std::collections::HashMap::with_capacity_and_hasher(self.len(), S::default());
        for (k, v) in self.iter() {
            let mut v = v.clone();
            f(&mut v);
            flat.insert(k.clone(), v);
        }
        let _ = flat.len();
        self.base = if flat.is_empty() { None } else { Some(Box::leak(Box::new(flat))) };
        self.pub_tiers = [None; 4];
        self.zygote = None;
        self.overlay = None;
        self.ov_bloom = 0;
        self.shadowed = false;
    }
}

impl<K: Eq + std::hash::Hash + Clone + 'static, V: Clone + PartialEq + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> PartialEq for FrozenMap<K, V, S> {
    fn eq(&self, other: &Self) -> bool {
        if self.len() != other.len() { return false; }
        self.iter().all(|(k, v)| other.get(k) == Some(v))
    }
}
impl<K: Eq + std::hash::Hash + Clone + 'static, V: Clone + Eq + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> Eq for FrozenMap<K, V, S> {}

impl<Q: ?Sized + Eq + std::hash::Hash, K: Eq + std::hash::Hash + Clone + std::borrow::Borrow<Q> + 'static, V: Clone + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> std::ops::Index<&Q> for FrozenMap<K, V, S> {
    type Output = V;
    fn index(&self, key: &Q) -> &V { self.get(key).expect("no entry found for key") }
}

impl<K: Eq + std::hash::Hash + Clone + 'static, V: Clone + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> FromIterator<(K, V)> for FrozenMap<K, V, S> {
    fn from_iter<I: IntoIterator<Item = (K, V)>>(iter: I) -> Self {
        let mut m = Self::default();
        for (k, v) in iter { m.insert(k, v); }
        m
    }
}

impl<K: Eq + std::hash::Hash + Clone + 'static, V: Clone + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> From<std::collections::HashMap<K, V, S>> for FrozenMap<K, V, S> {
    fn from(map: std::collections::HashMap<K, V, S>) -> Self {
        map.into_iter().collect()
    }
}

impl<K: Eq + std::hash::Hash + Clone + serde::Serialize + 'static, V: Clone + serde::Serialize + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> serde::Serialize for FrozenMap<K, V, S> {
    fn serialize<Ser: serde::Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        use serde::ser::SerializeMap;
        let mut map = serializer.serialize_map(Some(self.len()))?;
        for (k, v) in self.iter() { map.serialize_entry(k, v)?; }
        map.end()
    }
}

impl<'de, K: Eq + std::hash::Hash + Clone + serde::Deserialize<'de> + 'static, V: Clone + serde::Deserialize<'de> + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> serde::Deserialize<'de> for FrozenMap<K, V, S> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Vst<K, V, S>(std::marker::PhantomData<(K, V, S)>);
        impl<'de, K: Eq + std::hash::Hash + Clone + serde::Deserialize<'de> + 'static, V: Clone + serde::Deserialize<'de> + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> serde::de::Visitor<'de> for Vst<K, V, S> {
            type Value = FrozenMap<K, V, S>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("a map") }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut access: A) -> Result<Self::Value, A::Error> {
                if in_zygote_mode() {
                    let mut flat: std::collections::HashMap<K, V, S> =
                        std::collections::HashMap::with_capacity_and_hasher(access.size_hint().unwrap_or(0), S::default());
                    while let Some((k, v)) = access.next_entry()? {
                        flat.insert(k, v);
                    }
                    return Ok(FrozenMap {
                        base: if flat.is_empty() { None } else { Some(Box::leak(Box::new(flat))) },
                        pub_tiers: [None; 4],
                        zygote: None,
                        overlay: None,
                        ov_bloom: 0,
                        shadowed: false,
                        reclaimable: false,
                    });
                }
                let mut m = FrozenMap::default();
                while let Some((k, v)) = access.next_entry()? { m.insert(k, v); }
                Ok(m)
            }
        }
        deserializer.deserialize_map(Vst(std::marker::PhantomData))
    }
}

/// Persistent set backed by an optional frozen base hash set, an optional post-base zygote table,
/// and an `Option<im::HashMap>` lane overlay.
pub struct FrozenSet<K: 'static, S: 'static = rustc_hash::FxBuildHasher> {
    base: Option<&'static std::collections::HashSet<K, S>>,
    /// At most 4 inline published tiers, newest-first (`[t0 < 64, t1 < 512, t2 < 4096, t3]`).
    pub_tiers: [Option<&'static std::collections::HashMap<K, bool, S>>; 4],
    zygote: Option<Shared<std::collections::HashMap<K, bool, S>>>,
    overlay: Option<im::HashMap<K, bool, S>>,
    len: usize,
    ov_bloom: u64,
    shadowed: bool,
    reclaimable: bool,
}

impl<K: Eq + std::hash::Hash + Clone + std::fmt::Debug + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> std::fmt::Debug for FrozenSet<K, S> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}
impl<K: Clone + 'static, S: Clone + 'static> Clone for FrozenSet<K, S> {
    #[inline]
    fn clone(&self) -> Self {
        assert!(!self.reclaimable || !in_zygote_mode(), "reclaimable FrozenSet cloned in zygote");
        Self { base: self.base, pub_tiers: self.pub_tiers, zygote: self.zygote.clone(), overlay: self.overlay.clone(), len: self.len, ov_bloom: self.ov_bloom, shadowed: self.shadowed, reclaimable: false }
    }
}

impl<K: 'static, S: Default + 'static> Default for FrozenSet<K, S> {
    #[inline]
    fn default() -> Self {
        Self { base: None, pub_tiers: [None; 4], zygote: None, overlay: None, len: 0, ov_bloom: 0, shadowed: false, reclaimable: false }
    }
}

impl<K: Eq + std::hash::Hash + Clone + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> FrozenSet<K, S> {
    /// Mark this set as uniquely owned in the zygote so superseded tiers are reclaimed via `pub_ded`.
    pub fn enable_reclaim(&mut self) {
        self.reclaimable = true;
    }

    #[inline]
    fn ov_mut(&mut self) -> &mut im::HashMap<K, bool, S> {
        self.overlay.get_or_insert_with(|| im::HashMap::with_hasher(S::default()))
    }

    #[inline]
    fn promote_stale_zygote(&mut self) {
        if leap_sys::allocator::zygote_routing()
            && let Some(z) = &self.zygote
            && (z.is_stale_zygote() || z.is_frozen())
            && !z.is_empty()
        {
            let reclaim = self.reclaimable;
            let old_ref: &'static std::collections::HashMap<K, bool, S> = {
                let _g = if reclaim {
                    leap_sys::allocator::enter_zygote_dedicated_pages()
                } else {
                    leap_sys::allocator::enter_zygote_shared()
                };
                match self.zygote.take().unwrap() {
                    Shared::Frozen(r) => r,
                    Shared::Zygote(b, _) => Box::leak(b),
                    Shared::Live(rc) => Box::leak(Box::new((*rc).clone())),
                    Shared::Moved => unreachable!(),
                }
            };
            promote_std_map_tier(&mut self.pub_tiers, old_ref, reclaim);
        }
    }

    #[inline]
    fn zyg_mut(&mut self) -> &mut std::collections::HashMap<K, bool, S> {
        self.promote_stale_zygote();
        let _g = leap_sys::allocator::zygote_routing().then(|| {
            if self.reclaimable {
                leap_sys::allocator::enter_zygote_dedicated_pages()
            } else {
                leap_sys::allocator::enter_zygote_shared()
            }
        });
        self.zygote.get_or_insert_with(|| Shared::from(std::collections::HashMap::with_hasher(S::default()))).make_mut()
    }

    #[inline]
    fn lower_contains<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        for layer in self.pub_tiers.into_iter().flatten() {
            if let Some(&present) = layer.get(key) {
                return present;
            }
        }
        self.base.is_some_and(|b| b.contains(key))
    }

    #[inline(always)]
    fn contains_inherited<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        if !self.shadowed {
            if self.base.is_some_and(|b| b.contains(key)) {
                return true;
            }
            if let Some(m) = self.pub_tiers[3] && let Some(&present) = m.get(key) {
                return present;
            }
            if let Some(m) = self.pub_tiers[2] && let Some(&present) = m.get(key) {
                return present;
            }
            if let Some(m) = self.pub_tiers[1] && let Some(&present) = m.get(key) {
                return present;
            }
            if let Some(m) = self.pub_tiers[0] && let Some(&present) = m.get(key) {
                return present;
            }
            return self.zygote.as_ref().and_then(|z| z.get(key).copied()).unwrap_or(false);
        }
        if let Some(z) = &self.zygote
            && let Some(&present) = z.get(key)
        {
            return present;
        }
        if let Some(m) = self.pub_tiers[0] && let Some(&present) = m.get(key) {
            return present;
        }
        if let Some(m) = self.pub_tiers[1] && let Some(&present) = m.get(key) {
            return present;
        }
        if let Some(m) = self.pub_tiers[2] && let Some(&present) = m.get(key) {
            return present;
        }
        if let Some(m) = self.pub_tiers[3] && let Some(&present) = m.get(key) {
            return present;
        }
        self.base.is_some_and(|b| b.contains(key))
    }

    #[inline]
    pub fn contains<Q: ?Sized + Eq + std::hash::Hash>(&self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
    {
        if self.ov_bloom != 0 {
            let mask = bloom_mask(key);
            if (self.ov_bloom & mask) == mask
                && let Some(ov) = &self.overlay
                && let Some(&present) = ov.get(key)
            {
                return present;
            }
        }
        self.contains_inherited(key)
    }

    #[inline]
    fn absorb_overlay_for_zygote(&mut self) {
        self.ov_bloom = 0;
        if let Some(ov) = self.overlay.take() {
            if !ov.is_empty() {
                self.shadowed = true;
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                let z = self.zyg_mut();
                for (k, &v) in ov.iter() {
                    z.insert(k.clone(), v);
                }
            }
            std::mem::forget(ov);
        }
    }

    #[inline]
    pub fn insert(&mut self, key: K) -> bool {
        if self.contains(&key) { return false; }
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                .then(leap_sys::allocator::enter_zygote_dedicated_pages);
            self.zyg_mut().insert(key, true);
        } else {
            self.ov_bloom |= bloom_mask(&key);
            self.ov_mut().insert(key, true);
        }
        self.len += 1;
        true
    }

    #[inline]
    pub fn remove<Q: ?Sized + Eq + std::hash::Hash>(&mut self, key: &Q) -> bool
    where
        K: std::borrow::Borrow<Q>,
        Q: ToOwned<Owned = K>,
    {
        if !self.contains(key) { return false; }
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            // A new epoch's first write publishes the zygote's layer: the key is then in a lower one.
            self.zyg_mut();
            if self.lower_contains(key) {
                self.shadowed = true;
                let k_owned = key.to_owned();
                let _g = (self.reclaimable && leap_sys::allocator::zygote_routing())
                    .then(leap_sys::allocator::enter_zygote_dedicated_pages);
                self.zyg_mut().insert(k_owned, false);
            } else if self.zygote.is_some() {
                self.zyg_mut().remove(key);
            }
            self.len -= 1;
            return true;
        }
        if self.contains_inherited(key) {
            self.ov_bloom |= bloom_mask(key);
            self.ov_mut().insert(key.to_owned(), false);
        } else if let Some(ov) = &mut self.overlay {
            ov.remove(key);
        }
        self.len -= 1;
        true
    }

    #[inline(always)]
    pub fn len(&self) -> usize {
        self.len
    }

    #[inline(always)]
    pub fn is_empty(&self) -> bool { self.len == 0 }

    pub fn iter(&self) -> impl Iterator<Item = &K> {
        let tiers = self.pub_tiers;
        let zyg = self.zygote.as_deref();
        let ov = self.overlay.as_ref();
        let base_iter = self.base.into_iter().flat_map(|b| b.iter()).filter(move |k| {
            !ov.is_some_and(|m| m.contains_key(*k))
                && !zyg.is_some_and(|z| z.contains_key(*k))
                && !tiers.iter().flatten().any(|l| l.contains_key(*k))
        });
        let pub_iter = (0..4usize).rev().flat_map(move |idx| {
            tiers[idx].into_iter().flat_map(move |layer| {
                layer.iter().filter_map(move |(k, &p)| {
                    if !p { return None; }
                    if ov.is_some_and(|m| m.contains_key(k)) || zyg.is_some_and(|z| z.contains_key(k)) { return None; }
                    if tiers[..idx].iter().flatten().any(|l| l.contains_key(k)) { return None; }
                    Some(k)
                })
            })
        });
        let zyg_iter = zyg.into_iter().flat_map(|z| z.iter()).filter_map(move |(k, &p)| {
            if ov.is_some_and(|m| m.contains_key(k)) { return None; }
            p.then_some(k)
        });
        let over_iter = ov.into_iter().flat_map(|m| m.iter()).filter_map(|(k, &p)| p.then_some(k));
        base_iter.chain(pub_iter).chain(zyg_iter).chain(over_iter)
    }

    pub fn layer_for_lane(&mut self) {
        if let Some(z) = &mut self.zygote {
            z.freeze_in_lane();
        }
    }

    pub fn freeze(&mut self) where K: 'static, S: 'static {
        let has_pub = self.pub_tiers.iter().any(Option::is_some);
        let has_zyg = self.zygote.as_ref().is_some_and(|z| !z.is_empty());
        let has_ov = self.overlay.as_ref().is_some_and(|ov| !ov.is_empty());
        if !has_pub && !has_zyg && !has_ov {
            self.pub_tiers = [None; 4];
            self.zygote = None;
            self.overlay = None;
            self.ov_bloom = 0;
            self.shadowed = false;
            return;
        }
        let mut flat: std::collections::HashSet<K, S> = std::collections::HashSet::with_capacity_and_hasher(self.len(), S::default());
        for k in self.iter() {
            flat.insert(k.clone());
        }
        let flat_len = flat.len();
        self.base = if flat.is_empty() { None } else { Some(Box::leak(Box::new(flat))) };
        self.pub_tiers = [None; 4];
        self.zygote = None;
        self.overlay = None;
        self.len = flat_len;
        self.ov_bloom = 0;
        self.shadowed = false;
    }
}

impl<K: Eq + std::hash::Hash + Clone + serde::Serialize + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> serde::Serialize for FrozenSet<K, S> {
    fn serialize<Ser: serde::Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len()))?;
        for k in self.iter() { seq.serialize_element(k)?; }
        seq.end()
    }
}

impl<'de, K: Eq + std::hash::Hash + Clone + serde::Deserialize<'de> + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> serde::Deserialize<'de> for FrozenSet<K, S> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Vst<K, S>(std::marker::PhantomData<(K, S)>);
        impl<'de, K: Eq + std::hash::Hash + Clone + serde::Deserialize<'de> + 'static, S: std::hash::BuildHasher + Default + Clone + 'static> serde::de::Visitor<'de> for Vst<K, S> {
            type Value = FrozenSet<K, S>;
            fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result { f.write_str("a sequence") }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut access: A) -> Result<Self::Value, A::Error> {
                if in_zygote_mode() {
                    let mut flat: std::collections::HashSet<K, S> =
                        std::collections::HashSet::with_capacity_and_hasher(access.size_hint().unwrap_or(0), S::default());
                    while let Some(k) = access.next_element()? { flat.insert(k); }
                    let flat_len = flat.len();
                    return Ok(FrozenSet {
                        base: if flat.is_empty() { None } else { Some(Box::leak(Box::new(flat))) },
                        pub_tiers: [None; 4],
                        zygote: None,
                        overlay: None,
                        len: flat_len,
                        ov_bloom: 0,
                        shadowed: false,
                        reclaimable: false,
                    });
                }
                let mut s = FrozenSet::default();
                while let Some(k) = access.next_element()? { s.insert(k); }
                Ok(s)
            }
        }
        deserializer.deserialize_seq(Vst(std::marker::PhantomData))
    }
}

/// Two-level radix sparse chunk overlay for [`FrozenVec`]'s post-base zygote overrides.
/// Uses adaptive chunk sizes (`8` for large types like `discr::Node`, `16` for medium, `64` for
/// small) and stores chunks as `Shared<Box<[Option<T>]>>` in both `open` and `dirs` so promoting
/// an open epoch's chunks into `dirs` moves frozen handles in O(1) without cloning chunk elements.
struct SparseOv<T: Clone + 'static> {
    dirs: &'static [Option<&'static [Option<Shared<Box<[Option<T>]>>>]>],
    open: Shared<rustc_hash::FxHashMap<usize, Shared<Box<[Option<T>]>>>>,
    epoch: u64,
    non_empty: bool,
}

impl<T: Clone + 'static> Clone for SparseOv<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            dirs: self.dirs,
            open: self.open.clone(),
            epoch: self.epoch,
            non_empty: self.non_empty,
        }
    }
}

impl<T: Clone + 'static> Default for SparseOv<T> {
    #[inline]
    fn default() -> Self {
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        Self {
            dirs: &[],
            open: Shared::from(rustc_hash::FxHashMap::default()),
            epoch: leap_sys::allocator::publish_epoch(),
            non_empty: false,
        }
    }
}

impl<T: Clone + 'static> SparseOv<T> {
    const CHUNK_SHIFT: usize = chunk_shift_for::<T>();
    const CHUNK_LEN: usize = 1 << Self::CHUNK_SHIFT;
    const CHUNK_MASK: usize = Self::CHUNK_LEN - 1;

    #[inline]
    fn is_empty(&self) -> bool {
        !self.non_empty
    }

    #[inline]
    fn frozen_chunk(&self, c: usize) -> Option<&Shared<Box<[Option<T>]>>> {
        self.dirs.get(c >> 6)?.as_ref()?.get(c & 63)?.as_ref()
    }

    #[inline]
    fn get(&self, i: usize) -> Option<&T> {
        if !self.non_empty {
            return None;
        }
        let c = i >> Self::CHUNK_SHIFT;
        let off = i & Self::CHUNK_MASK;
        if !self.open.is_empty()
            && let Some(ch) = self.open.get(&c)
        {
            return ch[off].as_ref();
        }
        self.frozen_chunk(c)?.get(off)?.as_ref()
    }

    fn promote_epoch(&mut self) {
        if !leap_sys::allocator::zygote_routing() {
            return;
        }
        let cur = leap_sys::allocator::publish_epoch();
        if self.epoch >= cur {
            return;
        }
        if !self.open.is_empty() {
            let old_open = {
                let _shared = leap_sys::allocator::enter_zygote_shared();
                std::mem::replace(&mut self.open, Shared::from(rustc_hash::FxHashMap::default()))
            };
            let old_open_ref: &'static rustc_hash::FxHashMap<usize, Shared<Box<[Option<T>]>>> = match old_open {
                Shared::Frozen(r) => r,
                Shared::Zygote(b, _) => Box::leak(b),
                Shared::Live(rc) => {
                    let _shared = leap_sys::allocator::enter_zygote_shared();
                    Box::leak(Box::new((*rc).clone()))
                }
                Shared::Moved => unreachable!(),
            };
            let mut max_dir = self.dirs.len();
            let mut by_dir: rustc_hash::FxHashMap<usize, Vec<(usize, Shared<Box<[Option<T>]>>)>> = {
                let _priv = leap_sys::allocator::enter_zygote_private();
                Default::default()
            };
            for (&c, ch) in old_open_ref.iter() {
                let d = c >> 6;
                if d + 1 > max_dir {
                    max_dir = d + 1;
                }
                let frozen_ch = match ch {
                    Shared::Frozen(r) => Shared::Frozen(*r),
                    Shared::Zygote(b, _) => Shared::Frozen(&**b),
                    Shared::Live(_) => {
                        let _shared = leap_sys::allocator::enter_zygote_shared();
                        let mut h = ch.clone();
                        h.freeze();
                        h
                    }
                    Shared::Moved => unreachable!(),
                };
                let _priv = leap_sys::allocator::enter_zygote_private();
                by_dir.entry(d).or_default().push((c & 63, frozen_ch));
            }
            {
                let ptr = old_open_ref.iter().next().map_or(0, |(k, _)| k as *const usize as usize);
                let bytes = old_open_ref.capacity() * std::mem::size_of::<(usize, Shared<Box<[Option<T>]>>)>();
                retire_published_generation(ptr, bytes, false);
            }
            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
            let old_dirs = self.dirs;
            let mut new_dirs: Vec<Option<&'static [Option<Shared<Box<[Option<T>]>>>]>> =
                Vec::with_capacity(max_dir);
            new_dirs.extend_from_slice(old_dirs);
            new_dirs.resize(max_dir, None);
            for (d, updates) in by_dir {
                let old_dir = new_dirs[d];
                let mut dir_slots: Vec<Option<Shared<Box<[Option<T>]>>>> = match old_dir {
                    Some(prev) => prev.to_vec(),
                    None => vec![None; 64],
                };
                for (slot, chunk) in updates {
                    if let Some(prev_ch) = dir_slots[slot].take() {
                        if let Some(prev_box) = prev_ch.frozen_ref() {
                            retire_published_slice(prev_box, false);
                        }
                    }
                    dir_slots[slot] = Some(chunk);
                }
                new_dirs[d] = Some(Box::leak(dir_slots.into_boxed_slice()));
                if let Some(prev) = old_dir {
                    retire_published_slice(prev, true);
                }
            }
            self.dirs = Box::leak(new_dirs.into_boxed_slice());
            if !old_dirs.is_empty() {
                retire_published_slice(old_dirs, true);
            }
        }
        self.epoch = cur;
    }

    fn insert(&mut self, i: usize, value: T) {
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        self.promote_epoch();
        let c = i >> Self::CHUNK_SHIFT;
        let off = i & Self::CHUNK_MASK;
        let frozen = self.frozen_chunk(c).cloned();
        let open = self.open.make_mut();
        let ch = open.entry(c).or_insert_with(|| match frozen {
            Some(prev) => prev,
            None => Shared::from(vec![None; Self::CHUNK_LEN].into_boxed_slice()),
        });
        ch.make_mut()[off] = Some(value);
        self.non_empty = true;
    }

    fn get_mut_or_seed(&mut self, i: usize, seed: impl FnOnce() -> Option<T>) -> Option<&mut T> {
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        self.promote_epoch();
        let c = i >> Self::CHUNK_SHIFT;
        let off = i & Self::CHUNK_MASK;
        let frozen = self.frozen_chunk(c).cloned();
        let open = self.open.make_mut();
        let ch = open.entry(c).or_insert_with(|| match frozen {
            Some(prev) => prev,
            None => Shared::from(vec![None; Self::CHUNK_LEN].into_boxed_slice()),
        });
        let slots = ch.make_mut();
        if slots[off].is_none() {
            slots[off] = Some(seed()?);
        }
        self.non_empty = true;
        slots[off].as_mut()
    }

    fn freeze_open_with(&mut self, mut f: impl FnMut(&mut T)) {
        if !self.open.is_frozen() {
            self.open.freeze_with(|open| {
                for ch in open.values_mut() {
                    if !ch.is_frozen() {
                        ch.freeze_with(|slots| {
                            for slot in slots.iter_mut() {
                                if let Some(v) = slot.as_mut() {
                                    f(v);
                                }
                            }
                        });
                    }
                }
            });
        }
    }

    fn layer_for_lane(&mut self) {
        if in_zygote_mode()
            && let Some(open) = self.open.unique_mut()
        {
            for ch in open.values_mut() {
                ch.freeze();
            }
        }
        self.open.freeze_in_lane();
    }
}

/// Persistent indexed vector backed by an optional frozen base slice, optional post-base zygote
/// append tail + chunked sparse overrides (mutated in-place in the current epoch and frozen in
/// forked lanes), and an `Option<im::HashMap>` lane overlay.
pub struct FrozenVec<T: Clone + 'static> {
    base: Option<&'static [T]>,
    zygote_tail: Option<AppendVec<T>>,
    zygote_ov: Option<SparseOv<T>>,
    /// Lane-private dense appends (`i >= inherited_len()`), avoiding `im::HashMap` HAMT + atomic `Arc` overhead.
    lane_tail: Option<AppendVec<T>>,
    /// Lane-private sparse overrides for inherited indices (`i < inherited_len()`), guarded by `ov_bloom`.
    overlay: Option<im::HashMap<usize, T, rustc_hash::FxBuildHasher>>,
    ov_bloom: u64,
    len: usize,
}

impl<T: Clone + 'static> Clone for FrozenVec<T> {
    #[inline]
    fn clone(&self) -> Self {
        Self {
            base: self.base,
            zygote_tail: self.zygote_tail.clone(),
            zygote_ov: self.zygote_ov.clone(),
            lane_tail: self.lane_tail.clone(),
            overlay: self.overlay.clone(),
            ov_bloom: self.ov_bloom,
            len: self.len,
        }
    }
}

impl<T: Clone + 'static> Default for FrozenVec<T> {
    #[inline]
    fn default() -> Self {
        Self { base: None, zygote_tail: None, zygote_ov: None, lane_tail: None, overlay: None, ov_bloom: 0, len: 0 }
    }
}

impl<T: Clone + 'static> FrozenVec<T> {
    #[inline]
    fn base_len(&self) -> usize { self.base.map_or(0, |b| b.len()) }
    #[inline]
    fn inherited_len(&self) -> usize {
        self.base_len() + self.zygote_tail.as_ref().map_or(0, AppendVec::len)
    }
    #[inline]
    fn ov_mut(&mut self) -> &mut im::HashMap<usize, T, rustc_hash::FxBuildHasher> {
        self.overlay.get_or_insert_with(|| im::HashMap::with_hasher(rustc_hash::FxBuildHasher))
    }
    #[inline]
    pub fn len(&self) -> usize { self.len }
    #[inline]
    pub fn is_empty(&self) -> bool { self.len == 0 }
    #[inline]
    pub fn front(&self) -> Option<&T> { if self.len == 0 { None } else { Some(&self[0]) } }
    #[inline]
    fn get_inherited(&self, i: usize) -> Option<&T> {
        let bl = self.base_len();
        if i >= bl {
            return self.zygote_tail.as_ref().and_then(|z| z.get(i - bl));
        }
        if let Some(ov) = &self.zygote_ov
            && let Some(v) = ov.get(i)
        {
            return Some(v);
        }
        self.base.and_then(|b| b.get(i))
    }
    #[inline(always)]
    pub fn get(&self, i: usize) -> Option<&T> {
        if i >= self.len { return None; }
        let il = self.inherited_len();
        if i >= il {
            return self.lane_tail.as_ref().and_then(|t| t.get(i - il));
        }
        if self.ov_bloom != 0 {
            let mask = bloom_mask_usize(i);
            if (self.ov_bloom & mask) == mask
                && let Some(ov) = &self.overlay
                && let Some(v) = ov.get(&i)
            {
                return Some(v);
            }
        }
        self.get_inherited(i)
    }
    fn absorb_overlay_for_zygote(&mut self) {
        self.ov_bloom = 0;
        let bl = self.base_len();
        let tail_end = bl + self.zygote_tail.as_ref().map_or(0, AppendVec::len);
        if let Some(lt) = self.lane_tail.take() {
            if !lt.is_empty() {
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                let tail = self.zygote_tail.get_or_insert_with(AppendVec::default);
                for idx in 0..lt.len() {
                    tail.push(lt.get(idx).expect("lane tail entry").clone());
                }
            }
            std::mem::forget(lt);
        }
        if let Some(ov) = self.overlay.take() {
            if !ov.is_empty() {
                let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
                for (&i, v) in ov.iter() {
                    if i < bl {
                        self.zygote_ov.get_or_insert_with(SparseOv::default).insert(i, v.clone());
                    } else if i < tail_end {
                        if let Some(t) = self.zygote_tail.as_mut() {
                            t[i - bl] = v.clone();
                        }
                    }
                }
            }
            std::mem::forget(ov);
        }
    }
    #[inline]
    pub fn push_back(&mut self, value: T) {
        let i = self.len;
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            let bl = self.base_len();
            let tail = self.zygote_tail.get_or_insert_with(AppendVec::default);
            debug_assert_eq!(bl + tail.len(), i);
            tail.push(value);
            self.len = i + 1;
            return;
        }
        self.lane_tail.get_or_insert_with(AppendVec::default).push(value);
        self.len = i + 1;
    }
    #[inline]
    pub fn push_back_nested(&mut self, value: T) {
        let i = self.len;
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            let bl = self.base_len();
            let tail = self.zygote_tail.get_or_insert_with(AppendVec::default);
            debug_assert_eq!(bl + tail.len(), i);
            tail.push_nested(value);
            self.len = i + 1;
            return;
        }
        self.lane_tail.get_or_insert_with(AppendVec::default).push(value);
        self.len = i + 1;
    }
    /// Freeze only open-epoch entries in `zygote_tail` and `zygote_ov` so subsequent epochs copy
    /// frozen handles instead of deep-cloning nested `Shared::Zygote` elements.
    pub fn freeze_open_with(&mut self, mut f: impl FnMut(&mut T)) {
        if let Some(tail) = &mut self.zygote_tail {
            tail.freeze_open_with(&mut f);
        }
        if let Some(ov) = &mut self.zygote_ov {
            ov.freeze_open_with(&mut f);
        }
    }
    #[inline]
    pub fn get_mut(&mut self, i: usize) -> Option<&mut T> {
        if i >= self.len { return None; }
        if in_zygote_mode() {
            let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
            self.absorb_overlay_for_zygote();
            let bl = self.base_len();
            if i >= bl {
                return self.zygote_tail.as_mut().and_then(|z| z.get_mut(i - bl));
            }
            let base = self.base;
            let zov = self.zygote_ov.get_or_insert_with(SparseOv::default);
            return zov.get_mut_or_seed(i, || base.and_then(|b| b.get(i)).cloned());
        }
        let il = self.inherited_len();
        if i >= il {
            return self.lane_tail.as_mut().and_then(|t| t.get_mut(i - il));
        }
        let seeded = if self.overlay.as_ref().is_some_and(|ov| ov.contains_key(&i)) {
            None
        } else {
            Some(self.get_inherited(i)?.clone())
        };
        self.ov_bloom |= bloom_mask_usize(i);
        let ov = self.ov_mut();
        if let Some(v) = seeded {
            ov.insert(i, v);
        }
        ov.get_mut(&i)
    }
    pub fn iter(&self) -> impl Iterator<Item = &T> {
        (0..self.len).map(move |i| &self[i])
    }
    pub fn layer_for_lane(&mut self) {
        if let Some(z) = &mut self.zygote_tail {
            z.layer_for_lane();
        }
        if let Some(z) = &mut self.zygote_ov {
            z.layer_for_lane();
        }
        if let Some(t) = &mut self.lane_tail {
            t.layer_for_lane();
        }
    }
    pub fn freeze(&mut self) {
        self.freeze_values(|_| {});
    }

    pub fn freeze_values(&mut self, mut f: impl FnMut(&mut T)) {
        let has_tail = self.zygote_tail.as_ref().is_some_and(|z| !z.is_empty());
        let has_zov = self.zygote_ov.as_ref().is_some_and(|z| !z.is_empty());
        let has_lt = self.lane_tail.as_ref().is_some_and(|t| !t.is_empty());
        let has_ov = self.overlay.as_ref().is_some_and(|ov| !ov.is_empty());
        if !has_tail && !has_zov && !has_lt && !has_ov {
            self.zygote_tail = None;
            self.zygote_ov = None;
            self.lane_tail = None;
            self.overlay = None;
            self.ov_bloom = 0;
            return;
        }
        let mut flat = Vec::with_capacity(self.len);
        for i in 0..self.len {
            let mut v = self[i].clone();
            f(&mut v);
            flat.push(v);
        }
        self.base = if flat.is_empty() { None } else { Some(Box::leak(flat.into_boxed_slice())) };
        self.zygote_tail = None;
        self.zygote_ov = None;
        self.lane_tail = None;
        self.overlay = None;
        self.ov_bloom = 0;
    }
}

impl<T: Clone + 'static> std::ops::Index<usize> for FrozenVec<T> {
    type Output = T;
    #[inline]
    fn index(&self, i: usize) -> &T {
        assert!(i < self.len, "FrozenVec index out of bounds: {i} >= {}", self.len);
        self.get(i).expect("FrozenVec entry")
    }
}

impl<T: Clone + 'static> std::ops::IndexMut<usize> for FrozenVec<T> {
    #[inline]
    fn index_mut(&mut self, i: usize) -> &mut T {
        self.get_mut(i).expect("FrozenVec index out of bounds")
    }
}

impl<T: Clone + 'static> FromIterator<T> for FrozenVec<T> {
    fn from_iter<I: IntoIterator<Item = T>>(iter: I) -> Self {
        let mut v = Self::default();
        for x in iter { v.push_back(x); }
        v
    }
}

impl<T: Clone + serde::Serialize + 'static> serde::Serialize for FrozenVec<T> {
    fn serialize<Ser: serde::Serializer>(&self, serializer: Ser) -> Result<Ser::Ok, Ser::Error> {
        use serde::ser::SerializeSeq;
        let mut seq = serializer.serialize_seq(Some(self.len))?;
        for x in self.iter() { seq.serialize_element(x)?; }
        seq.end()
    }
}

impl<'de, T: Clone + serde::Deserialize<'de> + 'static> serde::Deserialize<'de> for FrozenVec<T> {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        let vec = <Vec<T> as serde::Deserialize>::deserialize(deserializer)?;
        Ok(vec.into_iter().collect())
    }
}

/// Read-only or interior-mutable shared handle (`Rc<T>` / `&'static T`) that does not require `T: Clone`.
#[derive(Debug)]
pub enum FrozenRc<T: 'static> {
    Live(Rc<T>),
    Frozen(&'static T),
    #[doc(hidden)]
    Moved,
}

impl<T: 'static> Clone for FrozenRc<T> {
    #[inline(always)]
    fn clone(&self) -> Self {
        match self {
            Self::Live(rc) => Self::Live(rc.clone()),
            Self::Frozen(r) => Self::Frozen(*r),
            Self::Moved => unreachable!("FrozenRc::Moved"),
        }
    }
}

impl<T: Default + 'static> Default for FrozenRc<T> {
    fn default() -> Self { Self::Live(Rc::new(T::default())) }
}

impl<T: 'static> From<T> for FrozenRc<T> {
    fn from(value: T) -> Self { Self::Live(Rc::new(value)) }
}

impl<T: 'static> Deref for FrozenRc<T> {
    type Target = T;
    #[inline(always)]
    fn deref(&self) -> &T {
        match self {
            Self::Live(rc) => rc,
            Self::Frozen(r) => r,
            Self::Moved => unreachable!("FrozenRc::Moved"),
        }
    }
}

impl<T: 'static> FrozenRc<T> {
    pub fn freeze(&mut self) {
        if let Self::Live(rc) = self {
            let leaked: &'static Rc<T> = Box::leak(Box::new(rc.clone()));
            *self = Self::Frozen(&**leaked);
        }
    }
    pub fn freeze_in_lane(&mut self) {
        if matches!(self, Self::Live(_)) {
            let Self::Live(rc) = std::mem::replace(self, Self::Moved) else { unreachable!() };
            let leaked: &'static Rc<T> = Box::leak(Box::new(rc));
            *self = Self::Frozen(&**leaked);
        }
    }
}

// Views of sealed values (M2a): a module thread's own value over the publisher's as sealed at a generation, made on the
// module's thread. The sealed value is borrowed and never written: frozen at the seal, or a zygote box the publisher
// copies on its next epoch. Live or lane-local state in a sealed value (`Shared::Live`, a lane's `changes` or
// `overlay`) is no state a module may read: a view of it panics.

impl<T: 'static> Shared<T> {
    pub fn view(sealed: &'static Self) -> Self {
        match sealed {
            Self::Frozen(r) => Self::Frozen(r),
            Self::Zygote(b, _) => Self::Frozen(&**b),
            Self::Live(_) => panic!("a live {} at the seal", std::any::type_name::<T>()),
            Self::Moved => unreachable!("Shared::Moved"),
        }
    }
}

impl SharedStr {
    pub fn view(sealed: &'static Self) -> Self {
        match sealed {
            Self::Frozen(s) => Self::Frozen(s),
            Self::Live(_) => panic!("a live string at the seal"),
        }
    }
}

impl<T: 'static> FrozenRc<T> {
    pub fn view(sealed: &'static Self) -> Self {
        match sealed {
            Self::Frozen(r) => Self::Frozen(r),
            Self::Live(_) => panic!("a live {} at the seal", std::any::type_name::<T>()),
            Self::Moved => unreachable!("FrozenRc::Moved"),
        }
    }
}

impl<U: Clone + 'static> ChunkDir<U> {
    fn view(sealed: &'static Self) -> Self {
        Self {
            blocks: sealed.blocks.as_ref().map(Shared::view),
            tail: sealed.tail.as_ref().map(Shared::view),
            blocks_aliased: std::cell::Cell::new(true),
            tail_aliased: std::cell::Cell::new(true),
            tail_in_eph: false,
        }
    }
}

impl<T: Clone + 'static> AppendVec<T> {
    pub fn view(sealed: &'static Self) -> Self {
        Self {
            base: Shared::view(&sealed.base),
            chunks: ChunkDir::view(&sealed.chunks),
            tail: sealed.tail.as_ref().map(Shared::view),
            len: sealed.len,
            tail_aliased: std::cell::Cell::new(true),
            tail_in_eph: false,
        }
    }
}

impl<K: Eq + std::hash::Hash + Clone + 'static, V: 'static> LaneMap<K, V> {
    /// The sealed map's tiers, borrowing `base` and open `own` without cloning.
    pub fn view(sealed: &'static Self) -> Self {
        assert!(sealed.zygote.is_empty() && sealed.sealed_base.is_none() && sealed.sealed_zygote.is_none(), "a module's map over another's");
        Self {
            base: Default::default(),
            sealed_base: (!sealed.base.is_empty()).then_some(&sealed.base),
            pub_tiers: sealed.pub_tiers,
            zygote: Default::default(),
            sealed_zygote: (!sealed.own.is_empty()).then_some(&sealed.own),
            own: Default::default(),
            own_epoch: 0,
            shadowed: sealed.shadowed,
        }
    }
}

impl<K: Clone + Eq + std::hash::Hash + 'static, V: Clone + 'static> LayeredMap<K, V> {
    pub fn view(sealed: &'static Self) -> Self {
        assert!(sealed.changes.as_ref().is_none_or(im::HashMap::is_empty), "a lane's changes at the seal");
        Self {
            base: Shared::view(&sealed.base),
            pub_tiers: sealed.pub_tiers,
            zygote: sealed.zygote.as_ref().map(Shared::view),
            changes: None,
            bloom: 0,
            len: sealed.len,
            frozen: true,
            shadowed: sealed.shadowed,
            reclaimable: sealed.reclaimable,
        }
    }
}

impl<K: Clone + Eq + std::hash::Hash + 'static> LayeredSet<K> {
    pub fn view(sealed: &'static Self) -> Self { Self(LayeredMap::view(&sealed.0)) }
}

impl NameBits {
    fn view(sealed: &'static Self) -> Self {
        Self {
            root: sealed.root.as_ref().map(Shared::view),
            overflow: sealed.overflow.as_ref().map(Shared::view),
        }
    }
}

impl<V: Clone + 'static> NameBitMap<V> {
    pub fn view(sealed: &'static Self) -> Self { Self { map: LayeredMap::view(&sealed.map), bits: NameBits::view(&sealed.bits) } }
}

impl NameBitSet {
    pub fn view(sealed: &'static Self) -> Self { Self { set: LayeredSet::view(&sealed.set), bits: NameBits::view(&sealed.bits) } }
}

impl<K: 'static, V: 'static, S: 'static> FrozenMap<K, V, S> {
    pub fn view(sealed: &'static Self) -> Self {
        assert!(sealed.overlay.as_ref().is_none_or(|o| o.is_empty()), "a lane's overlay at the seal");
        Self {
            base: sealed.base,
            pub_tiers: sealed.pub_tiers,
            zygote: sealed.zygote.as_ref().map(Shared::view),
            overlay: None,
            ov_bloom: 0,
            shadowed: sealed.shadowed,
            reclaimable: sealed.reclaimable,
        }
    }
}

impl<K: 'static, S: 'static> FrozenSet<K, S> {
    pub fn view(sealed: &'static Self) -> Self {
        assert!(sealed.overlay.as_ref().is_none_or(|o| o.is_empty()), "a lane's overlay at the seal");
        Self {
            base: sealed.base,
            pub_tiers: sealed.pub_tiers,
            zygote: sealed.zygote.as_ref().map(Shared::view),
            overlay: None,
            len: sealed.len,
            ov_bloom: 0,
            shadowed: sealed.shadowed,
            reclaimable: sealed.reclaimable,
        }
    }
}

impl<T: Clone + 'static> SparseOv<T> {
    fn view(sealed: &'static Self) -> Self {
        Self { dirs: sealed.dirs, open: Shared::view(&sealed.open), epoch: 0, non_empty: sealed.non_empty }
    }
}

impl<T: Clone + 'static> FrozenVec<T> {
    pub fn view(sealed: &'static Self) -> Self {
        assert!(sealed.overlay.as_ref().is_none_or(|o| o.is_empty()), "a lane's overlay at the seal");
        assert!(sealed.lane_tail.is_none(), "a lane's tail at the seal");
        Self {
            base: sealed.base,
            zygote_tail: sealed.zygote_tail.as_ref().map(AppendVec::view),
            zygote_ov: sealed.zygote_ov.as_ref().map(SparseOv::view),
            lane_tail: None,
            overlay: None,
            ov_bloom: 0,
            len: sealed.len,
        }
    }
}

#[cfg(test)]
mod size_and_bits_tests {
    use super::*;
    use crate::name::Name;

    #[test]
    fn shared_handle_is_16_bytes() {
        assert_eq!(std::mem::size_of::<Shared<usize>>(), 16);
        assert_eq!(std::mem::size_of::<Option<Shared<usize>>>(), 16);
    }

    #[test]
    fn name_bitmap_two_level_bits_isolate_clones_and_freeze() {
        let mut base = rustc_hash::FxHashMap::default();
        base.insert(Name(0), 10u32);
        base.insert(Name(100_000), 20u32);
        let mut map = NameBitMap::from(base);
        map.freeze_for_fork();
        let mut lane = map.clone();
        lane.freeze_for_lane();
        lane.insert(Name(1), 11);
        lane.insert(Name(2), 12);
        lane.insert(Name(500_000), 50);
        assert_eq!(lane.get(&Name(0)), Some(&10));
        assert_eq!(lane.get(&Name(1)), Some(&11));
        assert_eq!(lane.get(&Name(2)), Some(&12));
        assert_eq!(lane.get(&Name(100_000)), Some(&20));
        assert_eq!(lane.get(&Name(500_000)), Some(&50));
        assert_eq!(lane.get(&Name(3)), None);
        assert_eq!(map.get(&Name(1)), None);
        assert_eq!(map.get(&Name(500_000)), None);
    }

    #[test]
    fn four_tier_map_and_set_shadowing_and_iter() {
        let mut lm: LayeredMap<u32, u32> = LayeredMap::default();
        let mut fm: FrozenMap<u32, u32> = FrozenMap::default();
        let mut fs: FrozenSet<u32> = FrozenSet::default();
        for i in 0..10u32 {
            lm.insert(i, i * 10);
            fm.insert(i, i * 10);
            fs.insert(i);
        }
        lm.freeze_for_fork();
        fm.freeze();
        fs.freeze();
        let mut t0 = rustc_hash::FxHashMap::default();
        t0.insert(5, Some(500));
        t0.insert(6, None);
        t0.insert(100, Some(1000));
        let mut t1 = rustc_hash::FxHashMap::default();
        t1.insert(5, Some(50));
        t1.insert(101, Some(1010));
        promote_std_map_tier(&mut lm.pub_tiers, Box::leak(Box::new(t1)), false);
        promote_std_map_tier(&mut lm.pub_tiers, Box::leak(Box::new(t0)), false);
        lm.shadowed = true;
        assert_eq!(lm.get(&5), Some(&500));
        assert_eq!(lm.get(&6), None);
        assert_eq!(lm.get(&100), Some(&1000));
        assert_eq!(lm.get(&101), Some(&1010));
        assert_eq!(lm.get(&0), Some(&0));
        let mut f0 = std::collections::HashMap::with_hasher(rustc_hash::FxBuildHasher);
        f0.insert(5, Some(500));
        f0.insert(6, None);
        promote_std_map_tier(&mut fm.pub_tiers, Box::leak(Box::new(f0)), false);
        fm.shadowed = true;
        assert_eq!(fm.get(&5), Some(&500));
        assert_eq!(fm.get(&6), None);
        assert_eq!(fm.len(), 9);
        let mut s0 = std::collections::HashMap::with_hasher(rustc_hash::FxBuildHasher);
        s0.insert(6, false);
        s0.insert(99, true);
        promote_std_map_tier(&mut fs.pub_tiers, Box::leak(Box::new(s0)), false);
        fs.shadowed = true;
        assert!(!fs.contains(&6));
        assert!(fs.contains(&99));
        assert!(fs.contains(&0));
    }
}

/// A publisher table module threads borrow: the publisher's own while it writes it (`Owned`), frozen at each seal for the
/// modules dispatched from then on (`Frozen`), and a module's borrow of the frozen one (`View`). The publisher's first
/// write after a seal copies the frozen table and retires it, so that it is freed once no module dispatched before can
/// read it ([`leap_sys::generation::reclaim_retired`]); its writes go to the process heap, which frees what it retires.
pub enum SealedTable<T: 'static> {
    Owned(T),
    Frozen(leap_sys::generation::Frozen<T>),
    View(&'static T),
}

impl<T: Default + 'static> Default for SealedTable<T> {
    fn default() -> Self {
        Self::Owned(T::default())
    }
}

impl<T: 'static> std::ops::Deref for SealedTable<T> {
    type Target = T;
    fn deref(&self) -> &T {
        match self {
            Self::Owned(t) => t,
            Self::Frozen(f) => f.get(),
            Self::View(t) => t,
        }
    }
}

impl<T: Clone + 'static> SealedTable<T> {
    /// At a seal, on the publisher: what it wrote since becomes the frozen table module views borrow.
    pub fn freeze(&mut self) where T: Default {
        if let Self::Owned(t) = self {
            let t = std::mem::take(t);
            *self = Self::Frozen(leap_sys::generation::freeze(t));
        }
    }

    /// A module's view of the table as frozen at the seal.
    pub fn view(&self) -> Self {
        match self {
            Self::Frozen(f) => Self::View(f.get()),
            Self::Owned(_) | Self::View(_) => panic!("a table a module's view borrows not frozen at the seal"),
        }
    }

    /// The publisher's own table to write, in the process heap: a frozen one is copied and retired first.
    pub fn write<R>(&mut self, f: impl FnOnce(&mut T) -> R) -> R {
        let _host = leap_sys::allocator::enter_process_heap();
        f(self.to_mut())
    }

    /// The publisher's own table: a frozen one is copied and retired first. A module's view does not write it.
    pub fn to_mut(&mut self) -> &mut T {
        match self {
            Self::View(_) => panic!("a module's view writes the publisher's table"),
            Self::Frozen(f) => {
                let frozen: &'static T = f.get();
                let copy = {
                    let _host = leap_sys::allocator::enter_process_heap();
                    frozen.clone()
                };
                if let Self::Frozen(f) = std::mem::replace(self, Self::Owned(copy)) {
                    leap_sys::generation::retire(f);
                }
            }
            Self::Owned(_) => {}
        }
        match self {
            Self::Owned(t) => t,
            Self::Frozen(_) | Self::View(_) => unreachable!(),
        }
    }

    /// Replace the table: a frozen one is retired.
    pub fn set(&mut self, value: T) {
        if let Self::Frozen(f) = std::mem::replace(self, Self::Owned(value)) {
            leap_sys::generation::retire(f);
        }
    }
}
