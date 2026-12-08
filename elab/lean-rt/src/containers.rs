//! The runtime's built-in containers behind safe typed methods: arrays grown and updated in place when unshared,
//! strings, scalar arrays (`ByteArray`, `FloatArray`), boxed floats, and the linearity marks of `markLinear`. Their
//! layouts (`obj.rs`) are written here only; the primitives (`prims/`) build and update them through these methods.
//!
//! The invariants every method keeps: an `Obj<C>` owns one reference to a value of `C`'s representation; a value is
//! written in place only when that reference is its only one ([`is_exclusive`]), else it is copied first; a string
//! holds valid UTF-8, its byte size, its character count and a terminating zero.
use crate::obj::*;
use crate::view::{Array, Str};
use std::marker::PhantomData;
use std::ptr;

/// Under `rc-check`, that `r` is a heap object of runtime kind `kind`, which a typed handle claims.
#[inline(always)]
fn checked(r: Ref<'_>, kind: u8) {
    #[cfg(feature = "rc-check")]
    assert!(!r.is_scalar() && r.tag() == kind, "a container view of another value");
    let _ = (r, kind);
}

// Linearity marks.

/// A type the runtime represents as an array, a scalar array or a string: the values `markLinear` marks.
pub trait Container: Sized {
    /// The runtime kind (header tag) of its values.
    const KIND: u8;
    /// The value (consumed), exclusive: itself when it is, else a copy.
    fn unshared(value: Obj<Self>) -> Obj<Self>;
}

impl<'a, C: Container> Ref<'a, C> {
    /// Whether `markLinear` marked the value (or the value it was copied from).
    #[inline(always)]
    pub fn is_marked_linear(self) -> bool {
        checked(self.erase(), C::KIND);
        // SAFETY: the value is a heap object of `C`'s kind, whose `other` header byte holds the mark.
        unsafe { is_marked_linear(std::ptr::with_exposed_provenance_mut(self.addr())) }
    }
}

impl<C: Container> Obj<C> {
    /// `markLinear`: the value, exclusive, marked linear.
    pub fn mark_linear(self) -> Self {
        let r = C::unshared(self);
        // SAFETY: `r` is exclusive and of `C`'s kind, whose `other` header byte holds the mark.
        unsafe { set_linear_mark(std::ptr::with_exposed_provenance_mut(r.borrow().addr())) };
        r
    }
    /// `propagateMark`: the value, marked linear when `src` is.
    pub fn propagate_mark<D: Container>(self, src: Ref<'_, D>) -> Self {
        if src.is_marked_linear() { self.mark_linear() } else { self }
    }
}

// Arrays.

impl<T> Container for Array<T> {
    const KIND: u8 = ARRAY;
    fn unshared(a: Obj<Self>) -> Obj<Self> {
        a.reserve(0)
    }
}

impl<T> Obj<Array<T>> {
    /// The array, exclusive, with room for `extra` more elements. A shared array is copied, which `markLinear`'s
    /// check reports.
    #[inline]
    pub fn reserve(self, extra: usize) -> Self {
        checked(self.borrow().erase(), ARRAY);
        let a = self.into_raw();
        // SAFETY: `a` is an owned array. An exclusive one is moved into a larger cell when needed (its elements'
        // references move with them, and the old cell is freed empty); a shared one is copied and released.
        unsafe {
            let n = array_size(a);
            let r = if is_exclusive(a) {
                if extra == 0 || array_cap(a) >= n + extra {
                    a
                } else {
                    let r = alloc_array(n, (n + extra).max(2 * n + 1));
                    carry_linear_mark(a, r);
                    ptr::copy_nonoverlapping(array_data(a), array_data(r), n);
                    set_array_size(a, 0);
                    free_cell(a);
                    r
                }
            } else {
                check_linear(a, "array marked by `Array.markLinear`");
                let r = copy_array(a, if extra == 0 { n } else { (n + extra).max(2 * n + 1) });
                drop(Obj::from_word(a as u64));
                r
            };
            Obj::from_word(r as u64).cast()
        }
    }
    /// The elements of the array, made exclusive, to update in place.
    #[inline]
    pub fn make_mut(&mut self) -> &mut [Obj<T>] {
        // SAFETY: the boxed zero holds the place, unread, while the array is made exclusive (which cannot unwind).
        let a = std::mem::replace(self, unsafe { Obj::scalar(0).cast() }).reserve(0);
        *self = a;
        let o: O = std::ptr::with_exposed_provenance_mut(self.borrow().addr());
        // SAFETY: the array is exclusive and owned by `self`, and `Obj<T>` is `#[repr(transparent)]` over `O`.
        unsafe { std::slice::from_raw_parts_mut(array_data(o) as *mut Obj<T>, array_size(o)) }
    }
    /// `Array.push`: `v` appended, in place when exclusive.
    pub fn push(self, v: Obj<T>) -> Self {
        let mut a = self.reserve(1);
        let r: O = std::ptr::with_exposed_provenance_mut(a.borrow().addr());
        // SAFETY: `r` is exclusive with room for one more element, which takes over `v`'s reference.
        unsafe {
            let n = array_size(r);
            *array_data(r).add(n) = v.into_raw();
            set_array_size(r, n + 1);
        }
        let _ = &mut a;
        a
    }
    /// `Array.insertIdx`: `v` inserted at `i`, moving the suffix right.
    pub fn insert(self, i: usize, v: Obj<T>) -> Self {
        let n = self.borrow().len();
        assert!(i <= n, "an insertion index of the array");
        let mut a = self.push(v);
        a.make_mut()[i..=n].rotate_right(1);
        a
    }
    /// Rotate element `j` down into position `i` (`i < j < len`), in place when exclusive.
    pub fn rotate_insert(mut self, i: usize, j: usize) -> Self {
        if i < j {
            self.make_mut()[i..=j].rotate_right(1);
        }
        self
    }
    /// `Array.pop`: remove and return the last element, if any.
    pub fn pop_value(self) -> (Self, Option<Obj<T>>) {
        if self.borrow().is_empty() {
            return (self, None);
        }
        let mut a = self.reserve(0);
        let r: O = std::ptr::with_exposed_provenance_mut(a.borrow().addr());
        // SAFETY: `r` is exclusive and non-empty; its last element's ownership moves out as size shrinks.
        let value = unsafe {
            let n = array_size(r) - 1;
            let v = *array_data(r).add(n);
            set_array_size(r, n);
            Obj::from_word(v as u64).cast()
        };
        let _ = &mut a;
        (a, Some(value))
    }
    /// `Array.eraseIdx`: element `i` removed, moving the suffix left, and given back.
    pub fn remove(mut self, i: usize) -> (Self, Obj<T>) {
        let n = self.borrow().len();
        assert!(i < n, "an element of the array");
        self.make_mut()[i..n].rotate_left(1);
        let (a, v) = self.pop_value();
        (a, v.expect("non-empty array"))
    }
    /// `Array.set!` without its panic: element `i` replaced by `v` when the array has one, else the array as it is.
    pub fn set(mut self, i: usize, v: Obj<T>) -> Self {
        if i < self.borrow().len() {
            self.make_mut()[i] = v;
        }
        self
    }
    /// `Array.pop`: the last element removed, or the empty array as it is.
    pub fn pop(self) -> Self {
        self.pop_value().0
    }
    /// `Array.swap`: elements `i` and `j` exchanged, or the array as it is when it lacks either.
    pub fn swap(mut self, i: usize, j: usize) -> Self {
        let n = self.borrow().len();
        if i < n && j < n {
            self.make_mut().swap(i, j);
        }
        self
    }
    /// An empty array with room for `capacity` elements.
    pub fn empty_with_capacity(capacity: usize) -> Self {
        // SAFETY: a fresh array of no elements is an `Array T`.
        unsafe { Obj::from_word(alloc_array(0, capacity) as u64).cast() }
    }
    /// `Array.replicate n v`.
    pub fn replicate(n: usize, v: Obj<T>) -> Self {
        Self::array_of(std::iter::repeat_n(v, n))
    }
    /// The elements of `values` appended, reserving room for all of them first.
    pub fn extend_from(self, values: Ref<'_, Array<T>>) -> Self {
        let n = values.len();
        if n == 0 {
            return self;
        }
        let mut a = self.reserve(n);
        let r: O = std::ptr::with_exposed_provenance_mut(a.borrow().addr());
        // SAFETY: `r` is exclusive with room for `n` more elements, and `values` is borrowed (so distinct from `r`).
        unsafe {
            let offset = array_size(r);
            let target = array_data(r).add(offset) as *mut std::mem::MaybeUninit<Obj<T>>;
            for (i, v) in values.iter().enumerate() {
                (*target.add(i)).write(v.to_owned());
            }
            set_array_size(r, offset + n);
        }
        let _ = &mut a;
        a
    }
    /// An array of `items`, which it takes over.
    pub fn array_of(items: impl ExactSizeIterator<Item = Obj<T>>) -> Self {
        // SAFETY: an array of `T`s.
        unsafe { Obj::array(items.map(Obj::erase)).cast() }
    }
}

// Strings.

impl Container for Str {
    const KIND: u8 = STRING;
    fn unshared(s: Obj<Self>) -> Obj<Self> {
        if s.is_exclusive() {
            return s;
        }
        let s = s.into_raw();
        // SAFETY: `s` is an owned shared string, copied at its capacity; the copy takes over.
        unsafe {
            check_linear(s, "string marked by `String.markLinear`");
            Obj::from_word(copy_string(s, str_cap(s)) as u64).cast()
        }
    }
}

/// A copy of the string `s` (consumed) with capacity `capacity`, carrying its linearity mark.
///
/// # Safety
/// `s` is a string the caller owns one reference to, and `capacity` exceeds its byte size.
unsafe fn copy_string(s: O, capacity: usize) -> O {
    // SAFETY: the caller's string is read whole and its reference released after the copy is made.
    unsafe {
        let r = alloc_string_cap(str_bytes(s), capacity, str_len(s));
        carry_linear_mark(s, r);
        drop(Obj::from_word(s as u64));
        r
    }
}

/// `t`'s bytes, `n` characters of valid UTF-8, appended to the string `s` (consumed), with room for at least `reserve`
/// more bytes.
///
/// # Safety
/// `s` is a string the caller owns one reference to; `t` lies outside `s`, holds valid UTF-8 and `n` characters, and
/// `reserve` is at least its length.
pub unsafe fn append_bytes(s: O, t: &[u8], n: usize, reserve: usize) -> O {
    #[cfg(feature = "rc-check")]
    checked(unsafe { Ref::from_word(s as u64) }, STRING);
    // SAFETY: `r` is exclusive with room for `reserve` more bytes after its contents: `t` overwrites the terminator,
    // a new one follows, and the size and character count grow by `t`'s.
    unsafe {
        let required = str_size(s) + reserve;
        let r = if is_exclusive(s) {
            let capacity = str_cap(s);
            if capacity >= required { s } else { copy_string(s, capacity + required) }
        } else {
            // A copy of a shared string sizes its storage from its contents.
            check_linear(s, "string marked by `String.markLinear`");
            copy_string(s, 2 * required)
        };
        let p = r as *mut u8;
        let size = str_size(r);
        ptr::copy_nonoverlapping(t.as_ptr(), p.add(32 + size - 1), t.len());
        *p.add(32 + size - 1 + t.len()) = 0;
        *(p.add(8) as *mut usize) = size + t.len();
        *(p.add(24) as *mut usize) = str_len(r) + n;
        r
    }
}

impl<'a> Ref<'a, Str> {
    /// The number of characters (`String.length`), which the string records.
    #[inline(always)]
    pub fn char_count(self) -> usize {
        checked(self.erase(), STRING);
        // SAFETY: a string records its character count in its header.
        unsafe { str_len(std::ptr::with_exposed_provenance_mut(self.addr())) }
    }
}

impl Obj<Str> {
    /// `t` (`n` characters) appended with room for `reserve` more bytes, in place when exclusive.
    fn append(self, t: &str, n: usize, reserve: usize) -> Self {
        // SAFETY: an owned string, and `t` is valid UTF-8 of `n` characters that the caller's borrow keeps outside the
        // owned string (a borrowed argument the IR also passes owned has a second reference, so it is copied first).
        unsafe { Obj::from_word(append_bytes(self.into_raw(), t.as_bytes(), n, reserve) as u64).cast() }
    }
    /// `String.append`: `t` appended.
    pub fn push_str(self, t: Ref<'_, Str>) -> Self {
        if t.same(self.borrow()) {
            let copy = t.as_str().to_owned();
            return self.append(&copy, t.char_count(), copy.len());
        }
        self.append(t.as_str(), t.char_count(), t.bytes().len())
    }
    /// `String.push`: `c` appended, with room for a character more.
    pub fn push_char(self, c: char) -> Self {
        let mut buf = [0u8; 4];
        self.append(c.encode_utf8(&mut buf), 1, 5)
    }
    /// `n` copies of `c` appended.
    pub fn push_chars(self, c: char, n: usize) -> Self {
        let t: String = std::iter::repeat_n(c, n).collect();
        self.append(&t, n, t.len())
    }
    /// The string (consumed) with contents `t`: a fresh string carrying its linearity mark. A shared marked string is
    /// reported, as a copy of it is.
    pub fn rebuilt(self, t: &str) -> Self {
        let r = Obj::<Str>::string_of(t);
        let s: O = std::ptr::with_exposed_provenance_mut(self.borrow().addr());
        let dst: O = std::ptr::with_exposed_provenance_mut(r.borrow().addr());
        // SAFETY: `s` is an owned string; `r` is fresh, and takes its mark before `self` drops.
        unsafe {
            if !self.is_exclusive() {
                check_linear(s, "string marked by `String.markLinear`");
            }
            carry_linear_mark(s, dst);
        }
        drop(self);
        r
    }
}

// Scalar arrays.

/// An element type of a scalar array: a plain value whose bytes are stored unboxed.
pub trait Elem: Copy + sealed::Sealed {}
impl Elem for u8 {}
impl Elem for f64 {}

mod sealed {
    pub trait Sealed {}
    impl Sealed for u8 {}
    impl Sealed for f64 {}
}

/// An array of unboxed `E`s: `ByteArray` (`u8`) and `FloatArray` (`f64`).
pub struct ScalarArray<E>(PhantomData<fn() -> E>);
pub type ByteArray = ScalarArray<u8>;
pub type FloatArray = ScalarArray<f64>;

impl<E: Elem> Container for ScalarArray<E> {
    const KIND: u8 = SCALAR_ARRAY;
    fn unshared(a: Obj<Self>) -> Obj<Self> {
        a.reserve(0)
    }
}

/// Under `rc-check`, that `r` is a scalar array of `E`s.
#[inline(always)]
fn checked_elems<E>(r: Ref<'_>) {
    #[cfg(feature = "rc-check")]
    assert!(r.is_scalar_array_of(size_of::<E>()), "a scalar array of another element size");
    let _ = r;
}

/// A copy of the scalar array `o` (consumed) with capacity `cap`, carrying its linearity mark.
///
/// # Safety
/// `o` is a scalar array the caller owns one reference to.
unsafe fn sarray_copy(o: O, cap: usize) -> O {
    // SAFETY: the caller's array is read whole into a fresh one of the same element size, and its reference released.
    unsafe {
        if !is_exclusive(o) {
            check_linear(o, "scalar array marked by `markLinear`");
        }
        let (n, elem) = (array_size(o), sarray_elem(o));
        let r = alloc_sarray(elem, n, cap.max(n));
        carry_linear_mark(o, r);
        ptr::copy_nonoverlapping(sarray_data(o), sarray_data(r), elem * n);
        drop(Obj::from_word(o as u64));
        r
    }
}

impl<E: Elem> crate::verified::Shape for ScalarArray<E> {
    fn shape(o: O, _: &mut crate::verified::Shapes) -> Result<(), String> {
        // SAFETY: a heap object's header gives its kind, and a scalar array's its element size.
        if !is_scalar(o) && unsafe { tag(o) == SCALAR_ARRAY && sarray_elem(o) == size_of::<E>() } {
            Ok(())
        } else {
            Err(format!("a scalar array of {}-byte elements", size_of::<E>()))
        }
    }
}

impl<'a, E: Elem> Ref<'a, ScalarArray<E>> {
    /// The elements, borrowed as long as the array is.
    #[inline(always)]
    pub fn as_slice(self) -> &'a [E] {
        checked_elems::<E>(self.erase());
        let o: O = std::ptr::with_exposed_provenance_mut(self.addr());
        // SAFETY: a scalar array of `E`s holds its size in `E`s at its 8-aligned data, which lives while it is
        // borrowed and changes only through an exclusive owner.
        unsafe { std::slice::from_raw_parts(sarray_data(o) as *const E, array_size(o)) }
    }
    #[inline(always)]
    pub fn len(self) -> usize {
        self.as_slice().len()
    }
    #[inline(always)]
    pub fn is_empty(self) -> bool {
        self.len() == 0
    }
}

impl<E: Elem> Obj<ScalarArray<E>> {
    /// An empty array with room for `capacity` elements.
    pub fn empty_with_capacity(capacity: usize) -> Self {
        // SAFETY: a fresh scalar array of `E`s with no elements.
        unsafe { Obj::from_word(alloc_sarray(size_of::<E>(), 0, capacity) as u64).cast() }
    }
    /// An array of `values`.
    pub fn of_slice(values: &[E]) -> Self {
        // SAFETY: a fresh scalar array of `E`s with room for `values`, which are copied in.
        unsafe {
            let r = alloc_sarray(size_of::<E>(), values.len(), values.len());
            ptr::copy_nonoverlapping(values.as_ptr(), sarray_data(r) as *mut E, values.len());
            Obj::from_word(r as u64).cast()
        }
    }
    /// The array, exclusive, with room for `extra` more elements: a copy grows to at least twice the capacity.
    pub fn reserve(self, extra: usize) -> Self {
        checked_elems::<E>(self.borrow().erase());
        let o = self.into_raw();
        // SAFETY: an owned scalar array, kept when exclusive with room, else copied (releasing the caller's reference).
        unsafe {
            let (n, cap) = (array_size(o), array_cap(o));
            if is_exclusive(o) && cap >= n + extra {
                return Obj::from_word(o as u64).cast();
            }
            Obj::from_word(sarray_copy(o, if cap >= n + extra { cap } else { (n + extra).max(2 * cap).max(8) }) as u64).cast()
        }
    }
    /// The elements of the array, made exclusive, to update in place.
    pub fn make_mut(&mut self) -> &mut [E] {
        // SAFETY: the boxed zero holds the place, unread, while the array is made exclusive (which cannot unwind).
        let a = std::mem::replace(self, unsafe { Obj::scalar(0).cast() }).reserve(0);
        *self = a;
        let o: O = std::ptr::with_exposed_provenance_mut(self.borrow().addr());
        // SAFETY: the array is exclusive and owned by `self`, which the slice borrows mutably.
        unsafe { std::slice::from_raw_parts_mut(sarray_data(o) as *mut E, array_size(o)) }
    }
    /// `push`: `v` appended, in place when exclusive.
    pub fn push(self, v: E) -> Self {
        let mut a = self.reserve(1);
        let r: O = std::ptr::with_exposed_provenance_mut(a.borrow().addr());
        // SAFETY: `r` is exclusive with room for one more element.
        unsafe {
            let n = array_size(r);
            *(sarray_data(r) as *mut E).add(n) = v;
            set_array_size(r, n + 1);
        }
        let _ = &mut a;
        a
    }
    /// `set!` without its panic: element `i` replaced by `v` when the array has one, else the array as it is.
    pub fn set(mut self, i: usize, v: E) -> Self {
        if i < self.borrow().len() {
            self.make_mut()[i] = v;
        }
        self
    }
    /// `copySlice`: the array with `len` elements of `src` from `src_off` on written at `dest_off`, both clamped to
    /// the arrays, growing it as needed; `exact` asks for no spare capacity when it grows.
    pub fn copy_slice(self, src: Ref<'_, ScalarArray<E>>, src_off: usize, dest_off: usize, len: usize, exact: bool) -> Self {
        let ssz = src.len();
        if src_off > ssz {
            return self;
        }
        let len = len.min(ssz - src_off);
        let dsz = self.borrow().len();
        let doff = dest_off.min(dsz);
        let n = dsz.max(doff + len);
        let d = self.into_raw();
        let src_ptr: O = std::ptr::with_exposed_provenance_mut(src.addr());
        // SAFETY: `r` is exclusive with room for `n` elements; `src`'s elements are moved with `memmove`, as `src`
        // may be the destination itself, and the size grows to `n`.
        unsafe {
            let r = if array_cap(d) < n { sarray_copy(d, if exact { n } else { 2 * n }) } else { Obj::from_word(d as u64).cast::<ScalarArray<E>>().reserve(0).into_raw() };
            ptr::copy((sarray_data(src_ptr) as *const E).add(src_off), (sarray_data(r) as *mut E).add(doff), len);
            set_array_size(r, n);
            Obj::from_word(r as u64).cast()
        }
    }
}

// Integers and boxed floats.

/// `Int`: a boxed `i32` when small, else a big number.
pub enum Int {}

impl<'a> Ref<'a, Int> {
    /// The number when it is small (a boxed scalar).
    #[inline(always)]
    pub fn small(self) -> Option<i64> {
        self.is_scalar().then(|| self.erase().unbox() as u32 as i32 as i64)
    }
    /// The number, small or big.
    pub fn big(self) -> num_bigint::BigInt {
        crate::prims::num::int_big(self.erase())
    }
}

impl Obj<Int> {
    pub fn of_i64(x: i64) -> Self {
        match i32::try_from(x) {
            // SAFETY: a small `Int` is its `i32` value boxed.
            Ok(x) => unsafe { Obj::scalar(x as u32 as usize).cast() },
            Err(_) => Self::of_int(num_bigint::BigInt::from(x)),
        }
    }
    pub fn of_int(v: num_bigint::BigInt) -> Self {
        use num_traits::ToPrimitive;
        match v.to_i32() {
            Some(x) => Self::of_i64(x as i64),
            // SAFETY: a big `Int` is a big-number object of its value.
            None => unsafe { Obj::from_word(alloc_mpz(v) as u64).cast() },
        }
    }
}

/// A `Float` in a boxed position (an `Array Float`'s element, a pair's component): a constructor with no object
/// fields and 8 scalar bytes.
pub enum Float {}
/// A `Float32` in a boxed position: a constructor with no object fields and 4 scalar bytes.
pub enum Float32 {}

/// Under `rc-check`, that `o` is a boxed scalar of `n` bytes.
#[inline(always)]
fn checked_boxed(r: Ref<'_>, n: usize) {
    #[cfg(feature = "rc-check")]
    assert_eq!(r.ctor_layout(), Some((0, n)), "a boxed float view of another value");
    let _ = (r, n);
}

impl crate::verified::Shape for Int {
    fn shape(o: O, _: &mut crate::verified::Shapes) -> Result<(), String> {
        match crate::verified::Ctor::of(o) {
            crate::verified::Ctor::Scalar(_) | crate::verified::Ctor::Other(MPZ) => Ok(()),
            c => Err(format!("an Int: {c}")),
        }
    }
}

impl crate::verified::Shape for Float {
    fn shape(o: O, _: &mut crate::verified::Shapes) -> Result<(), String> {
        match crate::verified::Ctor::of(o) {
            crate::verified::Ctor::Heap { tag: 0, objs: 0, size } if size >= 16 => Ok(()),
            c => Err(format!("a boxed Float: {c}")),
        }
    }
}

impl<'a> Ref<'a, Float> {
    #[inline(always)]
    pub fn value(self) -> f64 {
        checked_boxed(self.erase(), 8);
        self.erase().scalar_field::<f64>(0, 0)
    }
}

impl Obj<Float> {
    pub fn boxed(x: f64) -> Self {
        let mut o = Obj::ctor::<0>(0, [], 8);
        o.set_scalar_field(0, 0, x);
        // SAFETY: a constructor of no object fields holding `x` in its 8 scalar bytes is a boxed float.
        unsafe { o.cast() }
    }
}

impl Obj<Float32> {
    pub fn boxed(x: f32) -> Self {
        let mut o = Obj::ctor::<0>(0, [], 4);
        o.set_scalar_field(0, 0, x);
        // SAFETY: a constructor of no object fields holding `x` in its 4 scalar bytes is a boxed `Float32`.
        unsafe { o.cast() }
    }
}

// External objects.

/// A Rust value a Lean external object of kind `KIND` owns: each kind holds one type.
pub trait ExternalKind: Sized + 'static {
    const KIND: usize;
}

/// A Lean external object owning a `T`, which is dropped when the object is released.
pub struct External<T>(PhantomData<T>);

impl<T: ExternalKind> Obj<External<T>> {
    /// A new object owning `value`.
    pub fn new(value: T) -> Self {
        unsafe fn finalize<T>(data: usize) {
            // SAFETY: the boxed `T` that `new` gave the object, released once.
            drop(unsafe { Box::from_raw(data as *mut T) });
        }
        // SAFETY: an external object of `T`'s kind owning the boxed value, which `finalize` drops.
        unsafe { Obj::from_word(alloc_external_owned(T::KIND, Box::into_raw(Box::new(value)) as usize, finalize::<T>) as u64).cast() }
    }
}

impl<'a, T: ExternalKind> Ref<'a, External<T>> {
    /// The value the object owns.
    #[inline(always)]
    pub fn get(self) -> &'a T {
        let (kind, data) = self.erase().external_word().expect("an external object");
        assert_eq!(kind, T::KIND, "an external object of another kind");
        // SAFETY: an external object whose kind says it owns a `T`, alive while the object is.
        unsafe { &*(data as *const T) }
    }
}

impl<T> Obj<T> {
    /// The object made persistent, with everything it reaches: never freed, so borrowed for as long as anything.
    pub fn persist(self) -> Ref<'static, T> {
        let r = self.borrow().lasting();
        // Its reference stays with it.
        std::mem::forget(self);
        r
    }
}

impl<'a, T> Ref<'a, T> {
    /// The object made persistent, with everything it reaches (a multi-threaded one keeps a reference for good): never
    /// freed, so borrowed for as long as anything.
    pub fn lasting(self) -> Ref<'static, T> {
        self.mark_persistent();
        // SAFETY: a persistent object is never freed.
        unsafe { std::mem::transmute::<Ref<'a, T>, Ref<'static, T>>(self) }
    }
}

impl<T: ExternalKind> Obj<External<T>> {
    /// A new object owning `value`, persistent: never freed, so `value` is never dropped.
    pub fn new_persistent(value: T) -> Ref<'static, External<T>> {
        Obj::<External<T>>::new(value).persist()
    }
}

impl<'a, U> Ref<'a, U> {
    /// The value as an external object of `T`'s kind, if it is one.
    #[inline(always)]
    pub fn external<T: ExternalKind>(self) -> Option<Ref<'a, External<T>>> {
        let (kind, _) = self.erase().external_word()?;
        // SAFETY: an external object whose kind word matches `T::KIND`.
        (kind == T::KIND).then(|| unsafe { self.cast() })
    }
}

/// The runtime containers a plain primitive takes ([`crate::typed::Plain`]): decoding one checks the object's kind, and
/// what it holds is erased or scalars, read through accessors of that kind.
macro_rules! plain_container {
    ($([$($g:tt)*] $t:ty, $what:literal, |$o:ident| $is:expr;)*) => {$(
        impl<'a, $($g)*> crate::typed::Plain for Ref<'a, $t> {
            #[inline(always)]
            fn decode(w: u64) -> crate::interp::R<Self> { crate::typed::lent_as(w, |$o| $is, $what) }
        }
        impl<$($g)*> crate::typed::Plain for Obj<$t> {
            #[inline(always)]
            fn decode(w: u64) -> crate::interp::R<Self> { crate::typed::given_as(w, |$o| $is, $what) }
        }
    )*};
}
plain_container! {
    [] Str, "a string", |o| !o.is_scalar() && o.tag() == STRING;
    [] crate::view::Nat, "a natural number", |o| o.is_scalar() || o.tag() == MPZ;
    [] Int, "an integer", |o| o.is_scalar() || o.tag() == MPZ;
    [] Array<Any>, "an array", |o| !o.is_scalar() && o.tag() == ARRAY;
    [E: Elem] ScalarArray<E>, "a scalar array of its element size", |o| o.is_scalar_array_of(size_of::<E>());
    [T: ExternalKind] External<T>, "an external object of its kind", |o| o.external::<T>().is_some();
    [] crate::view::Opt<Any>, "an option", |o| if o.is_scalar() { o.unbox() == 0 } else { o.tag() == 1 && o.num_objs() == 1 };
}

/// An external object that Lean code sees as a value of `For`: it reads its constructor and fields through the host's
/// projection protocol (`Host::ext_tag`, `Host::ext_proj`).
pub trait StandIn: ExternalKind {
    type For;
}

impl<T: StandIn> Ref<'static, External<T>> {
    /// The object as the `T::For` it stands in for.
    ///
    /// # Safety
    /// What reads a `T::For` that may be this object checks it with [`Ref::external`] first: the generated views read a
    /// constructor's layout, which an external object does not have.
    pub unsafe fn stand_in(self) -> Ref<'static, T::For> {
        // SAFETY: the caller's.
        unsafe { self.cast() }
    }
}

impl<'a, T> Ref<'a, crate::views::DiscrTrie<T>> {
    /// The trie with its values seen as any values: a polymorphic trie holds them boxed whatever their type.
    pub fn erase_values(self) -> Ref<'a, crate::views::DiscrTrie<Any>> {
        // SAFETY: `DiscrTrie`'s values are boxed objects for every value type, so reading them as `Any` reads what
        // they are.
        unsafe { self.cast() }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::view::Array;

    #[test]
    fn insert_remove_moves_shared_elements_once() {
        let first = Obj::ctor(0, [Obj::scalar(1)], 0);
        let last = Obj::ctor(0, [Obj::scalar(2)], 0);
        let array = Obj::<Array<Any>>::array_of([first.clone(), last.clone()].into_iter());
        let shared = array.clone();
        let array = array.insert(1, first.clone());
        assert_eq!(array.borrow().len(), 3);
        assert!(array.borrow().get(1).unwrap().same(first.borrow()));
        assert!(array.borrow().get(2).unwrap().same(last.borrow()));
        assert_eq!(first.borrow().ref_count(), 4);
        let (array, removed) = array.remove(1);
        assert!(removed.borrow().same(first.borrow()));
        assert_eq!(array.borrow().len(), 2);
        assert!(array.borrow().get(1).unwrap().same(last.borrow()));
        drop((array, removed, shared));
        assert_eq!(first.borrow().ref_count(), 1);
        assert_eq!(last.borrow().ref_count(), 1);
    }

    #[test]
    fn insert_respects_linear_mark() {
        if std::env::var_os("LEAP_ARRAY_LINEAR_CHILD").is_some() {
            let array = Obj::<Array<Any>>::array_of([Obj::scalar(1)].into_iter());
            let marked = array.mark_linear();
            let shared = marked.clone();
            let _ = marked.insert(0, Obj::scalar(2));
            std::hint::black_box(shared);
            panic!("shared linear array was inserted into");
        }
        let output = std::process::Command::new(std::env::current_exe().unwrap())
            .arg("insert_respects_linear_mark")
            .env("LEAP_ARRAY_LINEAR_CHILD", "1")
            .env("LEAN_ABORT_ON_NONLINEAR", "1")
            .output()
            .unwrap();
        assert_eq!(output.status.code(), Some(1));
        assert!(String::from_utf8_lossy(&output.stderr).contains("array marked by `Array.markLinear` was used non-linearly"));
    }

    struct Pending(std::cell::RefCell<Vec<u32>>);
    impl ExternalKind for Pending {
        const KIND: usize = 250;
    }
    impl StandIn for Pending {
        type For = crate::view::Array<Any>;
    }

    #[test]
    fn persistent_externals_stand_in_and_downcast_by_kind() {
        let r = Obj::<External<Pending>>::new_persistent(Pending(std::cell::RefCell::new(vec![1])));
        assert!(r.is_persistent());
        r.get().0.borrow_mut().push(2);
        // SAFETY: nothing reads the stand-in as an array.
        let seen = unsafe { r.stand_in() };
        let back = seen.external::<Pending>().expect("an external of the kind");
        assert_eq!(*back.get().0.borrow(), vec![1, 2]);
        assert!(back.same(r));
        assert!(Obj::string("x").borrow().external::<Pending>().is_none());
        let s = Obj::string("kept").persist();
        assert!(s.is_persistent());
        assert_eq!(s.str(), "kept");
    }
}
