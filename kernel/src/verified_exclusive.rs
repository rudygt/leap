//! Exclusive borrow of a shared allocation whose owner's lease count shows no other family holds it.

/// The contents of `a`, which its owner's count shows no other family holds: a panic otherwise.
pub(crate) fn arc_exclusive_mut<T>(a: &mut std::sync::Arc<T>) -> &mut T {
    std::sync::Arc::get_mut(a).expect("an allocation no family holds has no other holder")
}
