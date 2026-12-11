//! Seal census: how many entries a field holds, for the types the census knows (autoref dispatch: `Known` on the
//! probe itself wins over `Opaque` on a reference to it).
pub struct Probe<'a, T>(pub &'a T);

pub trait Known { fn census(&self) -> Option<usize>; }
pub trait Opaque { fn census(&self) -> Option<usize>; }
impl<T> Opaque for &Probe<'_, T> { fn census(&self) -> Option<usize> { None } }

impl<T> Known for Probe<'_, Vec<T>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<T> Known for Probe<'_, std::collections::VecDeque<T>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<K, V, S> Known for Probe<'_, std::collections::HashMap<K, V, S>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<K, S> Known for Probe<'_, std::collections::HashSet<K, S>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<K, V> Known for Probe<'_, std::collections::BTreeMap<K, V>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<K> Known for Probe<'_, std::collections::BTreeSet<K>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<T> Known for Probe<'_, Option<T>> { fn census(&self) -> Option<usize> { Some(self.0.is_some() as usize) } }
impl<T> Known for Probe<'_, Box<[T]>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl Known for Probe<'_, String> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<T> Known for Probe<'_, std::cell::RefCell<Vec<T>>> { fn census(&self) -> Option<usize> { self.0.try_borrow().ok().map(|v| v.len()) } }
impl<T> Known for Probe<'_, std::cell::RefCell<Option<T>>> { fn census(&self) -> Option<usize> { self.0.try_borrow().ok().map(|v| v.is_some() as usize) } }
impl<K: Eq + std::hash::Hash + Clone + 'static, V: 'static> Known for Probe<'_, crate::shared::LaneMap<K, V>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<K: Clone + Eq + std::hash::Hash + 'static, V: Clone + 'static> Known for Probe<'_, crate::shared::LayeredMap<K, V>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<T: Clone + 'static> Known for Probe<'_, crate::shared::AppendVec<T>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<T: 'static> Known for Probe<'_, crate::shared::Shared<Vec<T>>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
impl<K: 'static, V: 'static, S: 'static> Known for Probe<'_, crate::shared::Shared<std::collections::HashMap<K, V, S>>> { fn census(&self) -> Option<usize> { Some(self.0.len()) } }
