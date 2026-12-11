//! Maps the zygote publishes in layers: what it adds between two forks is sealed at the next epoch's first write into a
//! published layer, the layers no larger than it merged by rebuilding and the merged ones retired; a forked lane adds to
//! a layer of its own over the ones it inherited.
#![forbid(unsafe_code)]
use rustc_hash::FxHashMap;

pub(super) struct SealedMap<K: 'static, V: 'static> {
    /// What the zygote held at `freeze_base`.
    base: FxHashMap<K, V>,
    /// The zygote's sealed additions since, oldest first.
    layers: Vec<&'static FxHashMap<K, V>>,
    /// In a forked lane, the zygote's additions not yet sealed when it forked.
    zygote: FxHashMap<K, V>,
    /// The additions since the last seal (the zygote's) or since the fork (a lane's).
    own: FxHashMap<K, V>,
    epoch: u64,
}

impl<K: 'static, V: 'static> Default for SealedMap<K, V> {
    fn default() -> Self {
        Self { base: FxHashMap::default(), layers: Vec::new(), zygote: FxHashMap::default(), own: FxHashMap::default(), epoch: 0 }
    }
}

impl<K: Copy + Eq + std::hash::Hash + 'static, V: Copy + 'static> SealedMap<K, V> {
    pub(super) fn len(&self) -> usize {
        self.layers_newest_first().map(FxHashMap::len).sum()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.layers_newest_first().all(FxHashMap::is_empty)
    }

    /// The layers, the newest first: a key's value is its value in the first layer that has it.
    pub(super) fn layers_newest_first(&self) -> impl Iterator<Item = &FxHashMap<K, V>> {
        [&self.own, &self.zygote].into_iter().chain(self.layers.iter().rev().copied()).chain([&self.base])
    }

    #[inline]
    pub(super) fn get(&self, key: &K) -> Option<V> {
        self.layers_newest_first().find_map(|layer| layer.get(key)).copied()
    }

    pub(super) fn insert(&mut self, key: K, value: V) {
        self.seal_epoch();
        let _ded = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dedicated_pages);
        self.own.insert(key, value);
    }

    /// In the zygote, once, before the first fork: what it holds becomes the base.
    pub(super) fn freeze_base(&mut self) {
        assert!(self.base.is_empty() && self.layers.is_empty() && self.zygote.is_empty(), "base already frozen");
        self.base = std::mem::take(&mut self.own);
        self.epoch = leap_sys::allocator::publish_epoch();
    }

    /// In a forked lane: what the zygote had not sealed is read-only, the lane's additions a layer of their own.
    pub(super) fn layer_for_lane(&mut self) {
        assert!(self.zygote.is_empty(), "a lane forked from a lane");
        self.zygote = std::mem::take(&mut self.own);
        self.epoch = 0;
    }

    /// At a new epoch's first write, the zygote seals the previous epochs' additions into a published layer, merging
    /// the layers no larger than it by rebuilding and retiring the merged ones.
    fn seal_epoch(&mut self) {
        if !leap_sys::allocator::zygote_routing() {
            return;
        }
        let cur = leap_sys::allocator::publish_epoch();
        if self.epoch == cur {
            return;
        }
        self.epoch = cur;
        if self.own.is_empty() {
            return;
        }
        let _shared = leap_sys::allocator::enter_zygote_shared();
        let sealed: &'static FxHashMap<K, V> = Box::leak(Box::new(std::mem::take(&mut self.own)));
        let mut layers = self.layers.clone();
        if layers.last().is_some_and(|top| top.len() <= sealed.len()) {
            let mut total = sealed.len();
            let mut merged_away = {
                let _priv = leap_sys::allocator::enter_zygote_private();
                vec![sealed]
            };
            while let Some(&top) = layers.last()
                && top.len() <= total
            {
                layers.pop();
                total += top.len();
                let _priv = leap_sys::allocator::enter_zygote_private();
                merged_away.push(top);
            }
            let mut merged = {
                let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                FxHashMap::with_capacity_and_hasher(total, Default::default())
            };
            for layer in &merged_away {
                for (&k, &v) in *layer {
                    merged.entry(k).or_insert(v);
                }
            }
            layers.push(Box::leak(Box::new(merged)));
            for layer in merged_away {
                let ptr = layer.iter().next().map_or(
                    layer as *const FxHashMap<K, V> as usize,
                    |(k, _)| k as *const K as usize,
                );
                crate::shared::retire_published_generation(
                    ptr,
                    std::mem::size_of::<FxHashMap<K, V>>() + layer.capacity() * std::mem::size_of::<(K, V)>(),
                    true,
                );
            }
        } else {
            layers.push(sealed);
        }
        let old = std::mem::replace(&mut self.layers, layers);
        crate::shared::retire_published_slice(&old, false);
        std::mem::forget(old);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn newest_layer_wins_and_lane_layer_is_private() {
        let mut map = SealedMap::<u64, u32>::default();
        map.insert(1, 10);
        map.insert(2, 20);
        map.freeze_base();
        map.insert(2, 21);
        map.insert(3, 30);
        assert_eq!((map.get(&1), map.get(&2), map.get(&3), map.get(&4)), (Some(10), Some(21), Some(30), None));
        map.layer_for_lane();
        map.insert(3, 31);
        assert_eq!((map.get(&2), map.get(&3)), (Some(21), Some(31)));
        assert_eq!(map.zygote.get(&3), Some(&30));
        assert_eq!(map.len(), 5);
    }
}
