//! Maps the zygote publishes in at most 3 inline sealed tiers (`big`, `mid`, `small`): lookups stay
//! bounded (<= 3 published probes, zero `Vec` indirection, base-first when unshadowed) while every
//! superseded tier is retired and reclaimed through `pub_ded` / `pub_eph`.
#![forbid(unsafe_code)]
use rustc_hash::FxHashMap;

pub(super) struct SealedMap<K: 'static, V: 'static> {
    /// What the zygote held at `freeze_base`.
    base: FxHashMap<K, V>,
    /// In a module thread view, read-only borrow of the publisher's frozen `base`.
    sealed_base: Option<&'static FxHashMap<K, V>>,
    /// At most 3 inline published tiers, largest-first: `[big, mid, small]`.
    pub_big: Option<&'static FxHashMap<K, V>>,
    pub_mid: Option<&'static FxHashMap<K, V>>,
    pub_small: Option<&'static FxHashMap<K, V>>,
    /// True once any insert overwrote a key already present in an older tier.
    shadowed: bool,
    /// In a forked lane, the zygote's additions not yet sealed when it forked.
    zygote: FxHashMap<K, V>,
    /// In a module thread view, read-only borrow of the publisher's `own` at dispatch.
    sealed_zygote: Option<&'static FxHashMap<K, V>>,
    /// The additions since the last seal (the zygote's) or since the fork (a lane's).
    own: FxHashMap<K, V>,
    epoch: u64,
}

impl<K: 'static, V: 'static> Default for SealedMap<K, V> {
    fn default() -> Self {
        Self {
            base: FxHashMap::default(),
            sealed_base: None,
            pub_big: None,
            pub_mid: None,
            pub_small: None,
            shadowed: false,
            zygote: FxHashMap::default(),
            sealed_zygote: None,
            own: FxHashMap::default(),
            epoch: 0,
        }
    }
}

#[inline]
fn retire_table<K, V>(layer: &'static FxHashMap<K, V>) {
    let ptr = layer.iter().next().map_or(
        layer as *const FxHashMap<K, V> as usize,
        |(k, _)| k as *const K as usize,
    );
    crate::shared::retire_published_generation(
        ptr,
        std::mem::size_of::<FxHashMap<K, V>>() + layer.capacity() * std::mem::size_of::<(K, V)>(),
        true,
    );
    crate::shared::retire_published(layer as *const FxHashMap<K, V>, true);
}

fn rebuild_tier<K: Copy + Eq + std::hash::Hash + 'static, V: Copy + 'static>(
    newest_first: &[&FxHashMap<K, V>],
) -> &'static FxHashMap<K, V> {
    let total: usize = newest_first.iter().map(|m| m.len()).sum();
    let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
    let mut merged = FxHashMap::with_capacity_and_hasher(total, Default::default());
    for layer in newest_first {
        for (&k, &v) in *layer {
            merged.entry(k).or_insert(v);
        }
    }
    Box::leak(Box::new(merged))
}

impl<K: Copy + Eq + std::hash::Hash + 'static, V: Copy + 'static> SealedMap<K, V> {
    pub(super) fn len(&self) -> usize {
        self.layers_newest_first().map(FxHashMap::len).sum()
    }

    pub(super) fn is_empty(&self) -> bool {
        self.layers_newest_first().all(FxHashMap::is_empty)
    }

    #[inline(always)]
    fn base_ref(&self) -> &FxHashMap<K, V> {
        self.sealed_base.unwrap_or(&self.base)
    }

    #[inline(always)]
    fn zygote_ref(&self) -> &FxHashMap<K, V> {
        self.sealed_zygote.unwrap_or(&self.zygote)
    }

    /// The layers, the newest first: a key's value is its value in the first layer that has it.
    pub(super) fn layers_newest_first(&self) -> impl Iterator<Item = &FxHashMap<K, V>> {
        [&self.own, self.zygote_ref()]
            .into_iter()
            .chain(self.pub_small.into_iter())
            .chain(self.pub_mid.into_iter())
            .chain(self.pub_big.into_iter())
            .chain([self.base_ref()])
    }

    #[inline(always)]
    pub(super) fn get(&self, key: &K) -> Option<V> {
        let base = self.base_ref();
        let zygote = self.zygote_ref();
        if !self.shadowed {
            if !base.is_empty() && let Some(&v) = base.get(key) {
                return Some(v);
            }
            if let Some(m) = self.pub_big && let Some(&v) = m.get(key) {
                return Some(v);
            }
            if let Some(m) = self.pub_mid && let Some(&v) = m.get(key) {
                return Some(v);
            }
            if let Some(m) = self.pub_small && let Some(&v) = m.get(key) {
                return Some(v);
            }
            if !zygote.is_empty() && let Some(&v) = zygote.get(key) {
                return Some(v);
            }
            if !self.own.is_empty() {
                return self.own.get(key).copied();
            }
            return None;
        }
        if !self.own.is_empty() && let Some(&v) = self.own.get(key) {
            return Some(v);
        }
        if !zygote.is_empty() && let Some(&v) = zygote.get(key) {
            return Some(v);
        }
        if let Some(m) = self.pub_small && let Some(&v) = m.get(key) {
            return Some(v);
        }
        if let Some(m) = self.pub_mid && let Some(&v) = m.get(key) {
            return Some(v);
        }
        if let Some(m) = self.pub_big && let Some(&v) = m.get(key) {
            return Some(v);
        }
        base.get(key).copied()
    }

    pub(super) fn insert(&mut self, key: K, value: V) {
        self.seal_epoch();
        let base = self.base_ref();
        let zygote = self.zygote_ref();
        if !self.shadowed
            && ((!base.is_empty() && base.contains_key(&key))
                || self.pub_big.is_some_and(|m| m.contains_key(&key))
                || self.pub_mid.is_some_and(|m| m.contains_key(&key))
                || self.pub_small.is_some_and(|m| m.contains_key(&key))
                || (!zygote.is_empty() && zygote.contains_key(&key)))
        {
            self.shadowed = true;
        }
        let _ded = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_dedicated_pages);
        self.own.insert(key, value);
    }

    /// In the zygote, once, before the first fork: what it holds becomes the base.
    pub(super) fn freeze_base(&mut self) {
        assert!(
            self.base.is_empty() && self.pub_big.is_none() && self.pub_mid.is_none()
                && self.pub_small.is_none() && self.zygote.is_empty(),
            "base already frozen"
        );
        self.base = std::mem::take(&mut self.own);
        self.epoch = leap_sys::allocator::publish_epoch();
    }

    /// In a forked lane: what the zygote had not sealed is read-only, the lane's additions a layer of their own.
    pub(super) fn layer_for_lane(&mut self) {
        assert!(self.zygote.is_empty(), "a lane forked from a lane");
        self.zygote = std::mem::take(&mut self.own);
        self.epoch = 0;
    }

    /// The sealed map's tiers, with its additions since its last seal as this map's inherited ones.
    #[allow(dead_code)]
    pub(super) fn view(sealed: &'static Self) -> Self {
        assert!(sealed.zygote.is_empty() && sealed.sealed_zygote.is_none(), "a module's map over another's");
        Self {
            base: FxHashMap::default(),
            sealed_base: Some(sealed.sealed_base.unwrap_or(&sealed.base)),
            pub_big: sealed.pub_big,
            pub_mid: sealed.pub_mid,
            pub_small: sealed.pub_small,
            shadowed: sealed.shadowed,
            zygote: FxHashMap::default(),
            sealed_zygote: (!sealed.own.is_empty()).then_some(&sealed.own),
            own: FxHashMap::default(),
            epoch: 0,
        }
    }

    /// At a new epoch's first write, fold `own` into the 3-tier hierarchy (`small` < 128,
    /// `mid` < max(1024, isqrt(big)*8), `big`), retiring every superseded tier cleanly.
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
        let old_own = std::mem::take(&mut self.own);
        let old_own_ref: &'static FxHashMap<K, V> = {
            let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
            Box::leak(Box::new(old_own))
        };
        const SMALL_CAP: usize = 128;
        let big_len = self.pub_big.map_or(0, FxHashMap::len);
        let mid_cap = 1024usize.max((big_len.isqrt()) * 8);
        let small_total = self.pub_small.map_or(0, FxHashMap::len) + old_own_ref.len();
        if small_total < SMALL_CAP {
            if let Some(prev_s) = self.pub_small {
                self.pub_small = Some(rebuild_tier(&[old_own_ref, prev_s]));
                retire_table(old_own_ref);
                retire_table(prev_s);
            } else {
                self.pub_small = Some(old_own_ref);
            }
            return;
        }
        let mid_total = self.pub_mid.map_or(0, FxHashMap::len) + small_total;
        if mid_total < mid_cap {
            let prev_s = self.pub_small.take();
            let prev_m = self.pub_mid.take();
            let merged = match (prev_s, prev_m) {
                (Some(s), Some(m)) => rebuild_tier(&[old_own_ref, s, m]),
                (Some(s), None) => rebuild_tier(&[old_own_ref, s]),
                (None, Some(m)) => rebuild_tier(&[old_own_ref, m]),
                (None, None) => old_own_ref,
            };
            self.pub_mid = Some(merged);
            if !std::ptr::eq(merged, old_own_ref) {
                retire_table(old_own_ref);
            }
            if let Some(s) = prev_s { retire_table(s); }
            if let Some(m) = prev_m { retire_table(m); }
            return;
        }
        let prev_s = self.pub_small.take();
        let prev_m = self.pub_mid.take();
        let prev_b = self.pub_big.take();
        let mut src = [&*old_own_ref; 4];
        let mut n = 1usize;
        if let Some(s) = prev_s { src[n] = s; n += 1; }
        if let Some(m) = prev_m { src[n] = m; n += 1; }
        if let Some(b) = prev_b { src[n] = b; n += 1; }
        let merged = if n == 1 { old_own_ref } else { rebuild_tier(&src[..n]) };
        self.pub_big = Some(merged);
        if !std::ptr::eq(merged, old_own_ref) {
            retire_table(old_own_ref);
        }
        if let Some(s) = prev_s { retire_table(s); }
        if let Some(m) = prev_m { retire_table(m); }
        if let Some(b) = prev_b { retire_table(b); }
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
