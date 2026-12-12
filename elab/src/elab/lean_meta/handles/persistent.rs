//! Addresses of immutable converted objects whose owners made them persistent. Runtime allocations are
//! eight-byte aligned; each bitmap covers a 4 KiB address range without retaining the objects themselves.
#![forbid(unsafe_code)]
use rustc_hash::FxHashMap;

use std::cell::Cell;

const WORD_CACHE_LEN: usize = 512;

pub(super) struct Persistent {
    base_pages: FxHashMap<usize, [u64; 8]>,
    sealed_base_pages: Option<&'static FxHashMap<usize, [u64; 8]>>,
    /// Three inline published tiers (`[0]=big`, `[1]=mid`, `[2]=small`), capping probes at 3 with no `Vec` indirection.
    pub_pages: [Option<&'static FxHashMap<usize, [u64; 8]>>; 3],
    sealed_zygote_pages: Option<&'static FxHashMap<usize, [u64; 8]>>,
    zygote_pages: FxHashMap<usize, [u64; 8]>,
    pages: FxHashMap<usize, [u64; 8]>,
    pages_epoch: u64,
    len: usize,
    miss0: Cell<usize>,
    miss1: Cell<usize>,
    /// Direct-mapped cache of `(word_key = address >> 9, ORed bitmap word across all layers)`.
    word_cache: [Cell<(usize, u64)>; WORD_CACHE_LEN],
}

impl Default for Persistent {
    fn default() -> Self {
        Self {
            base_pages: FxHashMap::default(),
            sealed_base_pages: None,
            pub_pages: [None; 3],
            sealed_zygote_pages: None,
            zygote_pages: FxHashMap::default(),
            pages: FxHashMap::default(),
            pages_epoch: 0,
            len: 0,
            miss0: Cell::new(usize::MAX),
            miss1: Cell::new(usize::MAX),
            word_cache: [const { Cell::new((usize::MAX, 0)) }; WORD_CACHE_LEN],
        }
    }
}

impl Persistent {
    pub(super) fn len(&self) -> usize { self.len }

    fn clear_caches(&self) {
        self.miss0.set(usize::MAX);
        self.miss1.set(usize::MAX);
        for slot in &self.word_cache {
            slot.set((usize::MAX, 0));
        }
    }

    pub(super) fn freeze_base(&mut self) {
        assert!(self.base_pages.is_empty() && self.zygote_pages.is_empty(), "base already frozen");
        self.base_pages = std::mem::take(&mut self.pages);
        self.pages_epoch = leap_sys::allocator::publish_epoch();
        self.clear_caches();
    }

    pub(super) fn layer_for_lane(&mut self) {
        assert!(self.zygote_pages.is_empty(), "a lane forked from a lane");
        self.zygote_pages = std::mem::take(&mut self.pages);
        self.pages_epoch = 0;
        self.clear_caches();
    }

    /// The sealed pages, oldest first, as this table's published layers.
    pub(super) fn view(sealed: &'static Self) -> Self {
        assert!(sealed.zygote_pages.is_empty(), "a module's table over another's");
        Self {
            sealed_base_pages: (!sealed.base_pages.is_empty()).then_some(&sealed.base_pages),
            pub_pages: sealed.pub_pages,
            sealed_zygote_pages: (!sealed.pages.is_empty()).then_some(&sealed.pages),
            len: sealed.len,
            ..Self::default()
        }
    }

    #[inline(always)]
    pub(super) fn contains(&self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        let word_key = address >> 9;
        let mask = 1u64 << ((address >> 3) & 63);
        let slot = word_key & (WORD_CACHE_LEN - 1);
        let (ck, cw) = self.word_cache[slot].get();
        if ck == word_key {
            return (cw & mask) != 0;
        }
        self.contains_slow(address, word_key, mask, slot)
    }

    #[inline(never)]
    fn contains_slow(&self, address: usize, word_key: usize, mask: u64, slot: usize) -> bool {
        let is_lane = leap_sys::allocator::is_lane_ptr(address as *const u8);
        if is_lane && self.pages.is_empty() {
            return false;
        }
        let page_key = address >> 12;
        if page_key == self.miss0.get() || page_key == self.miss1.get() { return false; }
        self.contains_miss(address, page_key, word_key, mask, slot, is_lane)
    }

    #[cold]
    #[inline(never)]
    fn contains_miss(&self, address: usize, page_key: usize, word_key: usize, mask: u64, slot: usize, is_lane: bool) -> bool {
        let word_idx = word_key & 7;
        let mut found_page = false;
        let mut combined = 0u64;
        if !self.pages.is_empty() && let Some(page) = self.pages.get(&page_key) {
            combined |= page[word_idx];
            found_page = true;
        }
        // Post-fork lane allocations can never appear in pre-fork base/pub/zygote page maps.
        if !is_lane {
            if !self.base_pages.is_empty() && let Some(page) = self.base_pages.get(&page_key) {
                combined |= page[word_idx];
                found_page = true;
            }
            if let Some(layer) = self.sealed_base_pages && let Some(page) = layer.get(&page_key) {
                combined |= page[word_idx];
                found_page = true;
            }
            if let Some(layer) = self.pub_pages[0] && let Some(page) = layer.get(&page_key) {
                combined |= page[word_idx];
                found_page = true;
            }
            if let Some(layer) = self.pub_pages[1] && let Some(page) = layer.get(&page_key) {
                combined |= page[word_idx];
                found_page = true;
            }
            if let Some(layer) = self.pub_pages[2] && let Some(page) = layer.get(&page_key) {
                combined |= page[word_idx];
                found_page = true;
            }
            if let Some(layer) = self.sealed_zygote_pages && let Some(page) = layer.get(&page_key) {
                combined |= page[word_idx];
                found_page = true;
            }
            if !self.zygote_pages.is_empty() && let Some(page) = self.zygote_pages.get(&page_key) {
                combined |= page[word_idx];
                found_page = true;
            }
        }
        if found_page {
            self.word_cache[slot].set((word_key, combined));
            (combined & mask) != 0
        } else {
            self.miss1.set(self.miss0.get());
            self.miss0.set(page_key);
            false
        }
    }

    #[cold]
    #[inline(never)]
    fn inherited_contains(&self, page_key: usize, word_idx: usize, mask: u64) -> bool {
        if !self.base_pages.is_empty()
            && let Some(page) = self.base_pages.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return true;
        }
        if let Some(layer) = self.sealed_base_pages
            && let Some(page) = layer.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return true;
        }
        if let Some(layer) = self.pub_pages[0]
            && let Some(page) = layer.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return true;
        }
        if let Some(layer) = self.pub_pages[1]
            && let Some(page) = layer.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return true;
        }
        if let Some(layer) = self.pub_pages[2]
            && let Some(page) = layer.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return true;
        }
        if let Some(layer) = self.sealed_zygote_pages
            && let Some(page) = layer.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return true;
        }
        if !self.zygote_pages.is_empty()
            && let Some(page) = self.zygote_pages.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return true;
        }
        false
    }

    #[cold]
    #[inline(never)]
    fn ensure_zygote_epoch(&mut self) {
        const SMALL_CAP: usize = 64;
        #[inline]
        fn mid_cap(big_len: usize) -> usize {
            512usize.max(big_len.isqrt().saturating_mul(4))
        }
        fn retire_pages_map(m: &'static FxHashMap<usize, [u64; 8]>) {
            if let Some((k, _)) = m.iter().next() {
                crate::shared::retire_published_generation(
                    k as *const usize as usize,
                    m.capacity() * std::mem::size_of::<(usize, [u64; 8])>(),
                    true,
                );
            }
            crate::shared::retire_published_generation(
                m as *const FxHashMap<usize, [u64; 8]> as usize,
                std::mem::size_of::<FxHashMap<usize, [u64; 8]>>(),
                true,
            );
        }
        let cur = leap_sys::allocator::publish_epoch();
        if self.pages_epoch < cur {
            if !self.pages.is_empty() {
                let old_pages = std::mem::take(&mut self.pages);
                let [big, mid, small] = self.pub_pages;
                let s_total = old_pages.len() + small.map_or(0, FxHashMap::len);
                if small.is_none() && old_pages.len() <= SMALL_CAP {
                    let boxed: &'static FxHashMap<usize, [u64; 8]> = {
                        let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                        Box::leak(Box::new(old_pages))
                    };
                    self.pub_pages[2] = Some(boxed);
                } else {
                    let (target_tier, total, merge_mid, merge_big) = if s_total <= SMALL_CAP {
                        (2usize, s_total, false, false)
                    } else {
                        let m_total = s_total + mid.map_or(0, FxHashMap::len);
                        if m_total <= mid_cap(big.map_or(0, FxHashMap::len)) {
                            (1usize, m_total, true, false)
                        } else {
                            (0usize, m_total + big.map_or(0, FxHashMap::len), true, true)
                        }
                    };
                    let mut merged: FxHashMap<usize, [u64; 8]> = {
                        let _ded = leap_sys::allocator::enter_zygote_dedicated_pages();
                        FxHashMap::with_capacity_and_hasher(total, Default::default())
                    };
                    let mut or_into = |src: &FxHashMap<usize, [u64; 8]>| {
                        for (&k, &bits) in src {
                            let dst = merged.entry(k).or_default();
                            for i in 0..8 {
                                dst[i] |= bits[i];
                            }
                        }
                    };
                    if merge_big && let Some(t) = big { or_into(t); }
                    if merge_mid && let Some(t) = mid { or_into(t); }
                    if let Some(t) = small { or_into(t); }
                    or_into(&old_pages);
                    let old_ptr = old_pages.iter().next().map_or(0, |(k, _)| k as *const usize as usize);
                    let old_cap = old_pages.capacity();
                    std::mem::forget(old_pages);
                    let boxed: &'static FxHashMap<usize, [u64; 8]> = {
                        let _eph = leap_sys::allocator::enter_zygote_ephemeral();
                        Box::leak(Box::new(merged))
                    };
                    match target_tier {
                        2 => self.pub_pages[2] = Some(boxed),
                        1 => {
                            self.pub_pages[1] = Some(boxed);
                            self.pub_pages[2] = None;
                        }
                        _ => {
                            self.pub_pages[0] = Some(boxed);
                            self.pub_pages[1] = None;
                            self.pub_pages[2] = None;
                        }
                    }
                    if old_ptr != 0 {
                        crate::shared::retire_published_generation(
                            old_ptr,
                            old_cap * std::mem::size_of::<(usize, [u64; 8])>(),
                            true,
                        );
                    }
                    if let Some(t) = small { retire_pages_map(t); }
                    if merge_mid && let Some(t) = mid { retire_pages_map(t); }
                    if merge_big && let Some(t) = big { retire_pages_map(t); }
                }
            } else if self.pages.capacity() > 0 {
                let old = std::mem::take(&mut self.pages);
                std::mem::forget(old);
            }
            self.pages_epoch = cur;
        }
    }

    #[inline]
    pub(super) fn insert(&mut self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        let routing = leap_sys::allocator::zygote_routing();
        if routing && leap_sys::allocator::is_priv_ptr(address as *const u8) {
            return false;
        }
        let word_key = address >> 9;
        let mask = 1u64 << ((address >> 3) & 63);
        let slot = word_key & (WORD_CACHE_LEN - 1);
        let (ck, cw) = self.word_cache[slot].get();
        if ck == word_key && (cw & mask) != 0 {
            return false;
        }
        let page_key = address >> 12;
        let word_idx = word_key & 7;
        // If `word_cache` already holds the combined word for `word_key` (with `mask == 0`), or
        // `miss0`/`miss1` already proved `page_key` is absent from all layers, skip re-probing all
        // 7 inherited layers.
        let known_absent = ck == word_key || page_key == self.miss0.get() || page_key == self.miss1.get();
        if !known_absent && !leap_sys::allocator::is_lane_ptr(address as *const u8)
            && self.inherited_contains(page_key, word_idx, mask)
        {
            return false;
        }
        let _ded = routing.then(leap_sys::allocator::enter_zygote_dedicated_pages);
        if routing {
            self.ensure_zygote_epoch();
        }
        let word = &mut self.pages.entry(page_key).or_default()[word_idx];
        let fresh = *word & mask == 0;
        *word |= mask;
        if fresh {
            self.len += 1;
            if ck == word_key {
                self.word_cache[slot].set((word_key, cw | mask));
            }
            if self.miss0.get() == page_key {
                self.miss0.set(usize::MAX);
            } else if self.miss1.get() == page_key {
                self.miss1.set(usize::MAX);
            }
        }
        fresh
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aligned_addresses_keep_distinct_bits_across_sparse_pages() {
        let mut addresses = Persistent::default();
        let mut expected = rustc_hash::FxHashSet::default();
        let mut seed = 0x123456789abcdefusize;
        let mut samples = vec![0, 8, 504, 512, 4088, 4096, usize::MAX & !7];
        for i in 0..8192 {
            seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
            samples.push(if i % 2 == 0 { seed & !7 } else { seed & 0xfff8 });
        }
        for &address in &samples {
            assert_eq!(addresses.contains(address), expected.contains(&address));
            assert_eq!(addresses.insert(address), expected.insert(address));
            assert_eq!(addresses.len(), expected.len());
            assert!(addresses.contains(address));
        }
        for &address in &samples {
            for bit in 0..512 {
                let adjacent = address & !4095 | bit * 8;
                assert_eq!(addresses.contains(adjacent), expected.contains(&adjacent));
            }
        }
    }
}
