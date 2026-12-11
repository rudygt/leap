//! Addresses of immutable converted objects whose owners made them persistent. Runtime allocations are
//! eight-byte aligned; each bitmap covers a 4 KiB address range without retaining the objects themselves.
#![forbid(unsafe_code)]
use rustc_hash::FxHashMap;

use std::cell::Cell;

pub(super) struct Persistent {
    base_pages: FxHashMap<usize, [u64; 8]>,
    pub_pages: Vec<&'static FxHashMap<usize, [u64; 8]>>,
    zygote_pages: FxHashMap<usize, [u64; 8]>,
    pages: FxHashMap<usize, [u64; 8]>,
    pages_epoch: u64,
    len: usize,
    miss0: Cell<usize>,
    miss1: Cell<usize>,
}

impl Default for Persistent {
    fn default() -> Self {
        Self {
            base_pages: FxHashMap::default(),
            pub_pages: Vec::new(),
            zygote_pages: FxHashMap::default(),
            pages: FxHashMap::default(),
            pages_epoch: 0,
            len: 0,
            miss0: Cell::new(usize::MAX),
            miss1: Cell::new(usize::MAX),
        }
    }
}

impl Persistent {
    pub(super) fn len(&self) -> usize { self.len }

    pub(super) fn freeze_base(&mut self) {
        assert!(self.base_pages.is_empty() && self.zygote_pages.is_empty(), "base already frozen");
        self.base_pages = std::mem::take(&mut self.pages);
        self.pages_epoch = leap_sys::allocator::publish_epoch();
        self.miss0.set(usize::MAX);
        self.miss1.set(usize::MAX);
    }

    pub(super) fn layer_for_lane(&mut self) {
        assert!(self.zygote_pages.is_empty(), "a lane forked from a lane");
        self.zygote_pages = std::mem::take(&mut self.pages);
        self.pages_epoch = 0;
        self.miss0.set(usize::MAX);
        self.miss1.set(usize::MAX);
    }

    /// The sealed pages, oldest first, as this table's published layers.
    pub(super) fn view(sealed: &'static Self) -> Self {
        assert!(sealed.zygote_pages.is_empty(), "a module's table over another's");
        let mut pub_pages = Vec::with_capacity(sealed.pub_pages.len() + 2);
        if !sealed.base_pages.is_empty() { pub_pages.push(&sealed.base_pages); }
        pub_pages.extend(sealed.pub_pages.iter().copied());
        if !sealed.pages.is_empty() { pub_pages.push(&sealed.pages); }
        Self { pub_pages, len: sealed.len, ..Self::default() }
    }

    #[inline(always)]
    pub(super) fn contains(&self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        if self.pages.is_empty() && self.zygote_pages.is_empty() && self.pub_pages.is_empty() && self.base_pages.is_empty() { return false; }
        let page_key = address >> 12;
        if page_key == self.miss0.get() || page_key == self.miss1.get() { return false; }
        let bit = address >> 3 & 511;
        let word_idx = bit >> 6;
        let mask = 1 << (bit & 63);
        let mut found_page = false;
        if let Some(page) = self.pages.get(&page_key) {
            if page[word_idx] & mask != 0 { return true; }
            found_page = true;
        }
        if !self.zygote_pages.is_empty() && let Some(page) = self.zygote_pages.get(&page_key) {
            if page[word_idx] & mask != 0 { return true; }
            found_page = true;
        }
        for layer in self.pub_pages.iter().rev() {
            if let Some(page) = layer.get(&page_key) {
                if page[word_idx] & mask != 0 { return true; }
                found_page = true;
            }
        }
        if !self.base_pages.is_empty() && let Some(page) = self.base_pages.get(&page_key) {
            if page[word_idx] & mask != 0 { return true; }
            found_page = true;
        }
        if !found_page {
            self.miss1.set(self.miss0.get());
            self.miss0.set(page_key);
        }
        false
    }

    pub(super) fn insert(&mut self, address: usize) -> bool {
        debug_assert_eq!(address & 7, 0);
        if leap_sys::allocator::zygote_routing() && leap_sys::allocator::is_priv_ptr(address as *const u8) {
            return false;
        }
        let page_key = address >> 12;
        let bit = address >> 3 & 511;
        let word_idx = bit >> 6;
        let mask = 1 << (bit & 63);
        if !self.base_pages.is_empty()
            && let Some(page) = self.base_pages.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return false;
        }
        if !self.zygote_pages.is_empty()
            && let Some(page) = self.zygote_pages.get(&page_key)
            && page[word_idx] & mask != 0
        {
            return false;
        }
        for layer in self.pub_pages.iter().rev() {
            if let Some(page) = layer.get(&page_key)
                && page[word_idx] & mask != 0
            {
                return false;
            }
        }
        let _shared = leap_sys::allocator::zygote_routing().then(leap_sys::allocator::enter_zygote_shared);
        if leap_sys::allocator::zygote_routing() {
            let cur = leap_sys::allocator::publish_epoch();
            if self.pages_epoch < cur {
                if self.pages.len() >= 64 {
                    let old_pages = std::mem::take(&mut self.pages);
                    let mut fresh_layers = self.pub_pages.clone();
                    if fresh_layers.last().is_some_and(|top| top.len() <= old_pages.len()) {
                        let mut to_merge = Vec::new();
                        let mut total = old_pages.len();
                        while let Some(&top) = fresh_layers.last()
                            && top.len() <= total
                        {
                            fresh_layers.pop();
                            total += top.len();
                            to_merge.push(top);
                        }
                        let mut merged: FxHashMap<usize, [u64; 8]> = FxHashMap::with_capacity_and_hasher(total, Default::default());
                        for (&k, &bits) in &old_pages {
                            merged.insert(k, bits);
                        }
                        for top in to_merge {
                            for (&k, &bits) in top {
                                let dst = merged.entry(k).or_default();
                                for i in 0..8 {
                                    dst[i] |= bits[i];
                                }
                            }
                        }
                        std::mem::forget(old_pages);
                        fresh_layers.push(Box::leak(Box::new(merged)));
                    } else {
                        fresh_layers.push(Box::leak(Box::new(old_pages)));
                    }
                    let old_layers = std::mem::replace(&mut self.pub_pages, fresh_layers);
                    std::mem::forget(old_layers);
                } else if self.pages.capacity() > 0 {
                    let fresh = if self.pages.is_empty() { FxHashMap::default() } else { self.pages.clone() };
                    let old = std::mem::replace(&mut self.pages, fresh);
                    std::mem::forget(old);
                }
                self.pages_epoch = cur;
            }
        }
        let word = &mut self.pages.entry(page_key).or_default()[word_idx];
        let fresh = *word & mask == 0;
        *word |= mask;
        if fresh {
            self.len += 1;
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
