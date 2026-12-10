//! Packed pages decoded on demand. A Pages<T> denotes one immutable
//! sequence; get(i) returns its ith value, independently of page-cache state.
//! Decoding dispatches directly through the `PageRecord` trait on `T`, keeping
//! OnceLock initialization behind this API.
//! The decoded pages are a cache shared by every Pages made from one by
//! `share`: inputs thawed from one frozen base read through one cache, which
//! nothing evicts while it is shared.
use super::PageRecord;
use crate::flat::Image;
use rustc_hash::FxHashMap;
use std::{
    collections::VecDeque,
    sync::{Arc, Mutex, MutexGuard, OnceLock},
};

// Isolated lookups should decode only a small run of neighboring records.
const PAGE: usize = 64;
// Group page slots into lazily allocated super-blocks (4,096 records each) so
// large mapped bases do not allocate an eager flat OnceLock array per 64 records.
const SUPER_PAGES: usize = 64;
struct Residents<T> {
    bytes: usize,
    active: VecDeque<(usize, usize)>,
    // The oldest active pages pass through probation before eviction. Clearing
    // their OnceLocks makes the first reuse observable without taxing hot hits.
    probation: VecDeque<(usize, usize)>,
    probation_bytes: usize,
    parked: FxHashMap<usize, Box<[T]>>,
}

/// The sequence over its image, and its decode cache, which every handle `share` gives reads.
pub(crate) struct Pages<T> {
    cache: Arc<Cache<T>>,
}

struct Cache<T> {
    residents: Mutex<Residents<T>>,
    image: Arc<Image>,
    len: usize,
    num_pages: usize,
    cache: Box<[OnceLock<Box<[OnceLock<Box<[T]>>]>>]>,
}
impl<T> Pages<T> {
    /// The `len` records of `image` that `T::decode` reads.
    pub(crate) fn new(image: Arc<Image>, len: usize) -> Self
    where
        T: PageRecord,
    {
        Self { cache: Arc::new(Cache::new(image, len)) }
    }
    #[inline]
    pub(crate) fn get(&self, i: usize) -> &T
    where
        T: PageRecord,
    {
        self.cache.get(i)
    }
    /// Decode record `i` directly from the image without populating the page cache.
    pub(crate) fn decode_uncached(&self, i: usize) -> T
    where
        T: PageRecord,
    {
        self.cache.decode_uncached(i)
    }
    /// The immutable flat image backing this packed sequence.
    pub(crate) fn image(&self) -> &Arc<Image> {
        &self.cache.image
    }
    pub(crate) fn bytes(&self) -> usize {
        self.cache.bytes()
    }
    /// The same sequence reading through the same decode cache.
    pub(crate) fn share(&self) -> Self {
        Self { cache: Arc::clone(&self.cache) }
    }
    /// The same sequence over a decode cache of its own, empty.
    pub(crate) fn renewed(&self) -> Self {
        let c = &self.cache;
        Self { cache: Arc::new(Cache::new(Arc::clone(&c.image), c.len)) }
    }
    /// Whether another handle reads through this decode cache.
    pub(crate) fn is_shared(&self) -> bool {
        Arc::strong_count(&self.cache) > 1
    }
    /// Evict decoded pages down to `limit` bytes, when no other handle shares the cache: a shared cache keeps
    /// what its readers may hold references into, and is replaced rather than trimmed.
    pub(crate) fn trim(&mut self, limit: usize) {
        if let Some(cache) = Arc::get_mut(&mut self.cache) {
            cache.trim(limit);
        }
    }
    #[cfg(test)]
    pub(crate) fn decoded_pages(&self) -> usize {
        self.cache.decoded_pages()
    }
    /// Whether `other` reads through this handle's decode cache.
    #[cfg(test)]
    pub(crate) fn same_cache(&self, other: &Self) -> bool {
        Arc::ptr_eq(&self.cache, &other.cache)
    }
}

impl<T> Cache<T> {
    fn new(image: Arc<Image>, len: usize) -> Self {
        let num_pages = len.div_ceil(PAGE);
        let num_super = num_pages.div_ceil(SUPER_PAGES);
        Self {
            image,
            len,
            num_pages,
            residents: Mutex::new(Residents {
                bytes: 0,
                active: VecDeque::new(),
                probation: VecDeque::new(),
                probation_bytes: 0,
                parked: FxHashMap::default(),
            }),
            cache: (0..num_super).map(|_| OnceLock::new()).collect(),
        }
    }
    #[inline]
    fn get(&self, i: usize) -> &T
    where
        T: PageRecord,
    {
        let page = i / PAGE;
        let super_idx = page / SUPER_PAGES;
        let sub_idx = page % SUPER_PAGES;
        let sub = self.cache[super_idx].get_or_init(|| {
            let base = super_idx * SUPER_PAGES;
            let count = (self.num_pages - base).min(SUPER_PAGES);
            (0..count).map(|_| OnceLock::new()).collect()
        });
        let values = sub[sub_idx].get_or_init(|| self.decode_page(page));
        &values[i % PAGE]
    }
    fn decode_uncached(&self, i: usize) -> T
    where
        T: PageRecord,
    {
        T::decode(&self.image, i)
    }
    fn decode_page(&self, page: usize) -> Box<[T]>
    where
        T: PageRecord,
    {
        // A probationary hit restores the same allocation. Its queue entry
        // stays in place until the next eviction sweep recognizes the reuse.
        let mut residents = self.residents.lock().unwrap();
        let parked = residents.parked.remove(&page);
        unlock(residents);
        if let Some(values) = parked {
            return values;
        }
        let start = page * PAGE;
        let end = (start + PAGE).min(self.len);
        let mut values = Vec::with_capacity(end - start);
        for i in start..end {
            values.push(T::decode(&self.image, i));
        }
        let values = values.into_boxed_slice();
        let bytes = T::decoded_bytes(&values);
        let mut residents = self.residents.lock().unwrap();
        residents.bytes += bytes;
        residents.active.push_back((page, bytes));
        unlock(residents);
        values
    }
    fn bytes(&self) -> usize {
        let residents = self.residents.lock().unwrap();
        let bytes = residents.bytes;
        unlock(residents);
        bytes
    }

    fn trim(&mut self, limit: usize) {
        let Self { residents, cache, .. } = self;
        let mut residents = residents.lock().unwrap();
        trim_residents(&mut residents, cache, limit);
        unlock(residents);
    }

    #[cfg(test)]
    fn decoded_pages(&self) -> usize {
        let residents = self.residents.lock().unwrap();
        let pages = residents.active.len() + residents.probation.len();
        unlock(residents);
        pages
    }
}

/// Ends a critical section, releasing `guard` explicitly rather than by its falling out of scope, so that the release
/// shows in extracted code.
pub(crate) fn unlock<T>(guard: MutexGuard<'_, T>) {
    drop(guard)
}

/// Evicts decoded pages until `residents` holds at most `limit` bytes, then
/// moves the oldest active pages to probation until probation holds a quarter of
/// the remaining bytes.
fn trim_residents<T>(
    residents: &mut Residents<T>,
    cache: &mut [OnceLock<Box<[OnceLock<Box<[T]>>]>>],
    limit: usize,
) {
    while residents.bytes > limit {
        if let Some((page, bytes)) = residents.probation.pop_front() {
            residents.probation_bytes -= bytes;
            if residents.parked.remove(&page).is_none() {
                residents.active.push_back((page, bytes));
                continue;
            }
            residents.bytes -= bytes;
        } else {
            let (page, bytes) = residents.active.pop_front().unwrap();
            take_slot(cache, page);
            residents.bytes -= bytes;
        }
    }
    // Keep one quarter of the budget available for observing reuse between
    // sweeps. Only exclusive access can move an initialized slot to probation.
    let target = residents.bytes / 4;
    while residents.probation_bytes < target {
        let (page, bytes) = residents.active.pop_front().unwrap();
        let values = take_slot(cache, page).unwrap();
        residents.parked.insert(page, values);
        residents.probation.push_back((page, bytes));
        residents.probation_bytes += bytes;
    }
}

fn take_slot<T>(
    cache: &mut [OnceLock<Box<[OnceLock<Box<[T]>>]>>],
    page: usize,
) -> Option<Box<[T]>> {
    match cache[page / SUPER_PAGES].get_mut() {
        Some(sub) => sub[page % SUPER_PAGES].take(),
        None => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Record `i` is `i`.
    #[derive(Debug, PartialEq, Eq)]
    struct Identity(usize);
    impl PageRecord for Identity {
        fn decode(_: &Image, i: usize) -> Self {
            Self(i)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }
    /// Record `i` is `3 * i`.
    #[derive(Debug, PartialEq, Eq)]
    struct Triple(usize);
    impl PageRecord for Triple {
        fn decode(_: &Image, i: usize) -> Self {
            Self(3 * i)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }
    /// Record `i` is `7 * i + 1`.
    #[derive(Debug, PartialEq, Eq)]
    struct Affine(usize);
    impl PageRecord for Affine {
        fn decode(_: &Image, i: usize) -> Self {
            Self(i * 7 + 1)
        }
        fn decoded_bytes(page: &[Self]) -> usize {
            std::mem::size_of_val(page)
        }
    }

    #[test]
    fn probationary_hit_keeps_the_allocation_and_survives_eviction() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let mut pages = Pages::<Identity>::new(image, 8 * PAGE);
        for i in 0..8 {
            assert_eq!(pages.get(i * PAGE).0, i * PAGE);
        }
        let page_bytes = PAGE * size_of::<Identity>();
        let first = std::ptr::from_ref(pages.get(0));
        pages.trim(8 * page_bytes);
        assert!(pages.cache.cache[0].get().unwrap()[0].get().is_none());
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        pages.trim(7 * page_bytes);
        assert_eq!(pages.decoded_pages(), 7);
        assert_eq!(std::ptr::from_ref(pages.get(0)), first);
        assert_eq!(pages.bytes(), 7 * page_bytes);
        assert_eq!(pages.get(PAGE).0, PAGE);
        assert_eq!(pages.bytes(), 8 * page_bytes);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
        assert_eq!(pages.bytes(), 0);
    }

    #[test]
    fn shared_pages_decode_once_and_are_not_trimmed_under_a_reader() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let mut pages = Pages::<Triple>::new(image, 4 * PAGE);
        let reader = pages.share();
        assert!(pages.is_shared() && reader.is_shared());
        let first = std::ptr::from_ref(reader.get(PAGE + 1));
        assert_eq!(reader.get(PAGE + 1).0, 3 * (PAGE + 1));
        assert_eq!(std::ptr::from_ref(pages.get(PAGE + 1)), first);
        assert_eq!(pages.decoded_pages(), 1);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 1);
        assert_eq!(std::ptr::from_ref(reader.get(PAGE + 1)), first);
        let fresh = pages.renewed();
        assert_eq!((fresh.decoded_pages(), fresh.get(2).0), (0, 6));
        drop(reader);
        assert!(!pages.is_shared());
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
    }

    #[test]
    fn two_level_directory_allocates_sub_blocks_on_demand() {
        let image = Arc::new(Image { count: 0, sections: Vec::new() });
        let total = 100_000usize;
        let mut pages = Pages::<Affine>::new(image, total);
        let expected_super = total.div_ceil(PAGE).div_ceil(SUPER_PAGES);
        assert_eq!(pages.cache.cache.len(), expected_super);
        assert!(pages.cache.cache.iter().all(|s| s.get().is_none()));
        // Touch first, middle, and very last record (partial trailing page and partial trailing super-block).
        for idx in [0, 50_000, total - 1] {
            assert_eq!(pages.get(idx).0, idx * 7 + 1);
        }
        let populated = pages.cache.cache.iter().filter(|s| s.get().is_some()).count();
        assert_eq!(populated, 3);
        assert_eq!(pages.decoded_pages(), 3);
        pages.trim(0);
        assert_eq!(pages.decoded_pages(), 0);
        assert_eq!(pages.bytes(), 0);
        assert_eq!(pages.get(total - 1).0, (total - 1) * 7 + 1);
    }
}
