//! Persistent sets of interned names, sharing fixed-size bit pages between environment views.
use super::Name;
use crate::shared::{FrozenMap, Shared};

const PAGE_BITS: u32 = 10;
const WORDS: usize = (1 << PAGE_BITS) / 64;
const LEAF_SHIFT: u32 = 4;
const LEAF_LEN: usize = 1 << LEAF_SHIFT;
const LEAF_MASK: usize = LEAF_LEN - 1;
const MID_SHIFT: u32 = 4;
const MID_LEN: usize = 1 << MID_SHIFT;
const MID_MASK: usize = MID_LEN - 1;
const DIR_SHIFT: u32 = LEAF_SHIFT + MID_SHIFT; // 256 pages = 262,144 names per root slot
/// Dense 2-level 16-way directory covers pages `0..16384` (up to 16,777,216 interned names) with zero hashing.
const DENSE_PAGE_LIMIT: u32 = 16384;

type BitPage = [u64; WORDS];
const NONE_PAGE: Option<Shared<BitPage>> = None;
const NONE_LEAF: Option<Shared<LeafChunk>> = None;

#[derive(Clone, PartialEq, Eq)]
struct LeafChunk([Option<Shared<BitPage>>; LEAF_LEN]);

impl Default for LeafChunk {
    #[inline]
    fn default() -> Self {
        Self([NONE_PAGE; LEAF_LEN])
    }
}

impl LeafChunk {
    fn freeze(&mut self) {
        for slot in &mut self.0 {
            if let Some(page) = slot {
                page.freeze();
            }
        }
    }

    fn freeze_open(&mut self) {
        for slot in &mut self.0 {
            if let Some(page) = slot {
                if !page.is_frozen() {
                    page.freeze();
                }
            }
        }
    }
}

#[derive(Clone, PartialEq, Eq)]
struct MidChunk([Option<Shared<LeafChunk>>; MID_LEN]);

impl Default for MidChunk {
    #[inline]
    fn default() -> Self {
        Self([NONE_LEAF; MID_LEN])
    }
}

impl MidChunk {
    fn freeze(&mut self) {
        for slot in &mut self.0 {
            if let Some(leaf) = slot {
                leaf.freeze_with(LeafChunk::freeze);
            }
        }
    }

    fn freeze_open(&mut self) {
        for slot in &mut self.0 {
            if let Some(leaf) = slot {
                if !leaf.is_frozen() {
                    leaf.freeze_with(LeafChunk::freeze_open);
                }
            }
        }
    }
}

#[derive(Clone, Default)]
pub struct NameSet {
    dir: Shared<Vec<Option<Shared<MidChunk>>>>,
    overflow: Option<Box<FrozenMap<u32, Shared<BitPage>>>>,
}

impl NameSet {
    /// Flatten and freeze all backing chunks and pages before `fork()` in `freeze_base()`.
    pub fn freeze(&mut self) {
        self.dir.freeze_with(|mids| {
            for mid in mids.iter_mut().flatten() {
                mid.freeze_with(MidChunk::freeze);
            }
        });
        if let Some(ov) = &mut self.overflow {
            ov.freeze_values(Shared::freeze);
        }
    }

    /// Freeze any unfrozen handles in place so subsequent clones and forked lanes copy only
    /// `&'static` pointers (never touching nested `Rc` refcounts even when `self.dir` is a
    /// non-unique `Shared::Live`).
    pub fn freeze_for_share(&mut self) {
        if !self.dir.is_frozen() {
            self.dir.freeze_with(|mids| {
                for mid in mids.iter_mut().flatten() {
                    if !mid.is_frozen() {
                        mid.freeze_with(MidChunk::freeze_open);
                    }
                }
            });
        }
        if let Some(ov) = &mut self.overflow {
            ov.layer_for_publish_values(Shared::freeze);
        }
    }

    pub(crate) fn view(sealed: &'static Self) -> Self {
        Self { dir: Shared::view(&sealed.dir), overflow: sealed.overflow.as_deref().map(|o| Box::new(FrozenMap::view(o))) }
    }

    pub fn layer_for_lane(&mut self) {
        self.dir.freeze_in_lane();
        if let Some(ov) = &mut self.overflow {
            ov.layer_for_lane();
        }
    }

    #[inline]
    fn get_page(&self, page_idx: u32) -> Option<&Shared<BitPage>> {
        if page_idx < DENSE_PAGE_LIMIT {
            let di = (page_idx >> DIR_SHIFT) as usize;
            let mi = ((page_idx >> LEAF_SHIFT) as usize) & MID_MASK;
            let li = (page_idx as usize) & LEAF_MASK;
            self.dir.get(di)?.as_ref()?.0[mi].as_ref()?.0[li].as_ref()
        } else {
            self.overflow.as_deref()?.get(&page_idx)
        }
    }

    #[inline]
    pub fn contains(&self, name: &Name) -> bool {
        let bit = name.0 & ((1 << PAGE_BITS) - 1);
        self.get_page(name.0 >> PAGE_BITS)
            .is_some_and(|page| page[bit as usize / 64] & (1 << (bit % 64)) != 0)
    }

    pub fn insert(&mut self, name: Name) -> bool {
        if self.contains(&name) {
            return false;
        }
        let page_idx = name.0 >> PAGE_BITS;
        let bit = name.0 & ((1 << PAGE_BITS) - 1);
        let word = bit as usize / 64;
        let mask = 1u64 << (bit % 64);
        if page_idx < DENSE_PAGE_LIMIT {
            let di = (page_idx >> DIR_SHIFT) as usize;
            let mi = ((page_idx >> LEAF_SHIFT) as usize) & MID_MASK;
            let li = (page_idx as usize) & LEAF_MASK;
            let dir = &mut *self.dir;
            if di >= dir.len() {
                dir.resize_with(di + 1, || None);
            }
            let mid = dir[di].get_or_insert_with(|| Shared::from(MidChunk::default()));
            let leaf = mid.0[mi].get_or_insert_with(|| Shared::from(LeafChunk::default()));
            let page = leaf.0[li].get_or_insert_with(|| Shared::from([0u64; WORDS]));
            page[word] |= mask;
        } else {
            let ov = self.overflow.get_or_insert_with(|| Box::new(FrozenMap::default()));
            let page = ov.entry_or_insert_with(page_idx, || Shared::from([0u64; WORDS]));
            page[word] |= mask;
        }
        true
    }

    pub fn clear(&mut self) {
        self.dir = Shared::default();
        self.overflow = None;
    }

    fn iter_pages(&self) -> impl Iterator<Item = (u32, &BitPage)> {
        let dense = self.dir.iter().enumerate().flat_map(|(di, mid)| {
            mid.iter().flat_map(move |m| {
                m.0.iter().enumerate().flat_map(move |(mi, leaf)| {
                    leaf.iter().flat_map(move |l| {
                        l.0.iter().enumerate().filter_map(move |(li, slot)| {
                            slot.as_ref().map(|p| {
                                (((di << DIR_SHIFT) | (mi << LEAF_SHIFT) | li) as u32, &**p)
                            })
                        })
                    })
                })
            })
        });
        let ov = self.overflow.iter().flat_map(|m| m.iter().map(|(&k, v)| (k, &**v)));
        dense.chain(ov)
    }

    fn page_count(&self) -> usize {
        let dense: usize = self
            .dir
            .iter()
            .flatten()
            .flat_map(|m| m.0.iter().flatten())
            .map(|l| l.0.iter().filter(|s| s.is_some()).count())
            .sum();
        let ov = self.overflow.as_ref().map_or(0, |m| m.len());
        dense + ov
    }

    fn insert_page(&mut self, page_idx: u32, page: Shared<BitPage>) {
        if page_idx < DENSE_PAGE_LIMIT {
            let di = (page_idx >> DIR_SHIFT) as usize;
            let mi = ((page_idx >> LEAF_SHIFT) as usize) & MID_MASK;
            let li = (page_idx as usize) & LEAF_MASK;
            let dir = &mut *self.dir;
            if di >= dir.len() {
                dir.resize_with(di + 1, || None);
            }
            let mid = dir[di].get_or_insert_with(|| Shared::from(MidChunk::default()));
            let leaf = mid.0[mi].get_or_insert_with(|| Shared::from(LeafChunk::default()));
            leaf.0[li] = Some(page);
        } else {
            let ov = self.overflow.get_or_insert_with(|| Box::new(FrozenMap::default()));
            ov.insert(page_idx, page);
        }
    }
}

impl PartialEq for NameSet {
    fn eq(&self, other: &Self) -> bool {
        if self.page_count() != other.page_count() {
            return false;
        }
        self.iter_pages().all(|(idx, p)| other.get_page(idx).is_some_and(|op| **op == *p))
    }
}
impl Eq for NameSet {}

impl std::fmt::Debug for NameSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        let mut map = f.debug_map();
        for (idx, p) in self.iter_pages() {
            map.entry(&idx, &&p[..]);
        }
        map.finish()
    }
}

/// Wire-compatible serializer matching the previous `struct NameSet { pages: FrozenMap<u32, Shared<Vec<u64>>> }`.
impl serde::Serialize for NameSet {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        use serde::ser::{SerializeMap, SerializeStruct};
        struct PagesRef<'a>(&'a NameSet);
        impl serde::Serialize for PagesRef<'_> {
            fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
                let mut map = serializer.serialize_map(Some(self.0.page_count()))?;
                for (k, v) in self.0.iter_pages() {
                    map.serialize_entry(&k, &v[..])?;
                }
                map.end()
            }
        }
        let mut st = serializer.serialize_struct("NameSet", 1)?;
        st.serialize_field("pages", &PagesRef(self))?;
        st.end()
    }
}

impl<'de> serde::Deserialize<'de> for NameSet {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct PagesWire(NameSet);
        impl<'de> serde::Deserialize<'de> for PagesWire {
            fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
                struct Vst;
                impl<'de> serde::de::Visitor<'de> for Vst {
                    type Value = NameSet;
                    fn expecting(&self, f: &mut std::fmt::Formatter) -> std::fmt::Result {
                        f.write_str("a map of bitpages")
                    }
                    fn visit_map<A: serde::de::MapAccess<'de>>(self, mut access: A) -> Result<Self::Value, A::Error> {
                        let mut set = NameSet::default();
                        while let Some((idx, words)) = access.next_entry::<u32, Vec<u64>>()? {
                            let mut page = [0u64; WORDS];
                            let n = words.len().min(WORDS);
                            page[..n].copy_from_slice(&words[..n]);
                            set.insert_page(idx, Shared::immutable(page));
                        }
                        if crate::shared::in_zygote_mode() && leap_sys::allocator::in_publish_mode() {
                            set.freeze_for_share();
                        }
                        Ok(set)
                    }
                }
                deserializer.deserialize_map(Vst).map(PagesWire)
            }
        }
        #[derive(serde::Deserialize)]
        #[serde(rename = "NameSet")]
        struct NameSetWire {
            pages: PagesWire,
        }
        Ok(NameSetWire::deserialize(deserializer)?.pages.0)
    }
}

impl FromIterator<Name> for NameSet {
    fn from_iter<T: IntoIterator<Item = Name>>(names: T) -> Self {
        let mut set = Self::default();
        for name in names {
            set.insert(name);
        }
        set
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn pages_isolate_environment_branches_and_round_trip() {
        let mut current: NameSet = [Name(0), Name(63), Name(64), Name(4095), Name(u32::MAX)].into_iter().collect();
        let mut saved = current.clone();
        let shared = current.get_page(0).unwrap().clone();
        assert!(Shared::ptr_eq(&shared, saved.get_page(0).unwrap()));
        assert!(!current.insert(Name(63)));
        assert!(Shared::ptr_eq(&shared, current.get_page(0).unwrap()));
        current.insert(Name(65));
        saved.insert(Name(4096));
        for value in [0, 63, 64, 4095, u32::MAX] {
            assert!(current.contains(&Name(value)));
            assert!(saved.contains(&Name(value)));
        }
        assert!(!saved.contains(&Name(65)));
        assert!(!current.contains(&Name(4096)));
        let bytes = bincode::serialize(&saved).unwrap();
        let restored: NameSet = bincode::deserialize(&bytes).unwrap();
        for value in [0, 63, 64, 65, 4095, 4096, u32::MAX] {
            assert_eq!(restored.contains(&Name(value)), saved.contains(&Name(value)));
        }
        assert_eq!(restored, saved);
        current.clear();
        assert!(!current.contains(&Name(0)));
        assert!(saved.contains(&Name(0)));
    }

    #[test]
    fn freeze_for_share_shares_pages_across_clones_and_isolates_mutations() {
        let mut a: NameSet = [Name(1), Name(5000), Name(300_000), Name(u32::MAX)].into_iter().collect();
        a.freeze_for_share();
        let mut b = a.clone();
        assert!(Shared::ptr_eq(a.get_page(0).unwrap(), b.get_page(0).unwrap()));
        assert!(Shared::ptr_eq(a.get_page(300_000 >> PAGE_BITS).unwrap(), b.get_page(300_000 >> PAGE_BITS).unwrap()));
        b.insert(Name(2));
        assert!(b.contains(&Name(2)));
        assert!(!a.contains(&Name(2)));
        // Unmodified pages remain pointer-shared.
        assert!(Shared::ptr_eq(a.get_page(300_000 >> PAGE_BITS).unwrap(), b.get_page(300_000 >> PAGE_BITS).unwrap()));
        // Verify bincode wire compatibility with old `FrozenMap<u32, Shared<Vec<u64>>>` layout.
        let mut old: FrozenMap<u32, Shared<Vec<u64>>> = FrozenMap::default();
        for (k, v) in a.iter_pages() {
            old.insert(k, Shared::from(v.to_vec()));
        }
        let old_bytes = bincode::serialize(&old).unwrap();
        let new_bytes = bincode::serialize(&a).unwrap();
        let from_old: NameSet = bincode::deserialize(&old_bytes).unwrap();
        assert_eq!(from_old, a);
        let to_old: FrozenMap<u32, Shared<Vec<u64>>> = bincode::deserialize(&new_bytes).unwrap();
        assert_eq!(to_old.len(), old.len());
        for (k, v) in old.iter() {
            assert_eq!(to_old.get(k).map(|x| &**x), Some(&**v));
        }
    }

    #[test]
    fn clone_freeze_for_share_fork_insert_freezes_nested_live_chunks() {
        // Non-unique Shared::Live directory with nested Live chunks/pages (M1a pre-fork scenario):
        // clone -> freeze_for_share -> simulated lane layer_for_lane -> insert must leave no Live
        // chunk or page reachable inside the frozen set so thawing the directory in a lane cannot
        // increment an inherited Rc count.
        let mut live: NameSet = [Name(1), Name(5000), Name(300_000)].into_iter().collect();
        let kept_live_clone = live.clone();
        live.freeze_for_share();
        assert!(live.dir.is_frozen());
        for mid in live.dir.iter().flatten() {
            assert!(mid.is_frozen(), "nested MidChunk remained Live after freeze_for_share");
            for leaf in mid.0.iter().flatten() {
                assert!(leaf.is_frozen(), "nested LeafChunk remained Live after freeze_for_share");
                for page in leaf.0.iter().flatten() {
                    assert!(page.is_frozen(), "nested BitPage remained Live after freeze_for_share");
                }
            }
        }
        // Simulate forked lane: layer_for_lane and insert into a different page (forcing directory thaw).
        let mut lane = live.clone();
        lane.layer_for_lane();
        lane.insert(Name(600_000));
        assert!(lane.contains(&Name(1)));
        assert!(lane.contains(&Name(300_000)));
        assert!(lane.contains(&Name(600_000)));
        assert!(!live.contains(&Name(600_000)));
        assert!(!kept_live_clone.contains(&Name(600_000)));
        // Inherited chunk in `lane` stayed Frozen (never incremented a Live Rc).
        assert!(lane.dir[0].as_ref().unwrap().is_frozen());
    }
}
