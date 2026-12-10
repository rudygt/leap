//! Persistent sets of interned names, sharing fixed-size bit pages between environment views.
use super::Name;
use crate::shared::{FrozenMap, Shared};

const PAGE_BITS: u32 = 12;
const WORDS: usize = (1 << PAGE_BITS) / 64;

#[derive(Clone, Default, PartialEq, Eq, Debug, serde::Serialize, serde::Deserialize)]
pub struct NameSet {
    pages: FrozenMap<u32, Shared<Vec<u64>>>,
}

impl NameSet {
    pub fn freeze(&mut self) {
        self.pages.freeze_values(|page| page.freeze());
    }

    pub fn layer_for_lane(&mut self) {
        self.pages.layer_for_lane();
    }

    #[inline]
    pub fn contains(&self, name: &Name) -> bool {
        let bit = name.0 & ((1 << PAGE_BITS) - 1);
        self.pages.get(&(name.0 >> PAGE_BITS)).is_some_and(|page| page[bit as usize / 64] & (1 << (bit % 64)) != 0)
    }

    pub fn insert(&mut self, name: Name) -> bool {
        if self.contains(&name) { return false; }
        let bit = name.0 & ((1 << PAGE_BITS) - 1);
        let page = self.pages.entry_or_insert_with(name.0 >> PAGE_BITS, || Shared::from(vec![0; WORDS]));
        page[bit as usize / 64] |= 1 << (bit % 64);
        true
    }

    pub fn clear(&mut self) { self.pages.clear(); }
}

impl FromIterator<Name> for NameSet {
    fn from_iter<T: IntoIterator<Item = Name>>(names: T) -> Self {
        let mut set = Self::default();
        for name in names { set.insert(name); }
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
        let shared = current.pages.get(&0).unwrap().clone();
        assert!(Shared::ptr_eq(&shared, saved.pages.get(&0).unwrap()));
        assert!(!current.insert(Name(63)));
        assert!(Shared::ptr_eq(&shared, current.pages.get(&0).unwrap()));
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
        current.clear();
        assert!(!current.contains(&Name(0)));
        assert!(saved.contains(&Name(0)));
    }
}
