//! Three-index cache using a packed primitive key.
#![allow(clippy::manual_map)]
type CacheMap = rustc_hash::FxHashMap<u128, u32>;

pub fn pack(a: u32, b: u32, c: u32) -> u128 {
    ((a as u128) << 64) | ((b as u128) << 32) | c as u128
}

pub struct Cache {
    data: CacheMap,
}

impl Default for Cache {
    fn default() -> Self {
        Self { data: CacheMap::default() }
    }
}

impl Cache {
    pub fn len(&self) -> usize {
        self.data.len()
    }

    pub fn get(&self, key: &(u32, u32, u32)) -> Option<u32> {
        let packed = pack(key.0, key.1, key.2);
        match self.data.get(&packed) {
            Some(value) => Some(*value),
            None => None,
        }
    }

    pub fn insert(&mut self, key: (u32, u32, u32), value: u32) {
        let packed = pack(key.0, key.1, key.2);
        self.data.insert(packed, value);
    }

    pub fn clear(&mut self) {
        self.data.clear();
    }

    // Keep canonical nodes belonging to the retained arena prefix.
    pub fn retain_below(&mut self, length: usize) {
        let mut retained = CacheMap::default();
        let mut remaining = self.data.len();
        let mut entries = self.data.iter();
        while remaining > 0 {
            if let Some((key, value)) = entries.next() {
                if (*value as usize) < length {
                    retained.insert(*key, *value);
                }
            } else {
                break;
            }
            remaining -= 1;
        }
        self.data = retained;
    }

    pub fn release(&mut self) {
        if self.data.capacity() <= 16384 {
            self.data.clear();
        } else {
            self.data = CacheMap::default();
        }
    }

    pub fn fork(&self) -> Self {
        Self { data: self.data.clone() }
    }
}
